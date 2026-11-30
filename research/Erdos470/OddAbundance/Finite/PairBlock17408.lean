module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p55107397 : Nat.Prime 55107397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (967, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p967 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p4849450937 : Nat.Prime 4849450937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (55107397, 1)]) (.cons p2 (.cons p11 (.cons p55107397 .nil))) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p105422851 : Nat.Prime 105422851 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 3), (5, 2), (13, 1), (6007, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p6007 .nil))))) (by decide +kernel)
private theorem p4849451147 : Nat.Prime 4849451147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (105422851, 1)]) (.cons p2 (.cons p23 (.cons p105422851 .nil))) (by decide +kernel)
private theorem row17408 : Covered 17408 17409 :=
  one (certified_pair (j:=17408) (d:=105) p4849450937 p4849451147 (by decide +kernel))
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p14783 : Nat.Prime 14783 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (389, 1)]) (.cons p2 (.cons p19 (.cons p389 .nil))) (by decide +kernel)
private theorem p4850006641 : Nat.Prime 4850006641 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (1367, 1), (14783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1367 (.cons p14783 .nil))))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p74357 : Nat.Prime 74357 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (641, 1)]) (.cons p2 (.cons p29 (.cons p641 .nil))) (by decide +kernel)
private theorem p4850009683 : Nat.Prime 4850009683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1553, 1), (74357, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1553 (.cons p74357 .nil))))) (by decide +kernel)
private theorem row17409 : Covered 17409 17410 :=
  one (certified_pair (j:=17409) (d:=1521) p4850006641 p4850009683 (by decide +kernel))
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4850564657 : Nat.Prime 4850564657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (5737, 1), (7549, 1)]) (.cons p2 (.cons p7 (.cons p5737 (.cons p7549 .nil)))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p92041 : Nat.Prime 92041 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p59 .nil))))) (by decide +kernel)
private theorem p920411 : Nat.Prime 920411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (92041, 1)]) (.cons p2 (.cons p5 (.cons p92041 .nil))) (by decide +kernel)
private theorem p4850565971 : Nat.Prime 4850565971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (31, 1), (920411, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 (.cons p920411 .nil))))) (by decide +kernel)
private theorem row17410 : Covered 17410 17411 :=
  one (certified_pair (j:=17410) (d:=657) p4850564657 p4850565971 (by decide +kernel))
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p8513 : Nat.Prime 8513 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p783197 : Nat.Prime 783197 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (8513, 1)]) (.cons p2 (.cons p23 (.cons p8513 .nil))) (by decide +kernel)
private theorem p4851122219 : Nat.Prime 4851122219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (163, 1), (783197, 1)]) (.cons p2 (.cons p19 (.cons p163 (.cons p783197 .nil)))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p10828399 : Nat.Prime 10828399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (311, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p311 (.cons p829 .nil))))) (by decide +kernel)
private theorem p303195173 : Nat.Prime 303195173 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (10828399, 1)]) (.cons p2 (.cons p7 (.cons p10828399 .nil))) (by decide +kernel)
private theorem p606390347 : Nat.Prime 606390347 :=
  certified_prime (a:=2) (f:=[(2, 1), (303195173, 1)]) (.cons p2 (.cons p303195173 .nil)) (by decide +kernel)
private theorem p4851122777 : Nat.Prime 4851122777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (606390347, 1)]) (.cons p2 (.cons p606390347 .nil)) (by decide +kernel)
private theorem row17411 : Covered 17411 17412 :=
  one (certified_pair (j:=17411) (d:=279) p4851122219 p4851122777 (by decide +kernel))
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p3062929 : Nat.Prime 3062929 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (11, 1), (5801, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5801 .nil)))) (by decide +kernel)
private theorem p4851679537 : Nat.Prime 4851679537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (3062929, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3062929 .nil)))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p20479 : Nat.Prime 20479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3413, 1)]) (.cons p2 (.cons p3 (.cons p3413 .nil))) (by decide +kernel)
private theorem p4851679891 : Nat.Prime 4851679891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (149, 1), (20479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p149 (.cons p20479 .nil)))))) (by decide +kernel)
private theorem row17412 : Covered 17412 17413 :=
  one (certified_pair (j:=17412) (d:=177) p4851679537 p4851679891 (by decide +kernel))
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p58579 : Nat.Prime 58579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p751 .nil)))) (by decide +kernel)
private theorem p234317 : Nat.Prime 234317 :=
  certified_prime (a:=2) (f:=[(2, 2), (58579, 1)]) (.cons p2 (.cons p58579 .nil)) (by decide +kernel)
private theorem p4852236437 : Nat.Prime 4852236437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (167, 1), (234317, 1)]) (.cons p2 (.cons p31 (.cons p167 (.cons p234317 .nil)))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p83911 : Nat.Prime 83911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2797 .nil)))) (by decide +kernel)
private theorem p4852237487 : Nat.Prime 4852237487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (997, 1), (83911, 1)]) (.cons p2 (.cons p29 (.cons p997 (.cons p83911 .nil)))) (by decide +kernel)
private theorem row17413 : Covered 17413 17414 :=
  one (certified_pair (j:=17413) (d:=525) p4852236437 p4852237487 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p4852794113 : Nat.Prime 4852794113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (29, 1), (41, 1), (107, 1), (149, 1)]) (.cons p2 (.cons p29 (.cons p41 (.cons p107 (.cons p149 .nil))))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p37951 : Nat.Prime 37951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p4852794371 : Nat.Prime 4852794371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (673, 1), (37951, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p673 (.cons p37951 .nil))))) (by decide +kernel)
private theorem row17414 : Covered 17414 17415 :=
  one (certified_pair (j:=17414) (d:=129) p4852794113 p4852794371 (by decide +kernel))
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p40849 : Nat.Prime 40849 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4853351389 : Nat.Prime 4853351389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (9901, 1), (40849, 1)]) (.cons p2 (.cons p3 (.cons p9901 (.cons p40849 .nil)))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p313889 : Nat.Prime 313889 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (577, 1)]) (.cons p2 (.cons p17 (.cons p577 .nil))) (by decide +kernel)
private theorem p4853351719 : Nat.Prime 4853351719 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 2), (859, 1), (313889, 1)]) (.cons p2 (.cons p3 (.cons p859 (.cons p313889 .nil)))) (by decide +kernel)
private theorem row17415 : Covered 17415 17416 :=
  one (certified_pair (j:=17415) (d:=165) p4853351389 p4853351719 (by decide +kernel))
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p4853908457 : Nat.Prime 4853908457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (43, 1), (47, 1), (331, 1), (907, 1)]) (.cons p2 (.cons p43 (.cons p47 (.cons p331 (.cons p907 .nil))))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p312269 : Nat.Prime 312269 :=
  certified_prime (a:=7) (f:=[(2, 2), (11, 1), (47, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p151 .nil)))) (by decide +kernel)
private theorem p2426954669 : Nat.Prime 2426954669 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (67, 1), (312269, 1)]) (.cons p2 (.cons p29 (.cons p67 (.cons p312269 .nil)))) (by decide +kernel)
private theorem p4853909339 : Nat.Prime 4853909339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2426954669, 1)]) (.cons p2 (.cons p2426954669 .nil)) (by decide +kernel)
private theorem row17416 : Covered 17416 17417 :=
  one (certified_pair (j:=17416) (d:=441) p4853908457 p4853909339 (by decide +kernel))
private theorem p1213616449 : Nat.Prime 1213616449 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (11, 3), (1583, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p4854465797 : Nat.Prime 4854465797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1213616449, 1)]) (.cons p2 (.cons p1213616449 .nil)) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p20857 : Nat.Prime 20857 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4854466751 : Nat.Prime 4854466751 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 3), (7, 2), (19, 1), (20857, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p20857 .nil))))) (by decide +kernel)
private theorem row17417 : Covered 17417 17418 :=
  one (certified_pair (j:=17417) (d:=477) p4854465797 p4854466751 (by decide +kernel))
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p4855023133 : Nat.Prime 4855023133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 2), (263, 1), (5323, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p263 (.cons p5323 .nil))))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4855024231 : Nat.Prime 4855024231 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (419, 1), (2399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p419 (.cons p2399 .nil))))))) (by decide +kernel)
private theorem row17418 : Covered 17418 17419 :=
  one (certified_pair (j:=17418) (d:=549) p4855023133 p4855024231 (by decide +kernel))
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p33809 : Nat.Prime 33809 :=
  certified_prime (a:=3) (f:=[(2, 4), (2113, 1)]) (.cons p2 (.cons p2113 .nil)) (by decide +kernel)
private theorem p71809 : Nat.Prime 71809 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4855580963 : Nat.Prime 4855580963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (33809, 1), (71809, 1)]) (.cons p2 (.cons p33809 (.cons p71809 .nil))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p58699 : Nat.Prime 58699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (1087, 1)]) (.cons p2 (.cons p3 (.cons p1087 .nil))) (by decide +kernel)
private theorem p4855581281 : Nat.Prime 4855581281 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (5, 1), (11, 1), (47, 1), (58699, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 (.cons p58699 .nil))))) (by decide +kernel)
private theorem row17419 : Covered 17419 17420 :=
  one (certified_pair (j:=17419) (d:=159) p4855580963 p4855581281 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p447323 : Nat.Prime 447323 :=
  certified_prime (a:=2) (f:=[(2, 1), (191, 1), (1171, 1)]) (.cons p2 (.cons p191 (.cons p1171 .nil))) (by decide +kernel)
private theorem p4856138489 : Nat.Prime 4856138489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (59, 1), (447323, 1)]) (.cons p2 (.cons p23 (.cons p59 (.cons p447323 .nil)))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p24551 : Nat.Prime 24551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (491, 1)]) (.cons p2 (.cons p5 (.cons p491 .nil))) (by decide +kernel)
private theorem p98899 : Nat.Prime 98899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p311 .nil)))) (by decide +kernel)
private theorem p4856138699 : Nat.Prime 4856138699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (24551, 1), (98899, 1)]) (.cons p2 (.cons p24551 (.cons p98899 .nil))) (by decide +kernel)
private theorem row17420 : Covered 17420 17421 :=
  one (certified_pair (j:=17420) (d:=105) p4856138489 p4856138699 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p114329 : Nat.Prime 114329 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (461, 1)]) (.cons p2 (.cons p31 (.cons p461 .nil))) (by decide +kernel)
private theorem p67454111 : Nat.Prime 67454111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (59, 1), (114329, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p114329 .nil)))) (by decide +kernel)
private theorem p4856695993 : Nat.Prime 4856695993 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (67454111, 1)]) (.cons p2 (.cons p3 (.cons p67454111 .nil))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p443291 : Nat.Prime 443291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (97, 1), (457, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p457 .nil)))) (by decide +kernel)
private theorem p809449367 : Nat.Prime 809449367 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (83, 1), (443291, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p443291 .nil)))) (by decide +kernel)
private theorem p4856696203 : Nat.Prime 4856696203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (809449367, 1)]) (.cons p2 (.cons p3 (.cons p809449367 .nil))) (by decide +kernel)
private theorem row17421 : Covered 17421 17422 :=
  one (certified_pair (j:=17421) (d:=105) p4856695993 p4856696203 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p4857253589 : Nat.Prime 4857253589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (59, 1), (61, 1), (829, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p59 (.cons p61 (.cons p829 .nil)))))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p1240361 : Nat.Prime 1240361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (2819, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2819 .nil)))) (by decide +kernel)
private theorem p2428626839 : Nat.Prime 2428626839 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (89, 1), (1240361, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p1240361 .nil)))) (by decide +kernel)
private theorem p4857253679 : Nat.Prime 4857253679 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (2428626839, 1)]) (.cons p2 (.cons p2428626839 .nil)) (by decide +kernel)
private theorem row17422 : Covered 17422 17423 :=
  one (certified_pair (j:=17422) (d:=45) p4857253589 p4857253679 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p122363 : Nat.Prime 122363 :=
  certified_prime (a:=2) (f:=[(2, 1), (193, 1), (317, 1)]) (.cons p2 (.cons p193 (.cons p317 .nil))) (by decide +kernel)
private theorem p97156223 : Nat.Prime 97156223 :=
  certified_prime (a:=5) (f:=[(2, 1), (397, 1), (122363, 1)]) (.cons p2 (.cons p397 (.cons p122363 .nil))) (by decide +kernel)
private theorem p4857811151 : Nat.Prime 4857811151 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (97156223, 1)]) (.cons p2 (.cons p5 (.cons p97156223 .nil))) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p4513 : Nat.Prime 4513 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p4857811253 : Nat.Prime 4857811253 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (1039, 1), (4513, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p1039 (.cons p4513 .nil))))) (by decide +kernel)
private theorem row17423 : Covered 17423 17424 :=
  one (certified_pair (j:=17423) (d:=51) p4857811151 p4857811253 (by decide +kernel))
private theorem p6211 : Nat.Prime 6211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p13037 : Nat.Prime 13037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3259, 1)]) (.cons p2 (.cons p3259 .nil)) (by decide +kernel)
private theorem p4858368421 : Nat.Prime 4858368421 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (6211, 1), (13037, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6211 (.cons p13037 .nil))))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p32371 : Nat.Prime 32371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p83 .nil))))) (by decide +kernel)
private theorem p269909399 : Nat.Prime 269909399 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (379, 1), (32371, 1)]) (.cons p2 (.cons p11 (.cons p379 (.cons p32371 .nil)))) (by decide +kernel)
private theorem p4858369183 : Nat.Prime 4858369183 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (269909399, 1)]) (.cons p2 (.cons p3 (.cons p269909399 .nil))) (by decide +kernel)
private theorem row17424 : Covered 17424 17425 :=
  one (certified_pair (j:=17424) (d:=381) p4858368421 p4858369183 (by decide +kernel))
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p4858926239 : Nat.Prime 4858926239 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (59, 1), (293, 1), (313, 1), (449, 1)]) (.cons p2 (.cons p59 (.cons p293 (.cons p313 (.cons p449 .nil))))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1414123 : Nat.Prime 1414123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (211, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p4858926629 : Nat.Prime 4858926629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (859, 1), (1414123, 1)]) (.cons p2 (.cons p859 (.cons p1414123 .nil))) (by decide +kernel)
private theorem row17425 : Covered 17425 17426 :=
  one (certified_pair (j:=17425) (d:=195) p4858926239 p4858926629 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p1152629 : Nat.Prime 1152629 :=
  certified_prime (a:=3) (f:=[(2, 2), (47, 1), (6131, 1)]) (.cons p2 (.cons p47 (.cons p6131 .nil))) (by decide +kernel)
private theorem p71462999 : Nat.Prime 71462999 :=
  certified_prime (a:=11) (f:=[(2, 1), (31, 1), (1152629, 1)]) (.cons p2 (.cons p31 (.cons p1152629 .nil))) (by decide +kernel)
private theorem p4859483933 : Nat.Prime 4859483933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (71462999, 1)]) (.cons p2 (.cons p17 (.cons p71462999 .nil))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p27283 : Nat.Prime 27283 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (4547, 1)]) (.cons p2 (.cons p3 (.cons p4547 .nil))) (by decide +kernel)
private theorem p89057 : Nat.Prime 89057 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 2), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p4859484263 : Nat.Prime 4859484263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (27283, 1), (89057, 1)]) (.cons p2 (.cons p27283 (.cons p89057 .nil))) (by decide +kernel)
private theorem row17426 : Covered 17426 17427 :=
  one (certified_pair (j:=17426) (d:=165) p4859483933 p4859484263 (by decide +kernel))
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1990189 : Nat.Prime 1990189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (59, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p937 .nil)))) (by decide +kernel)
private theorem p4860041539 : Nat.Prime 4860041539 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (37, 1), (1990189, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p1990189 .nil))))) (by decide +kernel)
private theorem p366851 : Nat.Prime 366851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p4860042049 : Nat.Prime 4860042049 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 6), (3, 2), (23, 1), (366851, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p366851 .nil)))) (by decide +kernel)
private theorem row17427 : Covered 17427 17428 :=
  one (certified_pair (j:=17427) (d:=255) p4860041539 p4860042049 (by decide +kernel))
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p9721199 : Nat.Prime 9721199 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (47, 1), (5443, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p5443 .nil)))) (by decide +kernel)
private theorem p4860599501 : Nat.Prime 4860599501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 3), (9721199, 1)]) (.cons p2 (.cons p5 (.cons p9721199 .nil))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p27306739 : Nat.Prime 27306739 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (41, 1), (163, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p163 (.cons p227 .nil))))) (by decide +kernel)
private theorem p4860599543 : Nat.Prime 4860599543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (89, 1), (27306739, 1)]) (.cons p2 (.cons p89 (.cons p27306739 .nil))) (by decide +kernel)
private theorem row17428 : Covered 17428 17429 :=
  one (certified_pair (j:=17428) (d:=21) p4860599501 p4860599543 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1151933 : Nat.Prime 1151933 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (659, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p659 .nil)))) (by decide +kernel)
private theorem p4861157261 : Nat.Prime 4861157261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (211, 1), (1151933, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p1151933 .nil)))) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p5419 : Nat.Prime 5419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4861157303 : Nat.Prime 4861157303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (313, 1), (1433, 1), (5419, 1)]) (.cons p2 (.cons p313 (.cons p1433 (.cons p5419 .nil)))) (by decide +kernel)
private theorem row17429 : Covered 17429 17430 :=
  one (certified_pair (j:=17429) (d:=21) p4861157261 p4861157303 (by decide +kernel))
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p4861713781 : Nat.Prime 4861713781 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (23, 1), (101, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p23 (.cons p101 (.cons p151 .nil)))))))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p62329697 : Nat.Prime 62329697 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (13, 1), (53, 1), (257, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p53 (.cons p257 .nil))))) (by decide +kernel)
private theorem p4861716367 : Nat.Prime 4861716367 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (62329697, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p62329697 .nil)))) (by decide +kernel)
private theorem row17430 : Covered 17430 17431 :=
  one (certified_pair (j:=17430) (d:=1293) p4861713781 p4861716367 (by decide +kernel))
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p10087703 : Nat.Prime 10087703 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (59, 1), (1613, 1)]) (.cons p2 (.cons p53 (.cons p59 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p4862272847 : Nat.Prime 4862272847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (241, 1), (10087703, 1)]) (.cons p2 (.cons p241 (.cons p10087703 .nil))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p93505249 : Nat.Prime 93505249 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (149, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p2179 .nil)))) (by decide +kernel)
private theorem p4862272949 : Nat.Prime 4862272949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (93505249, 1)]) (.cons p2 (.cons p13 (.cons p93505249 .nil))) (by decide +kernel)
private theorem row17431 : Covered 17431 17432 :=
  one (certified_pair (j:=17431) (d:=51) p4862272847 p4862272949 (by decide +kernel))
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p761483 : Nat.Prime 761483 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (691, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p691 .nil)))) (by decide +kernel)
private theorem p4862830439 : Nat.Prime 4862830439 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (31, 1), (103, 1), (761483, 1)]) (.cons p2 (.cons p31 (.cons p103 (.cons p761483 .nil)))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p74219 : Nat.Prime 74219 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (863, 1)]) (.cons p2 (.cons p43 (.cons p863 .nil))) (by decide +kernel)
private theorem p2226571 : Nat.Prime 2226571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (74219, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p74219 .nil)))) (by decide +kernel)
private theorem p1215707767 : Nat.Prime 1215707767 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (2226571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p2226571 .nil))))) (by decide +kernel)
private theorem p4862831069 : Nat.Prime 4862831069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1215707767, 1)]) (.cons p2 (.cons p1215707767 .nil)) (by decide +kernel)
private theorem row17432 : Covered 17432 17433 :=
  one (certified_pair (j:=17432) (d:=315) p4862830439 p4862831069 (by decide +kernel))
private theorem p22073 : Nat.Prime 22073 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p13287947 : Nat.Prime 13287947 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (43, 1), (22073, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p22073 .nil)))) (by decide +kernel)
private theorem p4863388603 : Nat.Prime 4863388603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (13287947, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p13287947 .nil)))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5813 : Nat.Prime 5813 :=
  certified_prime (a:=2) (f:=[(2, 2), (1453, 1)]) (.cons p2 (.cons p1453 .nil)) (by decide +kernel)
private theorem p13509413 : Nat.Prime 13509413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (83, 1), (5813, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p5813 .nil)))) (by decide +kernel)
private theorem p4863388681 : Nat.Prime 4863388681 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (13509413, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13509413 .nil)))) (by decide +kernel)
private theorem row17433 : Covered 17433 17434 :=
  one (certified_pair (j:=17433) (d:=39) p4863388603 p4863388681 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p9806341 : Nat.Prime 9806341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (353, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p353 (.cons p463 .nil))))) (by decide +kernel)
private theorem p4863945137 : Nat.Prime 4863945137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (31, 1), (9806341, 1)]) (.cons p2 (.cons p31 (.cons p9806341 .nil))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p199211 : Nat.Prime 199211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (1811, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1811 .nil)))) (by decide +kernel)
private theorem p398423 : Nat.Prime 398423 :=
  certified_prime (a:=5) (f:=[(2, 1), (199211, 1)]) (.cons p2 (.cons p199211 .nil)) (by decide +kernel)
private theorem p2431973993 : Nat.Prime 2431973993 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (109, 1), (398423, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p398423 .nil)))) (by decide +kernel)
private theorem p4863947987 : Nat.Prime 4863947987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2431973993, 1)]) (.cons p2 (.cons p2431973993 .nil)) (by decide +kernel)
private theorem row17434 : Covered 17434 17435 :=
  one (certified_pair (j:=17434) (d:=1425) p4863945137 p4863947987 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p18701 : Nat.Prime 18701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4864504121 : Nat.Prime 4864504121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (929, 1), (18701, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p929 (.cons p18701 .nil))))) (by decide +kernel)
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p329083 : Nat.Prime 329083 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (4219, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4219 .nil)))) (by decide +kernel)
private theorem p4864504907 : Nat.Prime 4864504907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (389, 1), (329083, 1)]) (.cons p2 (.cons p19 (.cons p389 (.cons p329083 .nil)))) (by decide +kernel)
private theorem row17435 : Covered 17435 17436 :=
  one (certified_pair (j:=17435) (d:=393) p4864504121 p4864504907 (by decide +kernel))
private theorem p11971 : Nat.Prime 11971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p270281239 : Nat.Prime 270281239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (71, 1), (11971, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p71 (.cons p11971 .nil))))) (by decide +kernel)
private theorem p4865062303 : Nat.Prime 4865062303 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (270281239, 1)]) (.cons p2 (.cons p3 (.cons p270281239 .nil))) (by decide +kernel)
private theorem p144073 : Nat.Prime 144073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p864439 : Nat.Prime 864439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (144073, 1)]) (.cons p2 (.cons p3 (.cons p144073 .nil))) (by decide +kernel)
private theorem p4865062693 : Nat.Prime 4865062693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (67, 1), (864439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p864439 .nil))))) (by decide +kernel)
private theorem row17436 : Covered 17436 17437 :=
  one (certified_pair (j:=17436) (d:=195) p4865062303 p4865062693 (by decide +kernel))
private theorem p58481 : Nat.Prime 58481 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4678481 : Nat.Prime 4678481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (58481, 1)]) (.cons p2 (.cons p5 (.cons p58481 .nil))) (by decide +kernel)
private theorem p4865620241 : Nat.Prime 4865620241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (4678481, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p4678481 .nil)))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p84449 : Nat.Prime 84449 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p675593 : Nat.Prime 675593 :=
  certified_prime (a:=3) (f:=[(2, 3), (84449, 1)]) (.cons p2 (.cons p84449 .nil)) (by decide +kernel)
private theorem p4865620787 : Nat.Prime 4865620787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (277, 1), (675593, 1)]) (.cons p2 (.cons p13 (.cons p277 (.cons p675593 .nil)))) (by decide +kernel)
private theorem row17437 : Covered 17437 17438 :=
  one (certified_pair (j:=17437) (d:=273) p4865620241 p4865620787 (by decide +kernel))
private theorem p10729 : Nat.Prime 10729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p257497 : Nat.Prime 257497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (10729, 1)]) (.cons p2 (.cons p3 (.cons p10729 .nil))) (by decide +kernel)
private theorem p4866178307 : Nat.Prime 4866178307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (859, 1), (257497, 1)]) (.cons p2 (.cons p11 (.cons p859 (.cons p257497 .nil)))) (by decide +kernel)
private theorem p4327 : Nat.Prime 4327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4866178817 : Nat.Prime 4866178817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (23, 1), (191, 1), (4327, 1)]) (.cons p2 (.cons p23 (.cons p191 (.cons p4327 .nil)))) (by decide +kernel)
private theorem row17438 : Covered 17438 17439 :=
  one (certified_pair (j:=17438) (d:=255) p4866178307 p4866178817 (by decide +kernel))
private theorem p4866736447 : Nat.Prime 4866736447 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (11, 1), (13, 1), (239, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p239 (.cons p293 .nil)))))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p4866736837 : Nat.Prime 4866736837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (19, 1), (37, 1), (199, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p37 (.cons p199 (.cons p223 .nil))))))) (by decide +kernel)
private theorem row17439 : Covered 17439 17440 :=
  one (certified_pair (j:=17439) (d:=195) p4866736447 p4866736837 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p378601 : Nat.Prime 378601 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 2), (631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p631 .nil)))) (by decide +kernel)
private theorem p4867294457 : Nat.Prime 4867294457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1607, 1), (378601, 1)]) (.cons p2 (.cons p1607 (.cons p378601 .nil))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p973459 : Nat.Prime 973459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (2003, 1)]) (.cons p2 (.cons p3 (.cons p2003 .nil))) (by decide +kernel)
private theorem p97345901 : Nat.Prime 97345901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (973459, 1)]) (.cons p2 (.cons p5 (.cons p973459 .nil))) (by decide +kernel)
private theorem p4867295051 : Nat.Prime 4867295051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (97345901, 1)]) (.cons p2 (.cons p5 (.cons p97345901 .nil))) (by decide +kernel)
private theorem row17440 : Covered 17440 17441 :=
  one (certified_pair (j:=17440) (d:=297) p4867294457 p4867295051 (by decide +kernel))
private theorem p281737 : Nat.Prime 281737 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p43 .nil))))) (by decide +kernel)
private theorem p4867851887 : Nat.Prime 4867851887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (163, 1), (281737, 1)]) (.cons p2 (.cons p53 (.cons p163 (.cons p281737 .nil)))) (by decide +kernel)
private theorem p824501 : Nat.Prime 824501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (17, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1216963477 : Nat.Prime 1216963477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (41, 1), (824501, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p824501 .nil)))) (by decide +kernel)
private theorem p4867853909 : Nat.Prime 4867853909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1216963477, 1)]) (.cons p2 (.cons p1216963477 .nil)) (by decide +kernel)
private theorem row17441 : Covered 17441 17442 :=
  one (certified_pair (j:=17441) (d:=1011) p4867851887 p4867853909 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4868410777 : Nat.Prime 4868410777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (1223, 1), (3529, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1223 (.cons p3529 .nil))))) (by decide +kernel)
private theorem p9221 : Nat.Prime 9221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p461 .nil))) (by decide +kernel)
private theorem p17599 : Nat.Prime 17599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p419 .nil)))) (by decide +kernel)
private theorem p4868411371 : Nat.Prime 4868411371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (9221, 1), (17599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9221 (.cons p17599 .nil))))) (by decide +kernel)
private theorem row17442 : Covered 17442 17443 :=
  one (certified_pair (j:=17442) (d:=297) p4868410777 p4868411371 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p4868969117 : Nat.Prime 4868969117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (17, 2), (463, 1), (827, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p463 (.cons p827 .nil))))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p78121 : Nat.Prime 78121 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p4868969447 : Nat.Prime 4868969447 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (11, 1), (2833, 1), (78121, 1)]) (.cons p2 (.cons p11 (.cons p2833 (.cons p78121 .nil)))) (by decide +kernel)
private theorem row17443 : Covered 17443 17444 :=
  one (certified_pair (j:=17443) (d:=165) p4868969117 p4868969447 (by decide +kernel))
private theorem p200227 : Nat.Prime 200227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p151 .nil))))) (by decide +kernel)
private theorem p800909 : Nat.Prime 800909 :=
  certified_prime (a:=2) (f:=[(2, 2), (200227, 1)]) (.cons p2 (.cons p200227 .nil)) (by decide +kernel)
private theorem p16018181 : Nat.Prime 16018181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (800909, 1)]) (.cons p2 (.cons p5 (.cons p800909 .nil))) (by decide +kernel)
private theorem p32036363 : Nat.Prime 32036363 :=
  certified_prime (a:=2) (f:=[(2, 1), (16018181, 1)]) (.cons p2 (.cons p16018181 .nil)) (by decide +kernel)
private theorem p4869527177 : Nat.Prime 4869527177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (32036363, 1)]) (.cons p2 (.cons p19 (.cons p32036363 .nil))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p11993911 : Nat.Prime 11993911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (401, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p401 (.cons p997 .nil))))) (by decide +kernel)
private theorem p4869527867 : Nat.Prime 4869527867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (11993911, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p11993911 .nil)))) (by decide +kernel)
private theorem row17444 : Covered 17444 17445 :=
  one (certified_pair (j:=17444) (d:=345) p4869527177 p4869527867 (by decide +kernel))
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p13327 : Nat.Prime 13327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p2221 .nil))) (by decide +kernel)
private theorem p4870085611 : Nat.Prime 4870085611 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (937, 1), (13327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p937 (.cons p13327 .nil)))))) (by decide +kernel)
private theorem p9662869 : Nat.Prime 9662869 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (17, 1), (19, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p277 .nil))))) (by decide +kernel)
private theorem p4870085977 : Nat.Prime 4870085977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (9662869, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9662869 .nil)))) (by decide +kernel)
private theorem row17445 : Covered 17445 17446 :=
  one (certified_pair (j:=17445) (d:=183) p4870085611 p4870085977 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p66809 : Nat.Prime 66809 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (1193, 1)]) (.cons p2 (.cons p7 (.cons p1193 .nil))) (by decide +kernel)
private theorem p187332437 : Nat.Prime 187332437 :=
  certified_prime (a:=2) (f:=[(2, 2), (701, 1), (66809, 1)]) (.cons p2 (.cons p701 (.cons p66809 .nil))) (by decide +kernel)
private theorem p4870643363 : Nat.Prime 4870643363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (187332437, 1)]) (.cons p2 (.cons p13 (.cons p187332437 .nil))) (by decide +kernel)
private theorem p4861 : Nat.Prime 4861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8010929 : Nat.Prime 8010929 :=
  certified_prime (a:=3) (f:=[(2, 4), (103, 1), (4861, 1)]) (.cons p2 (.cons p103 (.cons p4861 .nil))) (by decide +kernel)
private theorem p4870644833 : Nat.Prime 4870644833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (19, 1), (8010929, 1)]) (.cons p2 (.cons p19 (.cons p8010929 .nil))) (by decide +kernel)
private theorem row17446 : Covered 17446 17447 :=
  one (certified_pair (j:=17446) (d:=735) p4870643363 p4870644833 (by decide +kernel))
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p57163 : Nat.Prime 57163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p4871202209 : Nat.Prime 4871202209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (2663, 1), (57163, 1)]) (.cons p2 (.cons p2663 (.cons p57163 .nil))) (by decide +kernel)
private theorem p830413 : Nat.Prime 830413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (11, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p233 .nil)))) (by decide +kernel)
private theorem p4871202659 : Nat.Prime 4871202659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (419, 1), (830413, 1)]) (.cons p2 (.cons p7 (.cons p419 (.cons p830413 .nil)))) (by decide +kernel)
private theorem row17447 : Covered 17447 17448 :=
  one (certified_pair (j:=17447) (d:=225) p4871202209 p4871202659 (by decide +kernel))
private theorem p54037 : Nat.Prime 54037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4871759773 : Nat.Prime 4871759773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (683, 1), (54037, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p683 (.cons p54037 .nil))))) (by decide +kernel)
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4163899 : Nat.Prime 4163899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (179, 1), (3877, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p3877 .nil)))) (by decide +kernel)
private theorem p4871761831 : Nat.Prime 4871761831 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (4163899, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p4163899 .nil))))) (by decide +kernel)
private theorem row17448 : Covered 17448 17449 :=
  one (certified_pair (j:=17448) (d:=1029) p4871759773 p4871761831 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p636073 : Nat.Prime 636073 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (17, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1559 .nil)))) (by decide +kernel)
private theorem p4872319181 : Nat.Prime 4872319181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (383, 1), (636073, 1)]) (.cons p2 (.cons p5 (.cons p383 (.cons p636073 .nil)))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p6075211 : Nat.Prime 6075211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (6983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p6983 .nil))))) (by decide +kernel)
private theorem p4872319223 : Nat.Prime 4872319223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (401, 1), (6075211, 1)]) (.cons p2 (.cons p401 (.cons p6075211 .nil))) (by decide +kernel)
private theorem row17449 : Covered 17449 17450 :=
  one (certified_pair (j:=17449) (d:=21) p4872319181 p4872319223 (by decide +kernel))
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p89113 : Nat.Prime 89113 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (47, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4872877067 : Nat.Prime 4872877067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (1439, 1), (89113, 1)]) (.cons p2 (.cons p19 (.cons p1439 (.cons p89113 .nil)))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p13619 : Nat.Prime 13619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p11 (.cons p619 .nil))) (by decide +kernel)
private theorem p4872878201 : Nat.Prime 4872878201 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 2), (1789, 1), (13619, 1)]) (.cons p2 (.cons p5 (.cons p1789 (.cons p13619 .nil)))) (by decide +kernel)
private theorem row17450 : Covered 17450 17451 :=
  one (certified_pair (j:=17450) (d:=567) p4872877067 p4872878201 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p43969 : Nat.Prime 43969 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p4873436023 : Nat.Prime 4873436023 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1), (29, 1), (43969, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p29 (.cons p43969 .nil)))))) (by decide +kernel)
private theorem p21937 : Nat.Prime 21937 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p4873436173 : Nat.Prime 4873436173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (11, 2), (17, 1), (21937, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p21937 .nil))))) (by decide +kernel)
private theorem row17451 : Covered 17451 17452 :=
  one (certified_pair (j:=17451) (d:=75) p4873436023 p4873436173 (by decide +kernel))
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p43913 : Nat.Prime 43913 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (499, 1)]) (.cons p2 (.cons p11 (.cons p499 .nil))) (by decide +kernel)
private theorem p2459129 : Nat.Prime 2459129 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (43913, 1)]) (.cons p2 (.cons p7 (.cons p43913 .nil))) (by decide +kernel)
private theorem p4873993679 : Nat.Prime 4873993679 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (991, 1), (2459129, 1)]) (.cons p2 (.cons p991 (.cons p2459129 .nil))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p17471 : Nat.Prime 17471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1747, 1)]) (.cons p2 (.cons p5 (.cons p1747 .nil))) (by decide +kernel)
private theorem p838609 : Nat.Prime 838609 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (17471, 1)]) (.cons p2 (.cons p3 (.cons p17471 .nil))) (by decide +kernel)
private theorem p4873995509 : Nat.Prime 4873995509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1453, 1), (838609, 1)]) (.cons p2 (.cons p1453 (.cons p838609 .nil))) (by decide +kernel)
private theorem row17452 : Covered 17452 17453 :=
  one (certified_pair (j:=17452) (d:=915) p4873993679 p4873995509 (by decide +kernel))
private theorem p17467 : Nat.Prime 17467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1991239 : Nat.Prime 1991239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (17467, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p17467 .nil)))) (by decide +kernel)
private theorem p143369209 : Nat.Prime 143369209 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (1991239, 1)]) (.cons p2 (.cons p3 (.cons p1991239 .nil))) (by decide +kernel)
private theorem p4874553107 : Nat.Prime 4874553107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (143369209, 1)]) (.cons p2 (.cons p17 (.cons p143369209 .nil))) (by decide +kernel)
private theorem p8179 : Nat.Prime 8179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p4874553137 : Nat.Prime 4874553137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (193, 2), (8179, 1)]) (.cons p2 (.cons p193 (.cons p8179 .nil))) (by decide +kernel)
private theorem row17453 : Covered 17453 17454 :=
  one (certified_pair (j:=17453) (d:=15) p4874553107 p4874553137 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p4875111391 : Nat.Prime 4875111391 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (2833, 1), (3019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p2833 (.cons p3019 .nil)))))) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p4875111973 : Nat.Prime 4875111973 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (139, 1), (617, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p617 (.cons p1579 .nil))))) (by decide +kernel)
private theorem row17454 : Covered 17454 17455 :=
  one (certified_pair (j:=17454) (d:=291) p4875111391 p4875111973 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p81261163 : Nat.Prime 81261163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (331, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p331 (.cons p593 .nil))))) (by decide +kernel)
private theorem p487566979 : Nat.Prime 487566979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (81261163, 1)]) (.cons p2 (.cons p3 (.cons p81261163 .nil))) (by decide +kernel)
private theorem p4875669791 : Nat.Prime 4875669791 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (487566979, 1)]) (.cons p2 (.cons p5 (.cons p487566979 .nil))) (by decide +kernel)
private theorem p7321 : Nat.Prime 7321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2576993 : Nat.Prime 2576993 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (7321, 1)]) (.cons p2 (.cons p11 (.cons p7321 .nil))) (by decide +kernel)
private theorem p4875670757 : Nat.Prime 4875670757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (43, 1), (2576993, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p2576993 .nil)))) (by decide +kernel)
private theorem row17455 : Covered 17455 17456 :=
  one (certified_pair (j:=17455) (d:=483) p4875669791 p4875670757 (by decide +kernel))
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p17049751 : Nat.Prime 17049751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (127, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p179 .nil))))) (by decide +kernel)
private theorem p4876228787 : Nat.Prime 4876228787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (17049751, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17049751 .nil)))) (by decide +kernel)
private theorem p18043 : Nat.Prime 18043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p97 .nil)))) (by decide +kernel)
private theorem p4876229009 : Nat.Prime 4876229009 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (7, 1), (19, 1), (127, 1), (18043, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p127 (.cons p18043 .nil))))) (by decide +kernel)
private theorem row17456 : Covered 17456 17457 :=
  one (certified_pair (j:=17456) (d:=111) p4876228787 p4876229009 (by decide +kernel))
private theorem p7192901 : Nat.Prime 7192901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (13, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p503 .nil))))) (by decide +kernel)
private theorem p4876786879 : Nat.Prime 4876786879 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (113, 1), (7192901, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p7192901 .nil)))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p4876788229 : Nat.Prime 4876788229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (61, 1), (67, 1), (7649, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p67 (.cons p7649 .nil)))))) (by decide +kernel)
private theorem row17457 : Covered 17457 17458 :=
  one (certified_pair (j:=17457) (d:=675) p4876786879 p4876788229 (by decide +kernel))
private theorem p7103 : Nat.Prime 7103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p4877345981 : Nat.Prime 4877345981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (19, 1), (139, 1), (7103, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p139 (.cons p7103 .nil)))))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p110527 : Nat.Prime 110527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 2), (109, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109 .nil)))) (by decide +kernel)
private theorem p442109 : Nat.Prime 442109 :=
  certified_prime (a:=2) (f:=[(2, 2), (110527, 1)]) (.cons p2 (.cons p110527 .nil)) (by decide +kernel)
private theorem p348381893 : Nat.Prime 348381893 :=
  certified_prime (a:=2) (f:=[(2, 2), (197, 1), (442109, 1)]) (.cons p2 (.cons p197 (.cons p442109 .nil))) (by decide +kernel)
private theorem p4877346503 : Nat.Prime 4877346503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (348381893, 1)]) (.cons p2 (.cons p7 (.cons p348381893 .nil))) (by decide +kernel)
private theorem row17458 : Covered 17458 17459 :=
  one (certified_pair (j:=17458) (d:=261) p4877345981 p4877346503 (by decide +kernel))
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10589 : Nat.Prime 10589 :=
  certified_prime (a:=2) (f:=[(2, 2), (2647, 1)]) (.cons p2 (.cons p2647 .nil)) (by decide +kernel)
private theorem p21179 : Nat.Prime 21179 :=
  certified_prime (a:=2) (f:=[(2, 1), (10589, 1)]) (.cons p2 (.cons p10589 .nil)) (by decide +kernel)
private theorem p4877904923 : Nat.Prime 4877904923 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (11, 1), (19, 2), (29, 1), (21179, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p29 (.cons p21179 .nil))))) (by decide +kernel)
private theorem p48779 : Nat.Prime 48779 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 3)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p975581 : Nat.Prime 975581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (48779, 1)]) (.cons p2 (.cons p5 (.cons p48779 .nil))) (by decide +kernel)
private theorem p4877905001 : Nat.Prime 4877905001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 4), (975581, 1)]) (.cons p2 (.cons p5 (.cons p975581 .nil))) (by decide +kernel)
private theorem row17459 : Covered 17459 17460 :=
  one (certified_pair (j:=17459) (d:=39) p4877904923 p4877905001 (by decide +kernel))
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p4878463699 : Nat.Prime 4878463699 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (239, 1), (313, 1), (3623, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p313 (.cons p3623 .nil))))) (by decide +kernel)
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p101634661 : Nat.Prime 101634661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (97, 1), (5821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p5821 .nil))))) (by decide +kernel)
private theorem p4878463729 : Nat.Prime 4878463729 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (101634661, 1)]) (.cons p2 (.cons p3 (.cons p101634661 .nil))) (by decide +kernel)
private theorem row17460 : Covered 17460 17461 :=
  one (certified_pair (j:=17460) (d:=15) p4878463699 p4878463729 (by decide +kernel))
private theorem p4951 : Nat.Prime 4951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7039 : Nat.Prime 7039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p492731 : Nat.Prime 492731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (7039, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7039 .nil)))) (by decide +kernel)
private theorem p4879022363 : Nat.Prime 4879022363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4951, 1), (492731, 1)]) (.cons p2 (.cons p4951 (.cons p492731 .nil))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p1352279 : Nat.Prime 1352279 :=
  certified_prime (a:=11) (f:=[(2, 1), (613, 1), (1103, 1)]) (.cons p2 (.cons p613 (.cons p1103 .nil))) (by decide +kernel)
private theorem p4879022633 : Nat.Prime 4879022633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (41, 1), (1352279, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p1352279 .nil)))) (by decide +kernel)
private theorem row17461 : Covered 17461 17462 :=
  one (certified_pair (j:=17461) (d:=135) p4879022363 p4879022633 (by decide +kernel))
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p221477 : Nat.Prime 221477 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (3257, 1)]) (.cons p2 (.cons p17 (.cons p3257 .nil))) (by decide +kernel)
private theorem p1219895317 : Nat.Prime 1219895317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (17, 1), (221477, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p221477 .nil)))) (by decide +kernel)
private theorem p4879581269 : Nat.Prime 4879581269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1219895317, 1)]) (.cons p2 (.cons p1219895317 .nil)) (by decide +kernel)
private theorem p27143 : Nat.Prime 27143 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (331, 1)]) (.cons p2 (.cons p41 (.cons p331 .nil))) (by decide +kernel)
private theorem p162859 : Nat.Prime 162859 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (27143, 1)]) (.cons p2 (.cons p3 (.cons p27143 .nil))) (by decide +kernel)
private theorem p4879581359 : Nat.Prime 4879581359 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (71, 1), (211, 1), (162859, 1)]) (.cons p2 (.cons p71 (.cons p211 (.cons p162859 .nil)))) (by decide +kernel)
private theorem row17462 : Covered 17462 17463 :=
  one (certified_pair (j:=17462) (d:=45) p4879581269 p4879581359 (by decide +kernel))
private theorem p10337 : Nat.Prime 10337 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p5147827 : Nat.Prime 5147827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (10337, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p10337 .nil)))) (by decide +kernel)
private theorem p4880139997 : Nat.Prime 4880139997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (5147827, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p5147827 .nil)))) (by decide +kernel)
private theorem p4880140327 : Nat.Prime 4880140327 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 6), (17, 1), (401, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p401 (.cons p491 .nil))))) (by decide +kernel)
private theorem row17463 : Covered 17463 17464 :=
  one (certified_pair (j:=17463) (d:=165) p4880139997 p4880140327 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p116819 : Nat.Prime 116819 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (4493, 1)]) (.cons p2 (.cons p13 (.cons p4493 .nil))) (by decide +kernel)
private theorem p4880697821 : Nat.Prime 4880697821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (2089, 1), (116819, 1)]) (.cons p2 (.cons p5 (.cons p2089 (.cons p116819 .nil)))) (by decide +kernel)
private theorem p6151 : Nat.Prime 6151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1021067 : Nat.Prime 1021067 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (6151, 1)]) (.cons p2 (.cons p83 (.cons p6151 .nil))) (by decide +kernel)
private theorem p2440350131 : Nat.Prime 2440350131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (239, 1), (1021067, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p1021067 .nil)))) (by decide +kernel)
private theorem p4880700263 : Nat.Prime 4880700263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2440350131, 1)]) (.cons p2 (.cons p2440350131 .nil)) (by decide +kernel)
private theorem row17464 : Covered 17464 17465 :=
  one (certified_pair (j:=17464) (d:=1221) p4880697821 p4880700263 (by decide +kernel))
private theorem p7417 : Nat.Prime 7417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p118673 : Nat.Prime 118673 :=
  certified_prime (a:=3) (f:=[(2, 4), (7417, 1)]) (.cons p2 (.cons p7417 .nil)) (by decide +kernel)
private theorem p4881257837 : Nat.Prime 4881257837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (113, 1), (118673, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p113 (.cons p118673 .nil))))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p37548139 : Nat.Prime 37548139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (137, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p137 (.cons p2687 .nil))))) (by decide +kernel)
private theorem p4881258071 : Nat.Prime 4881258071 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (37548139, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37548139 .nil)))) (by decide +kernel)
private theorem row17465 : Covered 17465 17466 :=
  one (certified_pair (j:=17465) (d:=117) p4881257837 p4881258071 (by decide +kernel))
private theorem p498551 : Nat.Prime 498551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (13, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p997103 : Nat.Prime 997103 :=
  certified_prime (a:=5) (f:=[(2, 1), (498551, 1)]) (.cons p2 (.cons p498551 .nil)) (by decide +kernel)
private theorem p11965237 : Nat.Prime 11965237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (997103, 1)]) (.cons p2 (.cons p3 (.cons p997103 .nil))) (by decide +kernel)
private theorem p47860949 : Nat.Prime 47860949 :=
  certified_prime (a:=2) (f:=[(2, 2), (11965237, 1)]) (.cons p2 (.cons p11965237 .nil)) (by decide +kernel)
private theorem p4881816799 : Nat.Prime 4881816799 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (47860949, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47860949 .nil)))) (by decide +kernel)
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11239 : Nat.Prime 11239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p1873 .nil))) (by decide +kernel)
private theorem p4881816997 : Nat.Prime 4881816997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (5171, 1), (11239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5171 (.cons p11239 .nil))))) (by decide +kernel)
private theorem row17466 : Covered 17466 17467 :=
  one (certified_pair (j:=17466) (d:=99) p4881816799 p4881816997 (by decide +kernel))
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p20717 : Nat.Prime 20717 :=
  certified_prime (a:=2) (f:=[(2, 2), (5179, 1)]) (.cons p2 (.cons p5179 .nil)) (by decide +kernel)
private theorem p11783 : Nat.Prime 11783 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p43 (.cons p137 .nil))) (by decide +kernel)
private theorem p23567 : Nat.Prime 23567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11783, 1)]) (.cons p2 (.cons p11783 .nil)) (by decide +kernel)
private theorem p4882375391 : Nat.Prime 4882375391 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (20717, 1), (23567, 1)]) (.cons p2 (.cons p5 (.cons p20717 (.cons p23567 .nil)))) (by decide +kernel)
private theorem p181609 : Nat.Prime 181609 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p47 .nil))))) (by decide +kernel)
private theorem p4882376357 : Nat.Prime 4882376357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (47, 1), (181609, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p47 (.cons p181609 .nil))))) (by decide +kernel)
private theorem row17467 : Covered 17467 17468 :=
  one (certified_pair (j:=17467) (d:=483) p4882375391 p4882376357 (by decide +kernel))
private theorem p6301 : Nat.Prime 6301 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p9011 : Nat.Prime 9011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4882934747 : Nat.Prime 4882934747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (6301, 1), (9011, 1)]) (.cons p2 (.cons p43 (.cons p6301 (.cons p9011 .nil)))) (by decide +kernel)
private theorem p188443 : Nat.Prime 188443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4882935017 : Nat.Prime 4882935017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (41, 1), (79, 1), (188443, 1)]) (.cons p2 (.cons p41 (.cons p79 (.cons p188443 .nil)))) (by decide +kernel)
private theorem row17468 : Covered 17468 17469 :=
  one (certified_pair (j:=17468) (d:=135) p4882934747 p4882935017 (by decide +kernel))
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p4883493721 : Nat.Prime 4883493721 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (59, 1), (211, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p211 (.cons p467 .nil))))))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p20869633 : Nat.Prime 20869633 :=
  certified_prime (a:=10) (f:=[(2, 9), (3, 2), (7, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p647 .nil)))) (by decide +kernel)
private theorem p4883494123 : Nat.Prime 4883494123 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (20869633, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p20869633 .nil)))) (by decide +kernel)
private theorem row17469 : Covered 17469 17470 :=
  one (certified_pair (j:=17469) (d:=201) p4883493721 p4883494123 (by decide +kernel))
private theorem p9803 : Nat.Prime 9803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (29, 1)]) (.cons p2 (.cons p13 (.cons p29 .nil))) (by decide +kernel)
private theorem p2842871 : Nat.Prime 2842871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (29, 1), (9803, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p9803 .nil)))) (by decide +kernel)
private theorem p4884052379 : Nat.Prime 4884052379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (859, 1), (2842871, 1)]) (.cons p2 (.cons p859 (.cons p2842871 .nil))) (by decide +kernel)
private theorem p140897 : Nat.Prime 140897 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4884053609 : Nat.Prime 4884053609 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (7, 1), (619, 1), (140897, 1)]) (.cons p2 (.cons p7 (.cons p619 (.cons p140897 .nil)))) (by decide +kernel)
private theorem row17470 : Covered 17470 17471 :=
  one (certified_pair (j:=17470) (d:=615) p4884052379 p4884053609 (by decide +kernel))
private theorem p49957 : Nat.Prime 49957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p181 .nil)))) (by decide +kernel)
private theorem p299743 : Nat.Prime 299743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (49957, 1)]) (.cons p2 (.cons p3 (.cons p49957 .nil))) (by decide +kernel)
private theorem p1221152983 : Nat.Prime 1221152983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (97, 1), (299743, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p299743 .nil))))) (by decide +kernel)
private theorem p4884611933 : Nat.Prime 4884611933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1221152983, 1)]) (.cons p2 (.cons p1221152983 .nil)) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p200699 : Nat.Prime 200699 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (4363, 1)]) (.cons p2 (.cons p23 (.cons p4363 .nil))) (by decide +kernel)
private theorem p4884612263 : Nat.Prime 4884612263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (283, 1), (200699, 1)]) (.cons p2 (.cons p43 (.cons p283 (.cons p200699 .nil)))) (by decide +kernel)
private theorem row17471 : Covered 17471 17472 :=
  one (certified_pair (j:=17471) (d:=165) p4884611933 p4884612263 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p4885171171 : Nat.Prime 4885171171 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (211, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p211 (.cons p4127 .nil))))))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p7577 : Nat.Prime 7577 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1)]) (.cons p2 (.cons p947 .nil)) (by decide +kernel)
private theorem p1106243 : Nat.Prime 1106243 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (7577, 1)]) (.cons p2 (.cons p73 (.cons p7577 .nil))) (by decide +kernel)
private theorem p2212487 : Nat.Prime 2212487 :=
  certified_prime (a:=5) (f:=[(2, 1), (1106243, 1)]) (.cons p2 (.cons p1106243 .nil)) (by decide +kernel)
private theorem p4885171297 : Nat.Prime 4885171297 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (23, 1), (2212487, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2212487 .nil)))) (by decide +kernel)
private theorem row17472 : Covered 17472 17473 :=
  one (certified_pair (j:=17472) (d:=63) p4885171171 p4885171297 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p9619 : Nat.Prime 9619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p519427 : Nat.Prime 519427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (9619, 1)]) (.cons p2 (.cons p3 (.cons p9619 .nil))) (by decide +kernel)
private theorem p4885730363 : Nat.Prime 4885730363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4703, 1), (519427, 1)]) (.cons p2 (.cons p4703 (.cons p519427 .nil))) (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p122143261 : Nat.Prime 122143261 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (233, 1), (8737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 (.cons p8737 .nil))))) (by decide +kernel)
private theorem p4885730441 : Nat.Prime 4885730441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (122143261, 1)]) (.cons p2 (.cons p5 (.cons p122143261 .nil))) (by decide +kernel)
private theorem row17473 : Covered 17473 17474 :=
  one (certified_pair (j:=17473) (d:=39) p4885730363 p4885730441 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p281923 : Nat.Prime 281923 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (19, 1), (2473, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2473 .nil)))) (by decide +kernel)
private theorem p4886289437 : Nat.Prime 4886289437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (619, 1), (281923, 1)]) (.cons p2 (.cons p7 (.cons p619 (.cons p281923 .nil)))) (by decide +kernel)
private theorem p6143 : Nat.Prime 6143 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p37 (.cons p83 .nil))) (by decide +kernel)
private theorem p36464849 : Nat.Prime 36464849 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (53, 1), (6143, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p6143 .nil)))) (by decide +kernel)
private theorem p4886289767 : Nat.Prime 4886289767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (67, 1), (36464849, 1)]) (.cons p2 (.cons p67 (.cons p36464849 .nil))) (by decide +kernel)
private theorem row17474 : Covered 17474 17475 :=
  one (certified_pair (j:=17474) (d:=165) p4886289437 p4886289767 (by decide +kernel))
private theorem p2867869 : Nat.Prime 2867869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (29, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p67 .nil))))) (by decide +kernel)
private theorem p4886848777 : Nat.Prime 4886848777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (71, 1), (2867869, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p2867869 .nil)))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4886848891 : Nat.Prime 4886848891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 2), (11, 1), (131, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p131 (.cons p769 .nil))))))) (by decide +kernel)
private theorem row17475 : Covered 17475 17476 :=
  one (certified_pair (j:=17475) (d:=57) p4886848777 p4886848891 (by decide +kernel))
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4887407849 : Nat.Prime 4887407849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (37, 1), (383, 1), (2269, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p383 (.cons p2269 .nil))))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p71191 : Nat.Prime 71191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p113 .nil))))) (by decide +kernel)
private theorem p1281439 : Nat.Prime 1281439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71191, 1)]) (.cons p2 (.cons p3 (.cons p71191 .nil))) (by decide +kernel)
private theorem p4887408347 : Nat.Prime 4887408347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1907, 1), (1281439, 1)]) (.cons p2 (.cons p1907 (.cons p1281439 .nil))) (by decide +kernel)
private theorem row17476 : Covered 17476 17477 :=
  one (certified_pair (j:=17476) (d:=249) p4887407849 p4887408347 (by decide +kernel))
private theorem p213467 : Nat.Prime 213467 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (313, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p313 .nil)))) (by decide +kernel)
private theorem p4887967367 : Nat.Prime 4887967367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (107, 2), (213467, 1)]) (.cons p2 (.cons p107 (.cons p213467 .nil))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p8728513 : Nat.Prime 8728513 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (13, 2), (269, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p269 .nil)))) (by decide +kernel)
private theorem p34914053 : Nat.Prime 34914053 :=
  certified_prime (a:=2) (f:=[(2, 2), (8728513, 1)]) (.cons p2 (.cons p8728513 .nil)) (by decide +kernel)
private theorem p4887967421 : Nat.Prime 4887967421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (34914053, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p34914053 .nil)))) (by decide +kernel)
private theorem row17477 : Covered 17477 17478 :=
  one (certified_pair (j:=17477) (d:=27) p4887967367 p4887967421 (by decide +kernel))
private theorem p116393491 : Nat.Prime 116393491 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 3), (5, 1), (37, 1), (61, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p61 (.cons p191 .nil)))))) (by decide +kernel)
private theorem p4888526623 : Nat.Prime 4888526623 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (116393491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p116393491 .nil)))) (by decide +kernel)
private theorem p81475447 : Nat.Prime 81475447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (41, 1), (73, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p73 (.cons p349 .nil)))))) (by decide +kernel)
private theorem p4888526821 : Nat.Prime 4888526821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (81475447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p81475447 .nil)))) (by decide +kernel)
private theorem row17478 : Covered 17478 17479 :=
  one (certified_pair (j:=17478) (d:=99) p4888526623 p4888526821 (by decide +kernel))
private theorem p151901 : Nat.Prime 151901 :=
  certified_prime (a:=12) (f:=[(2, 2), (5, 2), (7, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4889085587 : Nat.Prime 4889085587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 2), (19, 1), (151901, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p151901 .nil))))) (by decide +kernel)
private theorem p1634053 : Nat.Prime 1634053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 3), (397, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p397 .nil)))) (by decide +kernel)
private theorem p4889086577 : Nat.Prime 4889086577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (17, 1), (1634053, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p1634053 .nil)))) (by decide +kernel)
private theorem row17479 : Covered 17479 17480 :=
  one (certified_pair (j:=17479) (d:=495) p4889085587 p4889086577 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1306693 : Nat.Prime 1306693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (37, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p109 .nil)))) (by decide +kernel)
private theorem p4889645207 : Nat.Prime 4889645207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1871, 1), (1306693, 1)]) (.cons p2 (.cons p1871 (.cons p1306693 .nil))) (by decide +kernel)
private theorem p7841 : Nat.Prime 7841 :=
  certified_prime (a:=12) (f:=[(2, 5), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p15683 : Nat.Prime 15683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7841, 1)]) (.cons p2 (.cons p7841 .nil)) (by decide +kernel)
private theorem p4889645741 : Nat.Prime 4889645741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (17, 1), (131, 1), (15683, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p131 (.cons p15683 .nil)))))) (by decide +kernel)
private theorem row17480 : Covered 17480 17481 :=
  one (certified_pair (j:=17480) (d:=267) p4889645207 p4889645741 (by decide +kernel))
private theorem p700201 : Nat.Prime 700201 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p389 .nil)))) (by decide +kernel)
private theorem p8402413 : Nat.Prime 8402413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (700201, 1)]) (.cons p2 (.cons p3 (.cons p700201 .nil))) (by decide +kernel)
private theorem p4890204367 : Nat.Prime 4890204367 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (8402413, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p8402413 .nil)))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p14771 : Nat.Prime 14771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p4890205429 : Nat.Prime 4890205429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (587, 1), (14771, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p587 (.cons p14771 .nil))))) (by decide +kernel)
private theorem row17481 : Covered 17481 17482 :=
  one (certified_pair (j:=17481) (d:=531) p4890204367 p4890205429 (by decide +kernel))
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12911 : Nat.Prime 12911 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (1291, 1)]) (.cons p2 (.cons p5 (.cons p1291 .nil))) (by decide +kernel)
private theorem p4890764267 : Nat.Prime 4890764267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (5119, 1), (12911, 1)]) (.cons p2 (.cons p37 (.cons p5119 (.cons p12911 .nil)))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p4075637 : Nat.Prime 4075637 :=
  certified_prime (a:=2) (f:=[(2, 2), (233, 1), (4373, 1)]) (.cons p2 (.cons p233 (.cons p4373 .nil))) (by decide +kernel)
private theorem p122269111 : Nat.Prime 122269111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (4075637, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4075637 .nil)))) (by decide +kernel)
private theorem p4890764441 : Nat.Prime 4890764441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (122269111, 1)]) (.cons p2 (.cons p5 (.cons p122269111 .nil))) (by decide +kernel)
private theorem row17482 : Covered 17482 17483 :=
  one (certified_pair (j:=17482) (d:=87) p4890764267 p4890764441 (by decide +kernel))
private theorem p4891323683 : Nat.Prime 4891323683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (73, 1), (463, 1), (10337, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p463 (.cons p10337 .nil))))) (by decide +kernel)
private theorem p1222831 : Nat.Prime 1222831 :=
  certified_prime (a:=28) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p647 .nil))))) (by decide +kernel)
private theorem p4891324001 : Nat.Prime 4891324001 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (5, 3), (1222831, 1)]) (.cons p2 (.cons p5 (.cons p1222831 .nil))) (by decide +kernel)
private theorem row17483 : Covered 17483 17484 :=
  one (certified_pair (j:=17483) (d:=159) p4891323683 p4891324001 (by decide +kernel))
private theorem p7499 : Nat.Prime 7499 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p23 (.cons p163 .nil))) (by decide +kernel)
private theorem p36241 : Nat.Prime 36241 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p4891882663 : Nat.Prime 4891882663 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 2), (7499, 1), (36241, 1)]) (.cons p2 (.cons p3 (.cons p7499 (.cons p36241 .nil)))) (by decide +kernel)
private theorem p113081 : Nat.Prime 113081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p257 .nil)))) (by decide +kernel)
private theorem p4891884061 : Nat.Prime 4891884061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (103, 1), (113081, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p103 (.cons p113081 .nil)))))) (by decide +kernel)
private theorem row17484 : Covered 17484 17485 :=
  one (certified_pair (j:=17484) (d:=699) p4891882663 p4891884061 (by decide +kernel))
private theorem p42829 : Nat.Prime 42829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p83 .nil)))) (by decide +kernel)
private theorem p4892442329 : Nat.Prime 4892442329 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (109, 1), (131, 1), (42829, 1)]) (.cons p2 (.cons p109 (.cons p131 (.cons p42829 .nil)))) (by decide +kernel)
private theorem p9551 : Nat.Prime 9551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p4641787 : Nat.Prime 4641787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (9551, 1)]) (.cons p2 (.cons p3 (.cons p9551 .nil))) (by decide +kernel)
private theorem p4892443499 : Nat.Prime 4892443499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (31, 1), (4641787, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p4641787 .nil)))) (by decide +kernel)
private theorem row17485 : Covered 17485 17486 :=
  one (certified_pair (j:=17485) (d:=585) p4892442329 p4892443499 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p4893002369 : Nat.Prime 4893002369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (101, 1), (461, 1), (821, 1)]) (.cons p2 (.cons p101 (.cons p461 (.cons p821 .nil)))) (by decide +kernel)
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p26731 : Nat.Prime 26731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4893002627 : Nat.Prime 4893002627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (4817, 1), (26731, 1)]) (.cons p2 (.cons p19 (.cons p4817 (.cons p26731 .nil)))) (by decide +kernel)
private theorem row17486 : Covered 17486 17487 :=
  one (certified_pair (j:=17486) (d:=129) p4893002369 p4893002627 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p379699 : Nat.Prime 379699 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (11, 2), (523, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p523 .nil)))) (by decide +kernel)
private theorem p4556389 : Nat.Prime 4556389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379699, 1)]) (.cons p2 (.cons p3 (.cons p379699 .nil))) (by decide +kernel)
private theorem p4893561787 : Nat.Prime 4893561787 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (179, 1), (4556389, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p4556389 .nil)))) (by decide +kernel)
private theorem p1045633 : Nat.Prime 1045633 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 1), (7, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p389 .nil)))) (by decide +kernel)
private theorem p4893562441 : Nat.Prime 4893562441 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (1045633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1045633 .nil))))) (by decide +kernel)
private theorem row17487 : Covered 17487 17488 :=
  one (certified_pair (j:=17487) (d:=327) p4893561787 p4893562441 (by decide +kernel))
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p4894121537 : Nat.Prime 4894121537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (19, 1), (1283, 1), (3137, 1)]) (.cons p2 (.cons p19 (.cons p1283 (.cons p3137 .nil)))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p188235461 : Nat.Prime 188235461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (241, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p241 (.cons p797 .nil))))) (by decide +kernel)
private theorem p4894121987 : Nat.Prime 4894121987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (188235461, 1)]) (.cons p2 (.cons p13 (.cons p188235461 .nil))) (by decide +kernel)
private theorem row17488 : Covered 17488 17489 :=
  one (certified_pair (j:=17488) (d:=225) p4894121537 p4894121987 (by decide +kernel))
private theorem p13789 : Nat.Prime 13789 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p4894681331 : Nat.Prime 4894681331 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (461, 1), (13789, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p461 (.cons p13789 .nil)))))) (by decide +kernel)
private theorem p67891 : Nat.Prime 67891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p73 .nil))))) (by decide +kernel)
private theorem p407347 : Nat.Prime 407347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67891, 1)]) (.cons p2 (.cons p3 (.cons p67891 .nil))) (by decide +kernel)
private theorem p4894681553 : Nat.Prime 4894681553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (751, 1), (407347, 1)]) (.cons p2 (.cons p751 (.cons p407347 .nil))) (by decide +kernel)
private theorem row17489 : Covered 17489 17490 :=
  one (certified_pair (j:=17489) (d:=111) p4894681331 p4894681553 (by decide +kernel))
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2640367 : Nat.Prime 2640367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (47, 1), (3121, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p3121 .nil)))) (by decide +kernel)
private theorem p4895240419 : Nat.Prime 4895240419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (103, 1), (2640367, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p2640367 .nil)))) (by decide +kernel)
private theorem p86869 : Nat.Prime 86869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p127 .nil)))) (by decide +kernel)
private theorem p4895241889 : Nat.Prime 4895241889 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 5), (3, 1), (587, 1), (86869, 1)]) (.cons p2 (.cons p3 (.cons p587 (.cons p86869 .nil)))) (by decide +kernel)
private theorem row17490 : Covered 17490 17491 :=
  one (certified_pair (j:=17490) (d:=735) p4895240419 p4895241889 (by decide +kernel))
private theorem p38713 : Nat.Prime 38713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p1613 .nil))) (by decide +kernel)
private theorem p188300033 : Nat.Prime 188300033 :=
  certified_prime (a:=5) (f:=[(2, 8), (19, 1), (38713, 1)]) (.cons p2 (.cons p19 (.cons p38713 .nil))) (by decide +kernel)
private theorem p4895800859 : Nat.Prime 4895800859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (188300033, 1)]) (.cons p2 (.cons p13 (.cons p188300033 .nil))) (by decide +kernel)
private theorem p416593 : Nat.Prime 416593 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (11, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p263 .nil)))) (by decide +kernel)
private theorem p4895800937 : Nat.Prime 4895800937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (113, 1), (416593, 1)]) (.cons p2 (.cons p13 (.cons p113 (.cons p416593 .nil)))) (by decide +kernel)
private theorem row17491 : Covered 17491 17492 :=
  one (certified_pair (j:=17491) (d:=39) p4895800859 p4895800937 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p42467 : Nat.Prime 42467 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1249, 1)]) (.cons p2 (.cons p17 (.cons p1249 .nil))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p57649 : Nat.Prime 57649 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p4896360167 : Nat.Prime 4896360167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (42467, 1), (57649, 1)]) (.cons p2 (.cons p42467 (.cons p57649 .nil))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p11587 : Nat.Prime 11587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p1931 .nil))) (by decide +kernel)
private theorem p46349 : Nat.Prime 46349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11587, 1)]) (.cons p2 (.cons p11587 .nil)) (by decide +kernel)
private theorem p92699 : Nat.Prime 92699 :=
  certified_prime (a:=2) (f:=[(2, 1), (46349, 1)]) (.cons p2 (.cons p46349 .nil)) (by decide +kernel)
private theorem p4896361181 : Nat.Prime 4896361181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (139, 1), (92699, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p139 (.cons p92699 .nil))))) (by decide +kernel)
private theorem row17492 : Covered 17492 17493 :=
  one (certified_pair (j:=17492) (d:=507) p4896360167 p4896361181 (by decide +kernel))
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p27583 : Nat.Prime 27583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p4597 .nil))) (by decide +kernel)
private theorem p4896920323 : Nat.Prime 4896920323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (1409, 1), (27583, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1409 (.cons p27583 .nil))))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p182177 : Nat.Prime 182177 :=
  certified_prime (a:=3) (f:=[(2, 5), (5693, 1)]) (.cons p2 (.cons p5693 .nil)) (by decide +kernel)
private theorem p2550479 : Nat.Prime 2550479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (182177, 1)]) (.cons p2 (.cons p7 (.cons p182177 .nil))) (by decide +kernel)
private theorem p5100959 : Nat.Prime 5100959 :=
  certified_prime (a:=13) (f:=[(2, 1), (2550479, 1)]) (.cons p2 (.cons p2550479 .nil)) (by decide +kernel)
private theorem p4896920641 : Nat.Prime 4896920641 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 6), (3, 1), (5, 1), (5100959, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5100959 .nil)))) (by decide +kernel)
private theorem row17493 : Covered 17493 17494 :=
  one (certified_pair (j:=17493) (d:=159) p4896920323 p4896920641 (by decide +kernel))
private theorem p629011 : Nat.Prime 629011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (29, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p241 .nil))))) (by decide +kernel)
private theorem p4897479647 : Nat.Prime 4897479647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (229, 1), (629011, 1)]) (.cons p2 (.cons p17 (.cons p229 (.cons p629011 .nil)))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p933209 : Nat.Prime 933209 :=
  certified_prime (a:=3) (f:=[(2, 3), (157, 1), (743, 1)]) (.cons p2 (.cons p157 (.cons p743 .nil))) (by decide +kernel)
private theorem p29862689 : Nat.Prime 29862689 :=
  certified_prime (a:=3) (f:=[(2, 5), (933209, 1)]) (.cons p2 (.cons p933209 .nil)) (by decide +kernel)
private theorem p4897480997 : Nat.Prime 4897480997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (29862689, 1)]) (.cons p2 (.cons p41 (.cons p29862689 .nil))) (by decide +kernel)
private theorem row17494 : Covered 17494 17495 :=
  one (certified_pair (j:=17494) (d:=675) p4897479647 p4897480997 (by decide +kernel))
private theorem p15101 : Nat.Prime 15101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p21866249 : Nat.Prime 21866249 :=
  certified_prime (a:=3) (f:=[(2, 3), (181, 1), (15101, 1)]) (.cons p2 (.cons p181 (.cons p15101 .nil))) (by decide +kernel)
private theorem p4898039777 : Nat.Prime 4898039777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (21866249, 1)]) (.cons p2 (.cons p7 (.cons p21866249 .nil))) (by decide +kernel)
private theorem p4898040611 : Nat.Prime 4898040611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (47, 1), (379, 1), (887, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p47 (.cons p379 (.cons p887 .nil)))))) (by decide +kernel)
private theorem row17495 : Covered 17495 17496 :=
  one (certified_pair (j:=17495) (d:=417) p4898039777 p4898040611 (by decide +kernel))
private theorem p45631 : Nat.Prime 45631 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p273787 : Nat.Prime 273787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (45631, 1)]) (.cons p2 (.cons p3 (.cons p45631 .nil))) (by decide +kernel)
private theorem p1642723 : Nat.Prime 1642723 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (273787, 1)]) (.cons p2 (.cons p3 (.cons p273787 .nil))) (by decide +kernel)
private theorem p4898599987 : Nat.Prime 4898599987 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (71, 1), (1642723, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p1642723 .nil))))) (by decide +kernel)
private theorem p34327 : Nat.Prime 34327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p4898600209 : Nat.Prime 4898600209 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 2), (991, 1), (34327, 1)]) (.cons p2 (.cons p3 (.cons p991 (.cons p34327 .nil)))) (by decide +kernel)
private theorem row17496 : Covered 17496 17497 :=
  one (certified_pair (j:=17496) (d:=111) p4898599987 p4898600209 (by decide +kernel))
private theorem p31741 : Nat.Prime 31741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4899159869 : Nat.Prime 4899159869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (47, 1), (821, 1), (31741, 1)]) (.cons p2 (.cons p47 (.cons p821 (.cons p31741 .nil)))) (by decide +kernel)
private theorem p2150641 : Nat.Prime 2150641 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (5, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p103 .nil))))) (by decide +kernel)
private theorem p4899160199 : Nat.Prime 4899160199 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (17, 1), (67, 1), (2150641, 1)]) (.cons p2 (.cons p17 (.cons p67 (.cons p2150641 .nil)))) (by decide +kernel)
private theorem row17497 : Covered 17497 17498 :=
  one (certified_pair (j:=17497) (d:=165) p4899159869 p4899160199 (by decide +kernel))
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p142949 : Nat.Prime 142949 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2749, 1)]) (.cons p2 (.cons p13 (.cons p2749 .nil))) (by decide +kernel)
private theorem p128939999 : Nat.Prime 128939999 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (41, 1), (142949, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p142949 .nil)))) (by decide +kernel)
private theorem p4899719963 : Nat.Prime 4899719963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (128939999, 1)]) (.cons p2 (.cons p19 (.cons p128939999 .nil))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4899720041 : Nat.Prime 4899720041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (109, 1), (277, 1), (4057, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p277 (.cons p4057 .nil))))) (by decide +kernel)
private theorem row17498 : Covered 17498 17499 :=
  one (certified_pair (j:=17498) (d:=39) p4899719963 p4899720041 (by decide +kernel))
private theorem p14897 : Nat.Prime 14897 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p4588277 : Nat.Prime 4588277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (14897, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p14897 .nil)))) (by decide +kernel)
private theorem p4900279837 : Nat.Prime 4900279837 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (89, 1), (4588277, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p4588277 .nil)))) (by decide +kernel)
private theorem p39233 : Nat.Prime 39233 :=
  certified_prime (a:=3) (f:=[(2, 6), (613, 1)]) (.cons p2 (.cons p613 .nil)) (by decide +kernel)
private theorem p4900280167 : Nat.Prime 4900280167 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (257, 1), (39233, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p39233 .nil)))) (by decide +kernel)
private theorem row17499 : Covered 17499 17500 :=
  one (certified_pair (j:=17499) (d:=165) p4900279837 p4900280167 (by decide +kernel))
private theorem p6037 : Nat.Prime 6037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p2390653 : Nat.Prime 2390653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (6037, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6037 .nil)))) (by decide +kernel)
private theorem p4900838651 : Nat.Prime 4900838651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (41, 1), (2390653, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p2390653 .nil)))) (by decide +kernel)
private theorem p63601 : Nat.Prime 63601 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1780829 : Nat.Prime 1780829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (63601, 1)]) (.cons p2 (.cons p7 (.cons p63601 .nil))) (by decide +kernel)
private theorem p612605177 : Nat.Prime 612605177 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (1780829, 1)]) (.cons p2 (.cons p43 (.cons p1780829 .nil))) (by decide +kernel)
private theorem p4900841417 : Nat.Prime 4900841417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (612605177, 1)]) (.cons p2 (.cons p612605177 .nil)) (by decide +kernel)
private theorem row17500 : Covered 17500 17501 :=
  one (certified_pair (j:=17500) (d:=1383) p4900838651 p4900841417 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p4901399933 : Nat.Prime 4901399933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (53, 1), (107, 1), (1511, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p53 (.cons p107 (.cons p1511 .nil)))))) (by decide +kernel)
private theorem p168781 : Nat.Prime 168781 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p97 .nil))))) (by decide +kernel)
private theorem p222790921 : Nat.Prime 222790921 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (168781, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p168781 .nil))))) (by decide +kernel)
private theorem p4901400263 : Nat.Prime 4901400263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (222790921, 1)]) (.cons p2 (.cons p11 (.cons p222790921 .nil))) (by decide +kernel)
private theorem row17501 : Covered 17501 17502 :=
  one (certified_pair (j:=17501) (d:=165) p4901399933 p4901400263 (by decide +kernel))
private theorem p1080679 : Nat.Prime 1080679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (41, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p191 .nil))))) (by decide +kernel)
private theorem p58356667 : Nat.Prime 58356667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (1080679, 1)]) (.cons p2 (.cons p3 (.cons p1080679 .nil))) (by decide +kernel)
private theorem p4901960029 : Nat.Prime 4901960029 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (58356667, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p58356667 .nil)))) (by decide +kernel)
private theorem p12377 : Nat.Prime 12377 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p22003 : Nat.Prime 22003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p193 .nil)))) (by decide +kernel)
private theorem p4901960359 : Nat.Prime 4901960359 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (12377, 1), (22003, 1)]) (.cons p2 (.cons p3 (.cons p12377 (.cons p22003 .nil)))) (by decide +kernel)
private theorem row17502 : Covered 17502 17503 :=
  one (certified_pair (j:=17502) (d:=165) p4901960029 p4901960359 (by decide +kernel))
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8543 : Nat.Prime 8543 :=
  certified_prime (a:=5) (f:=[(2, 1), (4271, 1)]) (.cons p2 (.cons p4271 .nil)) (by decide +kernel)
private theorem p23911 : Nat.Prime 23911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p797 .nil)))) (by decide +kernel)
private theorem p1225630039 : Nat.Prime 1225630039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8543, 1), (23911, 1)]) (.cons p2 (.cons p3 (.cons p8543 (.cons p23911 .nil)))) (by decide +kernel)
private theorem p4902520157 : Nat.Prime 4902520157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1225630039, 1)]) (.cons p2 (.cons p1225630039 .nil)) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p9643 : Nat.Prime 9643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p1607 .nil))) (by decide +kernel)
private theorem p4902520487 : Nat.Prime 4902520487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (787, 1), (9643, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p787 (.cons p9643 .nil))))) (by decide +kernel)
private theorem row17503 : Covered 17503 17504 :=
  one (certified_pair (j:=17503) (d:=165) p4902520157 p4902520487 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p26539 : Nat.Prime 26539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4423, 1)]) (.cons p2 (.cons p3 (.cons p4423 .nil))) (by decide +kernel)
private theorem p4903080251 : Nat.Prime 4903080251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (739, 1), (26539, 1)]) (.cons p2 (.cons p5 (.cons p739 (.cons p26539 .nil)))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p127711 : Nat.Prime 127711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p4903080713 : Nat.Prime 4903080713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (4799, 1), (127711, 1)]) (.cons p2 (.cons p4799 (.cons p127711 .nil))) (by decide +kernel)
private theorem row17504 : Covered 17504 17505 :=
  one (certified_pair (j:=17504) (d:=231) p4903080251 p4903080713 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p35279 : Nat.Prime 35279 :=
  certified_prime (a:=29) (f:=[(2, 1), (31, 1), (569, 1)]) (.cons p2 (.cons p31 (.cons p569 .nil))) (by decide +kernel)
private theorem p6985243 : Nat.Prime 6985243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (35279, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p35279 .nil)))) (by decide +kernel)
private theorem p4903640587 : Nat.Prime 4903640587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (6985243, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6985243 .nil)))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1318183 : Nat.Prime 1318183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (31, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p373 .nil))))) (by decide +kernel)
private theorem p4903640761 : Nat.Prime 4903640761 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (31, 1), (1318183, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1318183 .nil))))) (by decide +kernel)
private theorem row17505 : Covered 17505 17506 :=
  one (certified_pair (j:=17505) (d:=87) p4903640587 p4903640761 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4904200883 : Nat.Prime 4904200883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (73, 1), (1217, 1), (3943, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p1217 (.cons p3943 .nil))))) (by decide +kernel)
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p91387 : Nat.Prime 91387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5077, 1)]) (.cons p2 (.cons p3 (.cons p5077 .nil))) (by decide +kernel)
private theorem p548323 : Nat.Prime 548323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (91387, 1)]) (.cons p2 (.cons p3 (.cons p91387 .nil))) (by decide +kernel)
private theorem p4904200913 : Nat.Prime 4904200913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (43, 1), (548323, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p548323 .nil)))) (by decide +kernel)
private theorem row17506 : Covered 17506 17507 :=
  one (certified_pair (j:=17506) (d:=15) p4904200883 p4904200913 (by decide +kernel))
private theorem p7069 : Nat.Prime 7069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p834143 : Nat.Prime 834143 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (7069, 1)]) (.cons p2 (.cons p59 (.cons p7069 .nil))) (by decide +kernel)
private theorem p70068013 : Nat.Prime 70068013 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (7, 1), (834143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p834143 .nil)))) (by decide +kernel)
private theorem p4904760911 : Nat.Prime 4904760911 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (70068013, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p70068013 .nil)))) (by decide +kernel)
private theorem p28411 : Nat.Prime 28411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p947 .nil)))) (by decide +kernel)
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p43159 : Nat.Prime 43159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7193, 1)]) (.cons p2 (.cons p3 (.cons p7193 .nil))) (by decide +kernel)
private theorem p4904761397 : Nat.Prime 4904761397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (28411, 1), (43159, 1)]) (.cons p2 (.cons p28411 (.cons p43159 .nil))) (by decide +kernel)
private theorem row17507 : Covered 17507 17508 :=
  one (certified_pair (j:=17507) (d:=243) p4904760911 p4904761397 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p10663 : Nat.Prime 10663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p51097097 : Nat.Prime 51097097 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1), (10663, 1)]) (.cons p2 (.cons p599 (.cons p10663 .nil))) (by decide +kernel)
private theorem p4905321313 : Nat.Prime 4905321313 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (51097097, 1)]) (.cons p2 (.cons p3 (.cons p51097097 .nil))) (by decide +kernel)
private theorem p13625893 : Nat.Prime 13625893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (139, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 (.cons p389 .nil))))) (by decide +kernel)
private theorem p54503573 : Nat.Prime 54503573 :=
  certified_prime (a:=2) (f:=[(2, 2), (13625893, 1)]) (.cons p2 (.cons p13625893 .nil)) (by decide +kernel)
private theorem p4905321571 : Nat.Prime 4905321571 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (54503573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p54503573 .nil)))) (by decide +kernel)
private theorem row17508 : Covered 17508 17509 :=
  one (certified_pair (j:=17508) (d:=129) p4905321313 p4905321571 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p1226470213 : Nat.Prime 1226470213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (1619, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1619 (.cons p1913 .nil))))) (by decide +kernel)
private theorem p4905880853 : Nat.Prime 4905880853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1226470213, 1)]) (.cons p2 (.cons p1226470213 .nil)) (by decide +kernel)
private theorem p389047 : Nat.Prime 389047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p157 .nil))))) (by decide +kernel)
private theorem p4905882671 : Nat.Prime 4905882671 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (97, 1), (389047, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 (.cons p389047 .nil))))) (by decide +kernel)
private theorem row17509 : Covered 17509 17510 :=
  one (certified_pair (j:=17509) (d:=909) p4905880853 p4905882671 (by decide +kernel))
private theorem p37741861 : Nat.Prime 37741861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (127, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p127 .nil))))) (by decide +kernel)
private theorem p4906441931 : Nat.Prime 4906441931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (37741861, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37741861 .nil)))) (by decide +kernel)
private theorem p12101 : Nat.Prime 12101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p24203 : Nat.Prime 24203 :=
  certified_prime (a:=2) (f:=[(2, 1), (12101, 1)]) (.cons p2 (.cons p12101 .nil)) (by decide +kernel)
private theorem p484061 : Nat.Prime 484061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (24203, 1)]) (.cons p2 (.cons p5 (.cons p24203 .nil))) (by decide +kernel)
private theorem p4906442297 : Nat.Prime 4906442297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (181, 1), (484061, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p484061 .nil)))) (by decide +kernel)
private theorem row17510 : Covered 17510 17511 :=
  one (certified_pair (j:=17510) (d:=183) p4906441931 p4906442297 (by decide +kernel))
private theorem p1584949 : Nat.Prime 1584949 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p491 .nil)))) (by decide +kernel)
private theorem p408916843 : Nat.Prime 408916843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (1584949, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1584949 .nil)))) (by decide +kernel)
private theorem p4907002117 : Nat.Prime 4907002117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (408916843, 1)]) (.cons p2 (.cons p3 (.cons p408916843 .nil))) (by decide +kernel)
private theorem p6339797 : Nat.Prime 6339797 :=
  certified_prime (a:=2) (f:=[(2, 2), (1584949, 1)]) (.cons p2 (.cons p1584949 .nil)) (by decide +kernel)
private theorem p4907002879 : Nat.Prime 4907002879 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (43, 1), (6339797, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p6339797 .nil)))) (by decide +kernel)
private theorem row17511 : Covered 17511 17512 :=
  one (certified_pair (j:=17511) (d:=381) p4907002117 p4907002879 (by decide +kernel))
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p241847 : Nat.Prime 241847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (10993, 1)]) (.cons p2 (.cons p11 (.cons p10993 .nil))) (by decide +kernel)
private theorem p1451083 : Nat.Prime 1451083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (241847, 1)]) (.cons p2 (.cons p3 (.cons p241847 .nil))) (by decide +kernel)
private theorem p4907562707 : Nat.Prime 4907562707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (89, 1), (1451083, 1)]) (.cons p2 (.cons p19 (.cons p89 (.cons p1451083 .nil)))) (by decide +kernel)
private theorem p30672269 : Nat.Prime 30672269 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (113, 1), (199, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p113 (.cons p199 .nil))))) (by decide +kernel)
private theorem p61344539 : Nat.Prime 61344539 :=
  certified_prime (a:=2) (f:=[(2, 1), (30672269, 1)]) (.cons p2 (.cons p30672269 .nil)) (by decide +kernel)
private theorem p4907563121 : Nat.Prime 4907563121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (61344539, 1)]) (.cons p2 (.cons p5 (.cons p61344539 .nil))) (by decide +kernel)
private theorem row17512 : Covered 17512 17513 :=
  one (certified_pair (j:=17512) (d:=207) p4907562707 p4907563121 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p17509 : Nat.Prime 17509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p1459 .nil))) (by decide +kernel)
private theorem p16808641 : Nat.Prime 16808641 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (5, 1), (17509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17509 .nil)))) (by decide +kernel)
private theorem p4908123173 : Nat.Prime 4908123173 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (73, 1), (16808641, 1)]) (.cons p2 (.cons p73 (.cons p16808641 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p6907 : Nat.Prime 6907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p1151 .nil))) (by decide +kernel)
private theorem p524933 : Nat.Prime 524933 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (6907, 1)]) (.cons p2 (.cons p19 (.cons p6907 .nil))) (by decide +kernel)
private theorem p4908123551 : Nat.Prime 4908123551 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (17, 1), (524933, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p524933 .nil))))) (by decide +kernel)
private theorem row17513 : Covered 17513 17514 :=
  one (certified_pair (j:=17513) (d:=189) p4908123173 p4908123551 (by decide +kernel))
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p221411 : Nat.Prime 221411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (3163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3163 .nil)))) (by decide +kernel)
private theorem p4908681871 : Nat.Prime 4908681871 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (739, 1), (221411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p739 (.cons p221411 .nil))))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4908685813 : Nat.Prime 4908685813 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (43, 1), (223, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 (.cons p223 (.cons p1471 .nil)))))) (by decide +kernel)
private theorem row17514 : Covered 17514 17515 :=
  one (certified_pair (j:=17514) (d:=1971) p4908681871 p4908685813 (by decide +kernel))
private theorem p21313 : Nat.Prime 21313 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p639391 : Nat.Prime 639391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (21313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21313 .nil)))) (by decide +kernel)
private theorem p4909244099 : Nat.Prime 4909244099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (349, 1), (639391, 1)]) (.cons p2 (.cons p11 (.cons p349 (.cons p639391 .nil)))) (by decide +kernel)
private theorem p202393 : Nat.Prime 202393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p4909244609 : Nat.Prime 4909244609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (379, 1), (202393, 1)]) (.cons p2 (.cons p379 (.cons p202393 .nil))) (by decide +kernel)
private theorem row17515 : Covered 17515 17516 :=
  one (certified_pair (j:=17515) (d:=255) p4909244099 p4909244609 (by decide +kernel))
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p4909804703 : Nat.Prime 4909804703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (173, 1), (401, 1), (3217, 1)]) (.cons p2 (.cons p11 (.cons p173 (.cons p401 (.cons p3217 .nil))))) (by decide +kernel)
private theorem p36793 : Nat.Prime 36793 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p4909805093 : Nat.Prime 4909805093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (73, 1), (457, 1), (36793, 1)]) (.cons p2 (.cons p73 (.cons p457 (.cons p36793 .nil)))) (by decide +kernel)
private theorem row17516 : Covered 17516 17517 :=
  one (certified_pair (j:=17516) (d:=195) p4909804703 p4909805093 (by decide +kernel))
private theorem p136399 : Nat.Prime 136399 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (127, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p179 .nil)))) (by decide +kernel)
private theorem p818394001 : Nat.Prime 818394001 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 3), (136399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p136399 .nil)))) (by decide +kernel)
private theorem p4910364007 : Nat.Prime 4910364007 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (818394001, 1)]) (.cons p2 (.cons p3 (.cons p818394001 .nil))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8573 : Nat.Prime 8573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2143, 1)]) (.cons p2 (.cons p2143 .nil)) (by decide +kernel)
private theorem p51439 : Nat.Prime 51439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8573, 1)]) (.cons p2 (.cons p3 (.cons p8573 .nil))) (by decide +kernel)
private theorem p4910366941 : Nat.Prime 4910366941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1), (43, 1), (51439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p43 (.cons p51439 .nil)))))) (by decide +kernel)
private theorem row17517 : Covered 17517 17518 :=
  one (certified_pair (j:=17517) (d:=1467) p4910364007 p4910366941 (by decide +kernel))
private theorem p12853 : Nat.Prime 12853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4910925653 : Nat.Prime 4910925653 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (1619, 1), (12853, 1)]) (.cons p2 (.cons p59 (.cons p1619 (.cons p12853 .nil)))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p84221 : Nat.Prime 84221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4211, 1)]) (.cons p2 (.cons p5 (.cons p4211 .nil))) (by decide +kernel)
private theorem p4910926511 : Nat.Prime 4910926511 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (7, 3), (17, 1), (84221, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p84221 .nil))))) (by decide +kernel)
private theorem row17518 : Covered 17518 17519 :=
  one (certified_pair (j:=17518) (d:=429) p4910925653 p4910926511 (by decide +kernel))
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p87421 : Nat.Prime 87421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p47 .nil))))) (by decide +kernel)
private theorem p4911486623 : Nat.Prime 4911486623 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (4013, 1), (87421, 1)]) (.cons p2 (.cons p7 (.cons p4013 (.cons p87421 .nil)))) (by decide +kernel)
private theorem p493121 : Nat.Prime 493121 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2958727 : Nat.Prime 2958727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (493121, 1)]) (.cons p2 (.cons p3 (.cons p493121 .nil))) (by decide +kernel)
private theorem p4911486821 : Nat.Prime 4911486821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (83, 1), (2958727, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p2958727 .nil)))) (by decide +kernel)
private theorem row17519 : Covered 17519 17520 :=
  one (certified_pair (j:=17519) (d:=99) p4911486623 p4911486821 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p4912047211 : Nat.Prime 4912047211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (683, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p683 (.cons p1489 .nil))))))) (by decide +kernel)
private theorem p22740961 : Nat.Prime 22740961 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 1), (11, 1), (59, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p59 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p4912047577 : Nat.Prime 4912047577 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (22740961, 1)]) (.cons p2 (.cons p3 (.cons p22740961 .nil))) (by decide +kernel)
private theorem row17520 : Covered 17520 17521 :=
  one (certified_pair (j:=17520) (d:=183) p4912047211 p4912047577 (by decide +kernel))
private theorem p4967 : Nat.Prime 4967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p13 (.cons p191 .nil))) (by decide +kernel)
private theorem p29803 : Nat.Prime 29803 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (4967, 1)]) (.cons p2 (.cons p3 (.cons p4967 .nil))) (by decide +kernel)
private theorem p4912607309 : Nat.Prime 4912607309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (29, 2), (29803, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p29803 .nil)))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8501 : Nat.Prime 8501 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 3), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p4912608887 : Nat.Prime 4912608887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (283, 1), (1021, 1), (8501, 1)]) (.cons p2 (.cons p283 (.cons p1021 (.cons p8501 .nil)))) (by decide +kernel)
private theorem row17521 : Covered 17521 17522 :=
  one (certified_pair (j:=17521) (d:=789) p4912607309 p4912608887 (by decide +kernel))
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1035659 : Nat.Prime 1035659 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (61, 1), (653, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p653 .nil)))) (by decide +kernel)
private theorem p2071319 : Nat.Prime 2071319 :=
  certified_prime (a:=17) (f:=[(2, 1), (1035659, 1)]) (.cons p2 (.cons p1035659 .nil)) (by decide +kernel)
private theorem p4913168669 : Nat.Prime 4913168669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (593, 1), (2071319, 1)]) (.cons p2 (.cons p593 (.cons p2071319 .nil))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p129293921 : Nat.Prime 129293921 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (67, 1), (1723, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p1723 .nil))))) (by decide +kernel)
private theorem p4913168999 : Nat.Prime 4913168999 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (19, 1), (129293921, 1)]) (.cons p2 (.cons p19 (.cons p129293921 .nil))) (by decide +kernel)
private theorem row17522 : Covered 17522 17523 :=
  one (certified_pair (j:=17522) (d:=165) p4913168669 p4913168999 (by decide +kernel))
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p4913729533 : Nat.Prime 4913729533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (79, 1), (479, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p479 (.cons p3607 .nil))))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p15149 : Nat.Prime 15149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (541, 1)]) (.cons p2 (.cons p7 (.cons p541 .nil))) (by decide +kernel)
private theorem p163790989 : Nat.Prime 163790989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (53, 1), (15149, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 (.cons p15149 .nil))))) (by decide +kernel)
private theorem p4913729671 : Nat.Prime 4913729671 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (163790989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163790989 .nil)))) (by decide +kernel)
private theorem row17523 : Covered 17523 17524 :=
  one (certified_pair (j:=17523) (d:=69) p4913729533 p4913729671 (by decide +kernel))
private theorem p55844209 : Nat.Prime 55844209 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (7, 1), (59, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p313 .nil))))) (by decide +kernel)
private theorem p4914290393 : Nat.Prime 4914290393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (55844209, 1)]) (.cons p2 (.cons p11 (.cons p55844209 .nil))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p16945829 : Nat.Prime 16945829 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1), (2683, 1)]) (.cons p2 (.cons p1579 (.cons p2683 .nil))) (by decide +kernel)
private theorem p4914290411 : Nat.Prime 4914290411 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (16945829, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p16945829 .nil)))) (by decide +kernel)
private theorem row17524 : Covered 17524 17525 :=
  one (certified_pair (j:=17524) (d:=9) p4914290393 p4914290411 (by decide +kernel))
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p10684459 : Nat.Prime 10684459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (151, 1), (3931, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p3931 .nil)))) (by decide +kernel)
private theorem p4914851141 : Nat.Prime 4914851141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (10684459, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p10684459 .nil)))) (by decide +kernel)
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p4914851327 : Nat.Prime 4914851327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 2), (613, 1), (4733, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p613 (.cons p4733 .nil))))) (by decide +kernel)
private theorem row17525 : Covered 17525 17526 :=
  one (certified_pair (j:=17525) (d:=93) p4914851141 p4914851327 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p68269609 : Nat.Prime 68269609 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (11, 1), (59, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p487 .nil))))) (by decide +kernel)
private theorem p273078437 : Nat.Prime 273078437 :=
  certified_prime (a:=2) (f:=[(2, 2), (68269609, 1)]) (.cons p2 (.cons p68269609 .nil)) (by decide +kernel)
private theorem p4915411867 : Nat.Prime 4915411867 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (273078437, 1)]) (.cons p2 (.cons p3 (.cons p273078437 .nil))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4915412329 : Nat.Prime 4915412329 :=
  certified_prime_with_fuel (fuel:=33) (a:=37) (f:=[(2, 3), (3, 1), (19, 1), (31, 1), (89, 1), (3907, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p89 (.cons p3907 .nil)))))) (by decide +kernel)
private theorem row17526 : Covered 17526 17527 :=
  one (certified_pair (j:=17526) (d:=231) p4915411867 p4915412329 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p10973153 : Nat.Prime 10973153 :=
  certified_prime (a:=3) (f:=[(2, 5), (137, 1), (2503, 1)]) (.cons p2 (.cons p137 (.cons p2503 .nil))) (by decide +kernel)
private theorem p153624143 : Nat.Prime 153624143 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (10973153, 1)]) (.cons p2 (.cons p7 (.cons p10973153 .nil))) (by decide +kernel)
private theorem p4915972577 : Nat.Prime 4915972577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (153624143, 1)]) (.cons p2 (.cons p153624143 .nil)) (by decide +kernel)
private theorem p48481 : Nat.Prime 48481 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p491597341 : Nat.Prime 491597341 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 1), (5, 1), (13, 2), (48481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p48481 .nil))))) (by decide +kernel)
private theorem p4915973411 : Nat.Prime 4915973411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (491597341, 1)]) (.cons p2 (.cons p5 (.cons p491597341 .nil))) (by decide +kernel)
private theorem row17527 : Covered 17527 17528 :=
  one (certified_pair (j:=17527) (d:=417) p4915972577 p4915973411 (by decide +kernel))
private theorem p43201 : Nat.Prime 43201 :=
  certified_prime (a:=23) (f:=[(2, 6), (3, 3), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4916533007 : Nat.Prime 4916533007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (739, 1), (43201, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p739 (.cons p43201 .nil))))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p83269 : Nat.Prime 83269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p4916534837 : Nat.Prime 4916534837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (509, 1), (83269, 1)]) (.cons p2 (.cons p29 (.cons p509 (.cons p83269 .nil)))) (by decide +kernel)
private theorem row17528 : Covered 17528 17529 :=
  one (certified_pair (j:=17528) (d:=915) p4916533007 p4916534837 (by decide +kernel))
private theorem p4917093793 : Nat.Prime 4917093793 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 5), (3, 1), (13, 1), (821, 1), (4799, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p821 (.cons p4799 .nil))))) (by decide +kernel)
private theorem p11689 : Nat.Prime 11689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p487 .nil))) (by decide +kernel)
private theorem p3997639 : Nat.Prime 3997639 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (19, 1), (11689, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p11689 .nil)))) (by decide +kernel)
private theorem p4917095971 : Nat.Prime 4917095971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (3997639, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p3997639 .nil))))) (by decide +kernel)
private theorem row17529 : Covered 17529 17530 :=
  one (certified_pair (j:=17529) (d:=1089) p4917093793 p4917095971 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p47317 : Nat.Prime 47317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (3943, 1)]) (.cons p2 (.cons p3 (.cons p3943 .nil))) (by decide +kernel)
private theorem p4917655811 : Nat.Prime 4917655811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (547, 1), (47317, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p547 (.cons p47317 .nil))))) (by decide +kernel)
private theorem p149491 : Nat.Prime 149491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p151 .nil))))) (by decide +kernel)
private theorem p4917655937 : Nat.Prime 4917655937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (257, 1), (149491, 1)]) (.cons p2 (.cons p257 (.cons p149491 .nil))) (by decide +kernel)
private theorem row17530 : Covered 17530 17531 :=
  one (certified_pair (j:=17530) (d:=63) p4917655811 p4917655937 (by decide +kernel))
private theorem p25153 : Nat.Prime 25153 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p8147 : Nat.Prime 8147 :=
  certified_prime (a:=2) (f:=[(2, 1), (4073, 1)]) (.cons p2 (.cons p4073 .nil)) (by decide +kernel)
private theorem p48883 : Nat.Prime 48883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (8147, 1)]) (.cons p2 (.cons p3 (.cons p8147 .nil))) (by decide +kernel)
private theorem p4918216397 : Nat.Prime 4918216397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (25153, 1), (48883, 1)]) (.cons p2 (.cons p25153 (.cons p48883 .nil))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p17791 : Nat.Prime 17791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p593 .nil)))) (by decide +kernel)
private theorem p2241667 : Nat.Prime 2241667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17791, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17791 .nil)))) (by decide +kernel)
private theorem p4918217399 : Nat.Prime 4918217399 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (1097, 1), (2241667, 1)]) (.cons p2 (.cons p1097 (.cons p2241667 .nil))) (by decide +kernel)
private theorem row17531 : Covered 17531 17532 :=
  one (certified_pair (j:=17531) (d:=501) p4918216397 p4918217399 (by decide +kernel))
private theorem p4918777921 : Nat.Prime 4918777921 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 6), (3, 3), (5, 1), (7, 1), (167, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p167 (.cons p487 .nil)))))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p14831 : Nat.Prime 14831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1483, 1)]) (.cons p2 (.cons p5 (.cons p1483 .nil))) (by decide +kernel)
private theorem p29663 : Nat.Prime 29663 :=
  certified_prime (a:=5) (f:=[(2, 1), (14831, 1)]) (.cons p2 (.cons p14831 .nil)) (by decide +kernel)
private theorem p4918777987 : Nat.Prime 4918777987 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (953, 1), (29663, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p953 (.cons p29663 .nil))))) (by decide +kernel)
private theorem row17532 : Covered 17532 17533 :=
  one (certified_pair (j:=17532) (d:=33) p4918777921 p4918777987 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p219437 : Nat.Prime 219437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (461, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p461 .nil)))) (by decide +kernel)
private theorem p4919338667 : Nat.Prime 4919338667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (1019, 1), (219437, 1)]) (.cons p2 (.cons p11 (.cons p1019 (.cons p219437 .nil)))) (by decide +kernel)
private theorem p241903 : Nat.Prime 241903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (89, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p151 .nil)))) (by decide +kernel)
private theorem p614917427 : Nat.Prime 614917427 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (41, 1), (241903, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p241903 .nil)))) (by decide +kernel)
private theorem p4919339417 : Nat.Prime 4919339417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (614917427, 1)]) (.cons p2 (.cons p614917427 .nil)) (by decide +kernel)
private theorem row17533 : Covered 17533 17534 :=
  one (certified_pair (j:=17533) (d:=375) p4919338667 p4919339417 (by decide +kernel))
private theorem p7159 : Nat.Prime 7159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p1193 .nil))) (by decide +kernel)
private theorem p844763 : Nat.Prime 844763 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (7159, 1)]) (.cons p2 (.cons p59 (.cons p7159 .nil))) (by decide +kernel)
private theorem p351421409 : Nat.Prime 351421409 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (844763, 1)]) (.cons p2 (.cons p13 (.cons p844763 .nil))) (by decide +kernel)
private theorem p4919899727 : Nat.Prime 4919899727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (351421409, 1)]) (.cons p2 (.cons p7 (.cons p351421409 .nil))) (by decide +kernel)
private theorem p18251 : Nat.Prime 18251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p328519 : Nat.Prime 328519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (18251, 1)]) (.cons p2 (.cons p3 (.cons p18251 .nil))) (by decide +kernel)
private theorem p94613473 : Nat.Prime 94613473 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (328519, 1)]) (.cons p2 (.cons p3 (.cons p328519 .nil))) (by decide +kernel)
private theorem p4919900597 : Nat.Prime 4919900597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (94613473, 1)]) (.cons p2 (.cons p13 (.cons p94613473 .nil))) (by decide +kernel)
private theorem row17534 : Covered 17534 17535 :=
  one (certified_pair (j:=17534) (d:=435) p4919899727 p4919900597 (by decide +kernel))
private theorem p4920460117 : Nat.Prime 4920460117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (83, 1), (179, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p83 (.cons p179 (.cons p193 .nil))))))) (by decide +kernel)
private theorem p164015417 : Nat.Prime 164015417 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (41, 1), (43, 1), (401, 1)]) (.cons p2 (.cons p29 (.cons p41 (.cons p43 (.cons p401 .nil))))) (by decide +kernel)
private theorem p4920462511 : Nat.Prime 4920462511 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (164015417, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p164015417 .nil)))) (by decide +kernel)
private theorem row17535 : Covered 17535 17536 :=
  one (certified_pair (j:=17535) (d:=1197) p4920460117 p4920462511 (by decide +kernel))
private theorem p9467 : Nat.Prime 9467 :=
  certified_prime (a:=2) (f:=[(2, 1), (4733, 1)]) (.cons p2 (.cons p4733 .nil)) (by decide +kernel)
private theorem p79371329 : Nat.Prime 79371329 :=
  certified_prime (a:=3) (f:=[(2, 6), (131, 1), (9467, 1)]) (.cons p2 (.cons p131 (.cons p9467 .nil))) (by decide +kernel)
private theorem p4921022399 : Nat.Prime 4921022399 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (31, 1), (79371329, 1)]) (.cons p2 (.cons p31 (.cons p79371329 .nil))) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p4921022597 : Nat.Prime 4921022597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (101, 1), (419, 1), (4153, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p419 (.cons p4153 .nil))))) (by decide +kernel)
private theorem row17536 : Covered 17536 17537 :=
  one (certified_pair (j:=17536) (d:=99) p4921022399 p4921022597 (by decide +kernel))
private theorem p6869 : Nat.Prime 6869 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p17 (.cons p101 .nil))) (by decide +kernel)
private theorem p6397 : Nat.Prime 6397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p25589 : Nat.Prime 25589 :=
  certified_prime (a:=2) (f:=[(2, 2), (6397, 1)]) (.cons p2 (.cons p6397 .nil)) (by decide +kernel)
private theorem p4921583549 : Nat.Prime 4921583549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (6869, 1), (25589, 1)]) (.cons p2 (.cons p7 (.cons p6869 (.cons p25589 .nil)))) (by decide +kernel)
private theorem p47569 : Nat.Prime 47569 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p991 .nil))) (by decide +kernel)
private theorem p4921583879 : Nat.Prime 4921583879 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 2), (179, 1), (47569, 1)]) (.cons p2 (.cons p17 (.cons p179 (.cons p47569 .nil)))) (by decide +kernel)
private theorem row17537 : Covered 17537 17538 :=
  one (certified_pair (j:=17537) (d:=165) p4921583549 p4921583879 (by decide +kernel))
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p273452489 : Nat.Prime 273452489 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (269, 1), (4099, 1)]) (.cons p2 (.cons p31 (.cons p269 (.cons p4099 .nil)))) (by decide +kernel)
private theorem p4922144803 : Nat.Prime 4922144803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (273452489, 1)]) (.cons p2 (.cons p3 (.cons p273452489 .nil))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p250109 : Nat.Prime 250109 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (2017, 1)]) (.cons p2 (.cons p31 (.cons p2017 .nil))) (by decide +kernel)
private theorem p4922145121 : Nat.Prime 4922145121 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (41, 1), (250109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p250109 .nil))))) (by decide +kernel)
private theorem row17538 : Covered 17538 17539 :=
  one (certified_pair (j:=17538) (d:=159) p4922144803 p4922145121 (by decide +kernel))
private theorem p4922705987 : Nat.Prime 4922705987 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (79, 1), (103, 1), (107, 1), (257, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p103 (.cons p107 (.cons p257 .nil)))))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p76917289 : Nat.Prime 76917289 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (353, 1), (1297, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 (.cons p1297 .nil))))) (by decide +kernel)
private theorem p4922706497 : Nat.Prime 4922706497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (76917289, 1)]) (.cons p2 (.cons p76917289 .nil)) (by decide +kernel)
private theorem row17539 : Covered 17539 17540 :=
  one (certified_pair (j:=17539) (d:=255) p4922705987 p4922706497 (by decide +kernel))
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p11321 : Nat.Prime 11321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p283 .nil))) (by decide +kernel)
private theorem p22643 : Nat.Prime 22643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11321, 1)]) (.cons p2 (.cons p11321 .nil)) (by decide +kernel)
private theorem p4923267491 : Nat.Prime 4923267491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (1279, 1), (22643, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1279 (.cons p22643 .nil))))) (by decide +kernel)
private theorem p4923267617 : Nat.Prime 4923267617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (349, 1), (587, 1), (751, 1)]) (.cons p2 (.cons p349 (.cons p587 (.cons p751 .nil)))) (by decide +kernel)
private theorem row17540 : Covered 17540 17541 :=
  one (certified_pair (j:=17540) (d:=63) p4923267491 p4923267617 (by decide +kernel))
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p1963249 : Nat.Prime 1963249 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (5843, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5843 .nil)))) (by decide +kernel)
private theorem p4923828493 : Nat.Prime 4923828493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (1963249, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p1963249 .nil))))) (by decide +kernel)
private theorem p511939 : Nat.Prime 511939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p239 .nil))))) (by decide +kernel)
private theorem p4923829303 : Nat.Prime 4923829303 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (229, 1), (511939, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 (.cons p511939 .nil))))) (by decide +kernel)
private theorem row17541 : Covered 17541 17542 :=
  one (certified_pair (j:=17541) (d:=405) p4923828493 p4923829303 (by decide +kernel))
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p4924390109 : Nat.Prime 4924390109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (79, 1), (487, 1), (2909, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p487 (.cons p2909 .nil))))) (by decide +kernel)
private theorem p498521 : Nat.Prime 498521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 2), (103, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4924390439 : Nat.Prime 4924390439 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (449, 1), (498521, 1)]) (.cons p2 (.cons p11 (.cons p449 (.cons p498521 .nil)))) (by decide +kernel)
private theorem row17542 : Covered 17542 17543 :=
  one (certified_pair (j:=17542) (d:=165) p4924390109 p4924390439 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p4924950101 : Nat.Prime 4924950101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (19, 1), (353, 1), (1049, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p353 (.cons p1049 .nil)))))) (by decide +kernel)
private theorem p27581 : Nat.Prime 27581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p197 .nil)))) (by decide +kernel)
private theorem p55163 : Nat.Prime 55163 :=
  certified_prime (a:=2) (f:=[(2, 1), (27581, 1)]) (.cons p2 (.cons p27581 .nil)) (by decide +kernel)
private theorem p7943473 : Nat.Prime 7943473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (55163, 1)]) (.cons p2 (.cons p3 (.cons p55163 .nil))) (by decide +kernel)
private theorem p2462476631 : Nat.Prime 2462476631 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (31, 1), (7943473, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p7943473 .nil)))) (by decide +kernel)
private theorem p4924953263 : Nat.Prime 4924953263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2462476631, 1)]) (.cons p2 (.cons p2462476631 .nil)) (by decide +kernel)
private theorem row17543 : Covered 17543 17544 :=
  one (certified_pair (j:=17543) (d:=1581) p4924950101 p4924953263 (by decide +kernel))
private theorem p174071 : Nat.Prime 174071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 2), (103, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p820918837 : Nat.Prime 820918837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (131, 1), (174071, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p174071 .nil)))) (by decide +kernel)
private theorem p4925513023 : Nat.Prime 4925513023 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (820918837, 1)]) (.cons p2 (.cons p3 (.cons p820918837 .nil))) (by decide +kernel)
private theorem p46327 : Nat.Prime 46327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p185309 : Nat.Prime 185309 :=
  certified_prime (a:=2) (f:=[(2, 2), (46327, 1)]) (.cons p2 (.cons p46327 .nil)) (by decide +kernel)
private theorem p4925513221 : Nat.Prime 4925513221 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (443, 1), (185309, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p443 (.cons p185309 .nil))))) (by decide +kernel)
private theorem row17544 : Covered 17544 17545 :=
  one (certified_pair (j:=17544) (d:=99) p4925513023 p4925513221 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p36587 : Nat.Prime 36587 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1663, 1)]) (.cons p2 (.cons p11 (.cons p1663 .nil))) (by decide +kernel)
private theorem p6585661 : Nat.Prime 6585661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (36587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p36587 .nil)))) (by decide +kernel)
private theorem p4926074429 : Nat.Prime 4926074429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (6585661, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p6585661 .nil)))) (by decide +kernel)
private theorem p634313 : Nat.Prime 634313 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p241 .nil)))) (by decide +kernel)
private theorem p4926074759 : Nat.Prime 4926074759 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (353, 1), (634313, 1)]) (.cons p2 (.cons p11 (.cons p353 (.cons p634313 .nil)))) (by decide +kernel)
private theorem row17545 : Covered 17545 17546 :=
  one (certified_pair (j:=17545) (d:=165) p4926074429 p4926074759 (by decide +kernel))
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p151813 : Nat.Prime 151813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4217, 1)]) (.cons p2 (.cons p3 (.cons p4217 .nil))) (by decide +kernel)
private theorem p4926635477 : Nat.Prime 4926635477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (61, 1), (151813, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p61 (.cons p151813 .nil))))) (by decide +kernel)
private theorem p90397 : Nat.Prime 90397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 6), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p22599251 : Nat.Prime 22599251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (90397, 1)]) (.cons p2 (.cons p5 (.cons p90397 .nil))) (by decide +kernel)
private theorem p4926636719 : Nat.Prime 4926636719 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (109, 1), (22599251, 1)]) (.cons p2 (.cons p109 (.cons p22599251 .nil))) (by decide +kernel)
private theorem row17546 : Covered 17546 17547 :=
  one (certified_pair (j:=17546) (d:=621) p4926635477 p4926636719 (by decide +kernel))
private theorem p5519 : Nat.Prime 5519 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p14879 : Nat.Prime 14879 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (173, 1)]) (.cons p2 (.cons p43 (.cons p173 .nil))) (by decide +kernel)
private theorem p29759 : Nat.Prime 29759 :=
  certified_prime (a:=7) (f:=[(2, 1), (14879, 1)]) (.cons p2 (.cons p14879 .nil)) (by decide +kernel)
private theorem p4927197631 : Nat.Prime 4927197631 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (5519, 1), (29759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5519 (.cons p29759 .nil))))) (by decide +kernel)
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p11699 : Nat.Prime 11699 :=
  certified_prime (a:=2) (f:=[(2, 1), (5849, 1)]) (.cons p2 (.cons p5849 .nil)) (by decide +kernel)
private theorem p4927197637 : Nat.Prime 4927197637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11699, 2)]) (.cons p2 (.cons p3 (.cons p11699 .nil))) (by decide +kernel)
private theorem row17547 : Covered 17547 17548 :=
  one (certified_pair (j:=17547) (d:=3) p4927197631 p4927197637 (by decide +kernel))
private theorem p22691 : Nat.Prime 22691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2269, 1)]) (.cons p2 (.cons p5 (.cons p2269 .nil))) (by decide +kernel)
private theorem p351982793 : Nat.Prime 351982793 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (277, 1), (22691, 1)]) (.cons p2 (.cons p7 (.cons p277 (.cons p22691 .nil)))) (by decide +kernel)
private theorem p4927759103 : Nat.Prime 4927759103 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (351982793, 1)]) (.cons p2 (.cons p7 (.cons p351982793 .nil))) (by decide +kernel)
private theorem p623767 : Nat.Prime 623767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p727 .nil))))) (by decide +kernel)
private theorem p4927759301 : Nat.Prime 4927759301 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (79, 1), (623767, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p623767 .nil)))) (by decide +kernel)
private theorem row17548 : Covered 17548 17549 :=
  one (certified_pair (j:=17548) (d:=99) p4927759103 p4927759301 (by decide +kernel))
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p14923 : Nat.Prime 14923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (829, 1)]) (.cons p2 (.cons p3 (.cons p829 .nil))) (by decide +kernel)
private theorem p4928320751 : Nat.Prime 4928320751 :=
  certified_prime_with_fuel (fuel:=33) (a:=21) (f:=[(2, 1), (5, 3), (1321, 1), (14923, 1)]) (.cons p2 (.cons p5 (.cons p1321 (.cons p14923 .nil)))) (by decide +kernel)
private theorem p4928320853 : Nat.Prime 4928320853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1), (31, 1), (127, 1), (181, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p31 (.cons p127 (.cons p181 .nil))))))) (by decide +kernel)
private theorem row17549 : Covered 17549 17550 :=
  one (certified_pair (j:=17549) (d:=51) p4928320751 p4928320853 (by decide +kernel))
private theorem p3352981 : Nat.Prime 3352981 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (41, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p41 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p4928882071 : Nat.Prime 4928882071 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (3352981, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3352981 .nil))))) (by decide +kernel)
private theorem p4928882797 : Nat.Prime 4928882797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (23, 1), (173, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p173 (.cons p1811 .nil)))))) (by decide +kernel)
private theorem row17550 : Covered 17550 17551 :=
  one (certified_pair (j:=17550) (d:=363) p4928882071 p4928882797 (by decide +kernel))
private theorem p2464721921 : Nat.Prime 2464721921 :=
  certified_prime (a:=3) (f:=[(2, 10), (5, 1), (641, 1), (751, 1)]) (.cons p2 (.cons p5 (.cons p641 (.cons p751 .nil)))) (by decide +kernel)
private theorem p4929443843 : Nat.Prime 4929443843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2464721921, 1)]) (.cons p2 (.cons p2464721921 .nil)) (by decide +kernel)
private theorem p25951 : Nat.Prime 25951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 .nil)))) (by decide +kernel)
private theorem p4929444353 : Nat.Prime 4929444353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 9), (7, 1), (53, 1), (25951, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p25951 .nil)))) (by decide +kernel)
private theorem row17551 : Covered 17551 17552 :=
  one (certified_pair (j:=17551) (d:=255) p4929443843 p4929444353 (by decide +kernel))
private theorem p493000537 : Nat.Prime 493000537 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (61, 1), (73, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p73 (.cons p659 .nil)))))) (by decide +kernel)
private theorem p4930005371 : Nat.Prime 4930005371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (493000537, 1)]) (.cons p2 (.cons p5 (.cons p493000537 .nil))) (by decide +kernel)
private theorem p3349189 : Nat.Prime 3349189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (10337, 1)]) (.cons p2 (.cons p3 (.cons p10337 .nil))) (by decide +kernel)
private theorem p616250777 : Nat.Prime 616250777 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (3349189, 1)]) (.cons p2 (.cons p23 (.cons p3349189 .nil))) (by decide +kernel)
private theorem p4930006217 : Nat.Prime 4930006217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (616250777, 1)]) (.cons p2 (.cons p616250777 .nil)) (by decide +kernel)
private theorem row17552 : Covered 17552 17553 :=
  one (certified_pair (j:=17552) (d:=423) p4930005371 p4930006217 (by decide +kernel))
private theorem p10211 : Nat.Prime 10211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p3124567 : Nat.Prime 3124567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (10211, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p10211 .nil)))) (by decide +kernel)
private theorem p4930566727 : Nat.Prime 4930566727 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (263, 1), (3124567, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p3124567 .nil)))) (by decide +kernel)
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p1538879 : Nat.Prime 1538879 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 2), (6359, 1)]) (.cons p2 (.cons p11 (.cons p6359 .nil))) (by decide +kernel)
private theorem p4930568317 : Nat.Prime 4930568317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (89, 1), (1538879, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1538879 .nil)))) (by decide +kernel)
private theorem row17553 : Covered 17553 17554 :=
  one (certified_pair (j:=17553) (d:=795) p4930566727 p4930568317 (by decide +kernel))
private theorem p4931128973 : Nat.Prime 4931128973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 2), (37, 1), (139, 1), (283, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p37 (.cons p139 (.cons p283 .nil)))))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p45161 : Nat.Prime 45161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1129, 1)]) (.cons p2 (.cons p5 (.cons p1129 .nil))) (by decide +kernel)
private theorem p4931129591 : Nat.Prime 4931129591 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (61, 1), (179, 1), (45161, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p179 (.cons p45161 .nil))))) (by decide +kernel)
private theorem row17554 : Covered 17554 17555 :=
  one (certified_pair (j:=17554) (d:=309) p4931128973 p4931129591 (by decide +kernel))
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p313163 : Nat.Prime 313163 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (5051, 1)]) (.cons p2 (.cons p31 (.cons p5051 .nil))) (by decide +kernel)
private theorem p2465845463 : Nat.Prime 2465845463 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (127, 1), (313163, 1)]) (.cons p2 (.cons p31 (.cons p127 (.cons p313163 .nil)))) (by decide +kernel)
private theorem p4931690927 : Nat.Prime 4931690927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2465845463, 1)]) (.cons p2 (.cons p2465845463 .nil)) (by decide +kernel)
private theorem p959473 : Nat.Prime 959473 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 3), (2221, 1)]) (.cons p2 (.cons p3 (.cons p2221 .nil))) (by decide +kernel)
private theorem p4931691221 : Nat.Prime 4931691221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (257, 1), (959473, 1)]) (.cons p2 (.cons p5 (.cons p257 (.cons p959473 .nil)))) (by decide +kernel)
private theorem row17555 : Covered 17555 17556 :=
  one (certified_pair (j:=17555) (d:=147) p4931690927 p4931691221 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p4932252817 : Nat.Prime 4932252817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (167, 1), (521, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p521 (.cons p1181 .nil))))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p547663 : Nat.Prime 547663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p941 .nil)))) (by decide +kernel)
private theorem p4932252979 : Nat.Prime 4932252979 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (79, 1), (547663, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 (.cons p547663 .nil))))) (by decide +kernel)
private theorem row17556 : Covered 17556 17557 :=
  one (certified_pair (j:=17556) (d:=81) p4932252817 p4932252979 (by decide +kernel))
private theorem p4932814541 : Nat.Prime 4932814541 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (311, 1), (719, 1), (1103, 1)]) (.cons p2 (.cons p5 (.cons p311 (.cons p719 (.cons p1103 .nil))))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p34591 : Nat.Prime 34591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p2466407483 : Nat.Prime 2466407483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (463, 1), (34591, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p463 (.cons p34591 .nil))))) (by decide +kernel)
private theorem p4932814967 : Nat.Prime 4932814967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2466407483, 1)]) (.cons p2 (.cons p2466407483 .nil)) (by decide +kernel)
private theorem row17557 : Covered 17557 17558 :=
  one (certified_pair (j:=17557) (d:=213) p4932814541 p4932814967 (by decide +kernel))
private theorem p57131 : Nat.Prime 57131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p197 .nil)))) (by decide +kernel)
private theorem p1233344029 : Nat.Prime 1233344029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (257, 1), (57131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 (.cons p57131 .nil))))) (by decide +kernel)
private theorem p4933376117 : Nat.Prime 4933376117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1233344029, 1)]) (.cons p2 (.cons p1233344029 .nil)) (by decide +kernel)
private theorem p2298871 : Nat.Prime 2298871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p4933377167 : Nat.Prime 4933377167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (37, 1), (2298871, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p2298871 .nil)))) (by decide +kernel)
private theorem row17558 : Covered 17558 17559 :=
  one (certified_pair (j:=17558) (d:=525) p4933376117 p4933377167 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4933938391 : Nat.Prime 4933938391 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (71, 1), (89, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p71 (.cons p89 (.cons p1531 .nil))))))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p1084859 : Nat.Prime 1084859 :=
  certified_prime (a:=2) (f:=[(2, 1), (313, 1), (1733, 1)]) (.cons p2 (.cons p313 (.cons p1733 .nil))) (by decide +kernel)
private theorem p4933938733 : Nat.Prime 4933938733 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (379, 1), (1084859, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p1084859 .nil)))) (by decide +kernel)
private theorem row17559 : Covered 17559 17560 :=
  one (certified_pair (j:=17559) (d:=171) p4933938391 p4933938733 (by decide +kernel))
private theorem p20047 : Nat.Prime 20047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p120283 : Nat.Prime 120283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20047, 1)]) (.cons p2 (.cons p3 (.cons p20047 .nil))) (by decide +kernel)
private theorem p481133 : Nat.Prime 481133 :=
  certified_prime (a:=2) (f:=[(2, 2), (120283, 1)]) (.cons p2 (.cons p120283 .nil)) (by decide +kernel)
private theorem p4934500049 : Nat.Prime 4934500049 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (641, 1), (481133, 1)]) (.cons p2 (.cons p641 (.cons p481133 .nil))) (by decide +kernel)
private theorem p224295499 : Nat.Prime 224295499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1), (163, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p163 .nil))))) (by decide +kernel)
private theorem p4934500979 : Nat.Prime 4934500979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (224295499, 1)]) (.cons p2 (.cons p11 (.cons p224295499 .nil))) (by decide +kernel)
private theorem row17560 : Covered 17560 17561 :=
  one (certified_pair (j:=17560) (d:=465) p4934500049 p4934500979 (by decide +kernel))
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p35111 : Nat.Prime 35111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (3511, 1)]) (.cons p2 (.cons p5 (.cons p3511 .nil))) (by decide +kernel)
private theorem p11165299 : Nat.Prime 11165299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (35111, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p35111 .nil)))) (by decide +kernel)
private theorem p4935062159 : Nat.Prime 4935062159 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (13, 1), (17, 1), (11165299, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p11165299 .nil)))) (by decide +kernel)
private theorem p12301 : Nat.Prime 12301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p112160519 : Nat.Prime 112160519 :=
  certified_prime (a:=7) (f:=[(2, 1), (47, 1), (97, 1), (12301, 1)]) (.cons p2 (.cons p47 (.cons p97 (.cons p12301 .nil)))) (by decide +kernel)
private theorem p4935062837 : Nat.Prime 4935062837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (112160519, 1)]) (.cons p2 (.cons p11 (.cons p112160519 .nil))) (by decide +kernel)
private theorem row17561 : Covered 17561 17562 :=
  one (certified_pair (j:=17561) (d:=339) p4935062159 p4935062837 (by decide +kernel))
private theorem p51461 : Nat.Prime 51461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p83 .nil)))) (by decide +kernel)
private theorem p4935624511 : Nat.Prime 4935624511 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (139, 1), (51461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p139 (.cons p51461 .nil)))))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p4935624517 : Nat.Prime 4935624517 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 6), (1301, 2)]) (.cons p2 (.cons p3 (.cons p1301 .nil))) (by decide +kernel)
private theorem row17562 : Covered 17562 17563 :=
  one (certified_pair (j:=17562) (d:=3) p4935624511 p4935624517 (by decide +kernel))
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1051147 : Nat.Prime 1051147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2539 .nil)))) (by decide +kernel)
private theorem p4936186313 : Nat.Prime 4936186313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (587, 1), (1051147, 1)]) (.cons p2 (.cons p587 (.cons p1051147 .nil))) (by decide +kernel)
private theorem p4936186811 : Nat.Prime 4936186811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (67, 1), (191, 1), (2269, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p67 (.cons p191 (.cons p2269 .nil)))))) (by decide +kernel)
private theorem row17563 : Covered 17563 17564 :=
  one (certified_pair (j:=17563) (d:=249) p4936186313 p4936186811 (by decide +kernel))
private theorem p7043 : Nat.Prime 7043 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (503, 1)]) (.cons p2 (.cons p7 (.cons p503 .nil))) (by decide +kernel)
private theorem p145198489 : Nat.Prime 145198489 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (859, 1), (7043, 1)]) (.cons p2 (.cons p3 (.cons p859 (.cons p7043 .nil)))) (by decide +kernel)
private theorem p4936748627 : Nat.Prime 4936748627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (145198489, 1)]) (.cons p2 (.cons p17 (.cons p145198489 .nil))) (by decide +kernel)
private theorem p44078113 : Nat.Prime 44078113 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (13, 1), (61, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p193 .nil))))) (by decide +kernel)
private theorem p4936748657 : Nat.Prime 4936748657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (44078113, 1)]) (.cons p2 (.cons p7 (.cons p44078113 .nil))) (by decide +kernel)
private theorem row17564 : Covered 17564 17565 :=
  one (certified_pair (j:=17564) (d:=15) p4936748627 p4936748657 (by decide +kernel))
private theorem p5861 : Nat.Prime 5861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p293 .nil))) (by decide +kernel)
private theorem p1265977 : Nat.Prime 1265977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (5861, 1)]) (.cons p2 (.cons p3 (.cons p5861 .nil))) (by decide +kernel)
private theorem p12659771 : Nat.Prime 12659771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1265977, 1)]) (.cons p2 (.cons p5 (.cons p1265977 .nil))) (by decide +kernel)
private theorem p4937310691 : Nat.Prime 4937310691 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (12659771, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p12659771 .nil))))) (by decide +kernel)
private theorem p79613 : Nat.Prime 79613 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1531, 1)]) (.cons p2 (.cons p13 (.cons p1531 .nil))) (by decide +kernel)
private theorem p159227 : Nat.Prime 159227 :=
  certified_prime (a:=2) (f:=[(2, 1), (79613, 1)]) (.cons p2 (.cons p79613 .nil)) (by decide +kernel)
private theorem p4937310817 : Nat.Prime 4937310817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (17, 1), (19, 1), (159227, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p159227 .nil))))) (by decide +kernel)
private theorem row17565 : Covered 17565 17566 :=
  one (certified_pair (j:=17565) (d:=63) p4937310691 p4937310817 (by decide +kernel))
private theorem p11087 : Nat.Prime 11087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p241 .nil))) (by decide +kernel)
private theorem p66523 : Nat.Prime 66523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11087, 1)]) (.cons p2 (.cons p3 (.cons p11087 .nil))) (by decide +kernel)
private theorem p1463507 : Nat.Prime 1463507 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (66523, 1)]) (.cons p2 (.cons p11 (.cons p66523 .nil))) (by decide +kernel)
private theorem p4937872619 : Nat.Prime 4937872619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (241, 1), (1463507, 1)]) (.cons p2 (.cons p7 (.cons p241 (.cons p1463507 .nil)))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p36307891 : Nat.Prime 36307891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (569, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p569 (.cons p709 .nil))))) (by decide +kernel)
private theorem p4937873177 : Nat.Prime 4937873177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (36307891, 1)]) (.cons p2 (.cons p17 (.cons p36307891 .nil))) (by decide +kernel)
private theorem row17566 : Covered 17566 17567 :=
  one (certified_pair (j:=17566) (d:=279) p4937872619 p4937873177 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p12409 : Nat.Prime 12409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p4938434549 : Nat.Prime 4938434549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (2689, 1), (12409, 1)]) (.cons p2 (.cons p37 (.cons p2689 (.cons p12409 .nil)))) (by decide +kernel)
private theorem p53959 : Nat.Prime 53959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4938435599 : Nat.Prime 4938435599 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (67, 1), (683, 1), (53959, 1)]) (.cons p2 (.cons p67 (.cons p683 (.cons p53959 .nil)))) (by decide +kernel)
private theorem row17567 : Covered 17567 17568 :=
  one (certified_pair (j:=17567) (d:=525) p4938434549 p4938435599 (by decide +kernel))
private theorem p18061 : Nat.Prime 18061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p4938997183 : Nat.Prime 4938997183 :=
  certified_prime_with_fuel (fuel:=33) (a:=37) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (383, 1), (18061, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p383 (.cons p18061 .nil)))))) (by decide +kernel)
private theorem p7229 : Nat.Prime 7229 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (139, 1)]) (.cons p2 (.cons p13 (.cons p139 .nil))) (by decide +kernel)
private theorem p4938997381 : Nat.Prime 4938997381 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (59, 1), (193, 1), (7229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p193 (.cons p7229 .nil)))))) (by decide +kernel)
private theorem row17568 : Covered 17568 17569 :=
  one (certified_pair (j:=17568) (d:=99) p4938997183 p4938997381 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p8783 : Nat.Prime 8783 :=
  certified_prime (a:=5) (f:=[(2, 1), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p4939559201 : Nat.Prime 4939559201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 2), (19, 1), (37, 1), (8783, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p37 (.cons p8783 .nil))))) (by decide +kernel)
private theorem p21961 : Nat.Prime 21961 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1273739 : Nat.Prime 1273739 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (21961, 1)]) (.cons p2 (.cons p29 (.cons p21961 .nil))) (by decide +kernel)
private theorem p4939559843 : Nat.Prime 4939559843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (277, 1), (1273739, 1)]) (.cons p2 (.cons p7 (.cons p277 (.cons p1273739 .nil)))) (by decide +kernel)
private theorem row17569 : Covered 17569 17570 :=
  one (certified_pair (j:=17569) (d:=321) p4939559201 p4939559843 (by decide +kernel))
private theorem p29423 : Nat.Prime 29423 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (313, 1)]) (.cons p2 (.cons p47 (.cons p313 .nil))) (by decide +kernel)
private theorem p4940121701 : Nat.Prime 4940121701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (23, 1), (73, 1), (29423, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p73 (.cons p29423 .nil))))) (by decide +kernel)
private theorem p17053 : Nat.Prime 17053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p68213 : Nat.Prime 68213 :=
  certified_prime (a:=2) (f:=[(2, 2), (17053, 1)]) (.cons p2 (.cons p17053 .nil)) (by decide +kernel)
private theorem p4940121887 : Nat.Prime 4940121887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (739, 1), (68213, 1)]) (.cons p2 (.cons p7 (.cons p739 (.cons p68213 .nil)))) (by decide +kernel)
private theorem row17570 : Covered 17570 17571 :=
  one (certified_pair (j:=17570) (d:=93) p4940121701 p4940121887 (by decide +kernel))
private theorem p61543 : Nat.Prime 61543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p263 .nil)))) (by decide +kernel)
private theorem p615431 : Nat.Prime 615431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (61543, 1)]) (.cons p2 (.cons p5 (.cons p61543 .nil))) (by decide +kernel)
private theorem p1230863 : Nat.Prime 1230863 :=
  certified_prime (a:=5) (f:=[(2, 1), (615431, 1)]) (.cons p2 (.cons p615431 .nil)) (by decide +kernel)
private theorem p4940684083 : Nat.Prime 4940684083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (223, 1), (1230863, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p1230863 .nil)))) (by decide +kernel)
private theorem p4940684113 : Nat.Prime 4940684113 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 2), (13, 1), (349, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p349 (.cons p463 .nil)))))) (by decide +kernel)
private theorem row17571 : Covered 17571 17572 :=
  one (certified_pair (j:=17571) (d:=15) p4940684083 p4940684113 (by decide +kernel))
private theorem p5867 : Nat.Prime 5867 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p7 (.cons p419 .nil))) (by decide +kernel)
private theorem p4941246071 : Nat.Prime 4941246071 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (5867, 1), (84221, 1)]) (.cons p2 (.cons p5 (.cons p5867 (.cons p84221 .nil)))) (by decide +kernel)
private theorem p2751251 : Nat.Prime 2751251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (31, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4941246797 : Nat.Prime 4941246797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (449, 1), (2751251, 1)]) (.cons p2 (.cons p449 (.cons p2751251 .nil))) (by decide +kernel)
private theorem row17572 : Covered 17572 17573 :=
  one (certified_pair (j:=17572) (d:=363) p4941246071 p4941246797 (by decide +kernel))
private theorem p409429 : Nat.Prime 409429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (17, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p223 .nil)))) (by decide +kernel)
private theorem p4941808031 : Nat.Prime 4941808031 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (5, 1), (17, 1), (71, 1), (409429, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p71 (.cons p409429 .nil))))) (by decide +kernel)
private theorem p22067 : Nat.Prime 22067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p132403 : Nat.Prime 132403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (22067, 1)]) (.cons p2 (.cons p3 (.cons p22067 .nil))) (by decide +kernel)
private theorem p4941809573 : Nat.Prime 4941809573 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (7, 1), (31, 1), (43, 1), (132403, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p43 (.cons p132403 .nil))))) (by decide +kernel)
private theorem row17573 : Covered 17573 17574 :=
  one (certified_pair (j:=17573) (d:=771) p4941808031 p4941809573 (by decide +kernel))
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p4942371001 : Nat.Prime 4942371001 :=
  certified_prime_with_fuel (fuel:=33) (a:=37) (f:=[(2, 3), (3, 1), (5, 3), (7, 1), (59, 1), (3989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p3989 .nil)))))) (by decide +kernel)
private theorem p6091 : Nat.Prime 6091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p4942371403 : Nat.Prime 4942371403 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (61, 1), (739, 1), (6091, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p739 (.cons p6091 .nil))))) (by decide +kernel)
private theorem row17574 : Covered 17574 17575 :=
  one (certified_pair (j:=17574) (d:=201) p4942371001 p4942371403 (by decide +kernel))
private theorem p1317413 : Nat.Prime 1317413 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (41, 1), (277, 1)]) (.cons p2 (.cons p29 (.cons p41 (.cons p277 .nil)))) (by decide +kernel)
private theorem p4942933577 : Nat.Prime 4942933577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (67, 1), (1317413, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p1317413 .nil)))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9733 : Nat.Prime 9733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p811 .nil))) (by decide +kernel)
private theorem p38933 : Nat.Prime 38933 :=
  certified_prime (a:=2) (f:=[(2, 2), (9733, 1)]) (.cons p2 (.cons p9733 .nil)) (by decide +kernel)
private theorem p494293369 : Nat.Prime 494293369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 2), (38933, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p38933 .nil)))) (by decide +kernel)
private theorem p4942933691 : Nat.Prime 4942933691 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (494293369, 1)]) (.cons p2 (.cons p5 (.cons p494293369 .nil))) (by decide +kernel)
private theorem row17575 : Covered 17575 17576 :=
  one (certified_pair (j:=17575) (d:=57) p4942933577 p4942933691 (by decide +kernel))
private theorem p1049129 : Nat.Prime 1049129 :=
  certified_prime (a:=3) (f:=[(2, 3), (199, 1), (659, 1)]) (.cons p2 (.cons p199 (.cons p659 .nil))) (by decide +kernel)
private theorem p4943495849 : Nat.Prime 4943495849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (31, 1), (1049129, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p1049129 .nil)))) (by decide +kernel)
private theorem p273061 : Nat.Prime 273061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p41 .nil))))) (by decide +kernel)
private theorem p2471748173 : Nat.Prime 2471748173 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (73, 1), (273061, 1)]) (.cons p2 (.cons p31 (.cons p73 (.cons p273061 .nil)))) (by decide +kernel)
private theorem p4943496347 : Nat.Prime 4943496347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2471748173, 1)]) (.cons p2 (.cons p2471748173 .nil)) (by decide +kernel)
private theorem row17576 : Covered 17576 17577 :=
  one (certified_pair (j:=17576) (d:=249) p4943495849 p4943496347 (by decide +kernel))
private theorem p3121249 : Nat.Prime 3121249 :=
  certified_prime (a:=21) (f:=[(2, 5), (3, 1), (13, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p61 .nil))))) (by decide +kernel)
private theorem p68667479 : Nat.Prime 68667479 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (3121249, 1)]) (.cons p2 (.cons p11 (.cons p3121249 .nil))) (by decide +kernel)
private theorem p4944058489 : Nat.Prime 4944058489 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (68667479, 1)]) (.cons p2 (.cons p3 (.cons p68667479 .nil))) (by decide +kernel)
private theorem p4944058699 : Nat.Prime 4944058699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (149, 1), (1117, 1), (4951, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p1117 (.cons p4951 .nil))))) (by decide +kernel)
private theorem row17577 : Covered 17577 17578 :=
  one (certified_pair (j:=17577) (d:=105) p4944058489 p4944058699 (by decide +kernel))
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p101741 : Nat.Prime 101741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5087, 1)]) (.cons p2 (.cons p5 (.cons p5087 .nil))) (by decide +kernel)
private theorem p610447 : Nat.Prime 610447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101741, 1)]) (.cons p2 (.cons p3 (.cons p101741 .nil))) (by decide +kernel)
private theorem p494462071 : Nat.Prime 494462071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (610447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p610447 .nil)))) (by decide +kernel)
private theorem p4944620711 : Nat.Prime 4944620711 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (494462071, 1)]) (.cons p2 (.cons p5 (.cons p494462071 .nil))) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p89137 : Nat.Prime 89137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (619, 1)]) (.cons p2 (.cons p3 (.cons p619 .nil))) (by decide +kernel)
private theorem p356549 : Nat.Prime 356549 :=
  certified_prime (a:=2) (f:=[(2, 2), (89137, 1)]) (.cons p2 (.cons p89137 .nil)) (by decide +kernel)
private theorem p4944621533 : Nat.Prime 4944621533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3467, 1), (356549, 1)]) (.cons p2 (.cons p3467 (.cons p356549 .nil))) (by decide +kernel)
private theorem row17578 : Covered 17578 17579 :=
  one (certified_pair (j:=17578) (d:=411) p4944620711 p4944621533 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p33569 : Nat.Prime 33569 :=
  certified_prime (a:=3) (f:=[(2, 5), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p4945183667 : Nat.Prime 4945183667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (73, 1), (1009, 1), (33569, 1)]) (.cons p2 (.cons p73 (.cons p1009 (.cons p33569 .nil)))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7187767 : Nat.Prime 7187767 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (29, 1), (101, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p101 (.cons p409 .nil))))) (by decide +kernel)
private theorem p4945183697 : Nat.Prime 4945183697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (43, 1), (7187767, 1)]) (.cons p2 (.cons p43 (.cons p7187767 .nil))) (by decide +kernel)
private theorem row17579 : Covered 17579 17580 :=
  one (certified_pair (j:=17579) (d:=15) p4945183667 p4945183697 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p82429103 : Nat.Prime 82429103 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (281, 1), (911, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p281 (.cons p911 .nil))))) (by decide +kernel)
private theorem p4945746181 : Nat.Prime 4945746181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (82429103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p82429103 .nil)))) (by decide +kernel)
private theorem p8293 : Nat.Prime 8293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p24978517 : Nat.Prime 24978517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (251, 1), (8293, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p8293 .nil)))) (by decide +kernel)
private theorem p4945746367 : Nat.Prime 4945746367 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (24978517, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p24978517 .nil)))) (by decide +kernel)
private theorem row17580 : Covered 17580 17581 :=
  one (certified_pair (j:=17580) (d:=93) p4945746181 p4945746367 (by decide +kernel))
private theorem p56208049 : Nat.Prime 56208049 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (13, 4), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4946308313 : Nat.Prime 4946308313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (56208049, 1)]) (.cons p2 (.cons p11 (.cons p56208049 .nil))) (by decide +kernel)
private theorem p106781 : Nat.Prime 106781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p281 .nil)))) (by decide +kernel)
private theorem p4946309483 : Nat.Prime 4946309483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (23, 1), (53, 1), (106781, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p53 (.cons p106781 .nil))))) (by decide +kernel)
private theorem row17581 : Covered 17581 17582 :=
  one (certified_pair (j:=17581) (d:=585) p4946308313 p4946309483 (by decide +kernel))
private theorem p98937431 : Nat.Prime 98937431 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (31, 1), (439, 1), (727, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p439 (.cons p727 .nil))))) (by decide +kernel)
private theorem p4946871551 : Nat.Prime 4946871551 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (98937431, 1)]) (.cons p2 (.cons p5 (.cons p98937431 .nil))) (by decide +kernel)
private theorem p4946871557 : Nat.Prime 4946871557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (23, 2), (139, 2)]) (.cons p2 (.cons p11 (.cons p23 (.cons p139 .nil)))) (by decide +kernel)
private theorem row17582 : Covered 17582 17583 :=
  one (certified_pair (j:=17582) (d:=3) p4946871551 p4946871557 (by decide +kernel))
private theorem p155521 : Nat.Prime 155521 :=
  certified_prime (a:=34) (f:=[(2, 7), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4947434053 : Nat.Prime 4947434053 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (241, 1), (155521, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p241 (.cons p155521 .nil))))) (by decide +kernel)
private theorem p2061431 : Nat.Prime 2061431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 3), (601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p601 .nil)))) (by decide +kernel)
private theorem p164914481 : Nat.Prime 164914481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (2061431, 1)]) (.cons p2 (.cons p5 (.cons p2061431 .nil))) (by decide +kernel)
private theorem p4947434431 : Nat.Prime 4947434431 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (164914481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p164914481 .nil)))) (by decide +kernel)
private theorem row17583 : Covered 17583 17584 :=
  one (certified_pair (j:=17583) (d:=189) p4947434053 p4947434431 (by decide +kernel))
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p2473998161 : Nat.Prime 2473998161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (4933, 1), (6269, 1)]) (.cons p2 (.cons p5 (.cons p4933 (.cons p6269 .nil)))) (by decide +kernel)
private theorem p4947996323 : Nat.Prime 4947996323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2473998161, 1)]) (.cons p2 (.cons p2473998161 .nil)) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p67967 : Nat.Prime 67967 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1999, 1)]) (.cons p2 (.cons p17 (.cons p1999 .nil))) (by decide +kernel)
private theorem p4947997601 : Nat.Prime 4947997601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 2), (7, 1), (13, 1), (67967, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p67967 .nil))))) (by decide +kernel)
private theorem row17584 : Covered 17584 17585 :=
  one (certified_pair (j:=17584) (d:=639) p4947996323 p4947997601 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p251707 : Nat.Prime 251707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p461 .nil))))) (by decide +kernel)
private theorem p4948559621 : Nat.Prime 4948559621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (983, 1), (251707, 1)]) (.cons p2 (.cons p5 (.cons p983 (.cons p251707 .nil)))) (by decide +kernel)
private theorem p27751 : Nat.Prime 27751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3330121 : Nat.Prime 3330121 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (27751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p27751 .nil)))) (by decide +kernel)
private theorem p4948559807 : Nat.Prime 4948559807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (743, 1), (3330121, 1)]) (.cons p2 (.cons p743 (.cons p3330121 .nil))) (by decide +kernel)
private theorem row17585 : Covered 17585 17586 :=
  one (certified_pair (j:=17585) (d:=93) p4948559621 p4948559807 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p4949121403 : Nat.Prime 4949121403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (101, 1), (883, 1), (3083, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p883 (.cons p3083 .nil))))) (by decide +kernel)
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7364767 : Nat.Prime 7364767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (401, 1), (3061, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p3061 .nil)))) (by decide +kernel)
private theorem p29459069 : Nat.Prime 29459069 :=
  certified_prime (a:=2) (f:=[(2, 2), (7364767, 1)]) (.cons p2 (.cons p7364767 .nil)) (by decide +kernel)
private theorem p4949123593 : Nat.Prime 4949123593 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (29459069, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29459069 .nil)))) (by decide +kernel)
private theorem row17586 : Covered 17586 17587 :=
  one (certified_pair (j:=17586) (d:=1095) p4949121403 p4949123593 (by decide +kernel))
private theorem p4949684741 : Nat.Prime 4949684741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (13, 1), (457, 1), (541, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p457 (.cons p541 .nil))))))) (by decide +kernel)
private theorem p60362023 : Nat.Prime 60362023 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (31, 1), (37, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p37 (.cons p179 .nil)))))) (by decide +kernel)
private theorem p4949685887 : Nat.Prime 4949685887 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (41, 1), (60362023, 1)]) (.cons p2 (.cons p41 (.cons p60362023 .nil))) (by decide +kernel)
private theorem row17587 : Covered 17587 17588 :=
  one (certified_pair (j:=17587) (d:=573) p4949684741 p4949685887 (by decide +kernel))
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p746869 : Nat.Prime 746869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (109, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p571 .nil)))) (by decide +kernel)
private theorem p4950247733 : Nat.Prime 4950247733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1657, 1), (746869, 1)]) (.cons p2 (.cons p1657 (.cons p746869 .nil))) (by decide +kernel)
private theorem p6229 : Nat.Prime 6229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p11353 : Nat.Prime 11353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4950248591 : Nat.Prime 4950248591 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (6229, 1), (11353, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6229 (.cons p11353 .nil))))) (by decide +kernel)
private theorem row17588 : Covered 17588 17589 :=
  one (certified_pair (j:=17588) (d:=429) p4950247733 p4950248591 (by decide +kernel))
private theorem p197779 : Nat.Prime 197779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p277 .nil))))) (by decide +kernel)
private theorem p791117 : Nat.Prime 791117 :=
  certified_prime (a:=2) (f:=[(2, 2), (197779, 1)]) (.cons p2 (.cons p197779 .nil)) (by decide +kernel)
private theorem p4950810187 : Nat.Prime 4950810187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (149, 1), (791117, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p791117 .nil))))) (by decide +kernel)
private theorem p16561 : Nat.Prime 16561 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p17190319 : Nat.Prime 17190319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (173, 1), (16561, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p16561 .nil)))) (by decide +kernel)
private theorem p206283829 : Nat.Prime 206283829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17190319, 1)]) (.cons p2 (.cons p3 (.cons p17190319 .nil))) (by decide +kernel)
private theorem p4950811897 : Nat.Prime 4950811897 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (206283829, 1)]) (.cons p2 (.cons p3 (.cons p206283829 .nil))) (by decide +kernel)
private theorem row17589 : Covered 17589 17590 :=
  one (certified_pair (j:=17589) (d:=855) p4950810187 p4950811897 (by decide +kernel))
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p4951373939 : Nat.Prime 4951373939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (1487, 1), (5801, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p1487 (.cons p5801 .nil))))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8089 : Nat.Prime 8089 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p4951373969 : Nat.Prime 4951373969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (67, 1), (571, 1), (8089, 1)]) (.cons p2 (.cons p67 (.cons p571 (.cons p8089 .nil)))) (by decide +kernel)
private theorem row17590 : Covered 17590 17591 :=
  one (certified_pair (j:=17590) (d:=15) p4951373939 p4951373969 (by decide +kernel))
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p13799 : Nat.Prime 13799 :=
  certified_prime (a:=7) (f:=[(2, 1), (6899, 1)]) (.cons p2 (.cons p6899 .nil)) (by decide +kernel)
private theorem p25633 : Nat.Prime 25633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p4951936739 : Nat.Prime 4951936739 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (13799, 1), (25633, 1)]) (.cons p2 (.cons p7 (.cons p13799 (.cons p25633 .nil)))) (by decide +kernel)
private theorem p4951937057 : Nat.Prime 4951937057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 1), (61, 1), (211, 1), (1093, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p211 (.cons p1093 .nil))))) (by decide +kernel)
private theorem row17591 : Covered 17591 17592 :=
  one (certified_pair (j:=17591) (d:=159) p4951936739 p4951937057 (by decide +kernel))
private theorem p4952499709 : Nat.Prime 4952499709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (29, 1), (107, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p107 (.cons p787 .nil)))))) (by decide +kernel)
private theorem p19417 : Nat.Prime 19417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p275138891 : Nat.Prime 275138891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (109, 1), (19417, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p109 (.cons p19417 .nil))))) (by decide +kernel)
private theorem p4952500039 : Nat.Prime 4952500039 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (275138891, 1)]) (.cons p2 (.cons p3 (.cons p275138891 .nil))) (by decide +kernel)
private theorem row17592 : Covered 17592 17593 :=
  one (certified_pair (j:=17592) (d:=165) p4952499709 p4952500039 (by decide +kernel))
private theorem p40829 : Nat.Prime 40829 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (173, 1)]) (.cons p2 (.cons p59 (.cons p173 .nil))) (by decide +kernel)
private theorem p326633 : Nat.Prime 326633 :=
  certified_prime (a:=3) (f:=[(2, 3), (40829, 1)]) (.cons p2 (.cons p40829 .nil)) (by decide +kernel)
private theorem p4953062813 : Nat.Prime 4953062813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (223, 1), (326633, 1)]) (.cons p2 (.cons p17 (.cons p223 (.cons p326633 .nil)))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p63419 : Nat.Prime 63419 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (857, 1)]) (.cons p2 (.cons p37 (.cons p857 .nil))) (by decide +kernel)
private theorem p126839 : Nat.Prime 126839 :=
  certified_prime (a:=11) (f:=[(2, 1), (63419, 1)]) (.cons p2 (.cons p63419 .nil)) (by decide +kernel)
private theorem p4953062951 : Nat.Prime 4953062951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (71, 1), (126839, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p71 (.cons p126839 .nil))))) (by decide +kernel)
private theorem row17593 : Covered 17593 17594 :=
  one (certified_pair (j:=17593) (d:=69) p4953062813 p4953062951 (by decide +kernel))
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p7727 : Nat.Prime 7727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3863, 1)]) (.cons p2 (.cons p3863 .nil)) (by decide +kernel)
private theorem p2476812581 : Nat.Prime 2476812581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (31, 1), (47, 1), (7727, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p47 (.cons p7727 .nil)))))) (by decide +kernel)
private theorem p4953625163 : Nat.Prime 4953625163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2476812581, 1)]) (.cons p2 (.cons p2476812581 .nil)) (by decide +kernel)
private theorem p39769 : Nat.Prime 39769 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p1657 .nil))) (by decide +kernel)
private theorem p123840667 : Nat.Prime 123840667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (173, 1), (39769, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p39769 .nil)))) (by decide +kernel)
private theorem p4953626681 : Nat.Prime 4953626681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (123840667, 1)]) (.cons p2 (.cons p5 (.cons p123840667 .nil))) (by decide +kernel)
private theorem row17594 : Covered 17594 17595 :=
  one (certified_pair (j:=17594) (d:=759) p4953625163 p4953626681 (by decide +kernel))
private theorem p62213 : Nat.Prime 62213 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (151, 1)]) (.cons p2 (.cons p103 (.cons p151 .nil))) (by decide +kernel)
private theorem p124427 : Nat.Prime 124427 :=
  certified_prime (a:=2) (f:=[(2, 1), (62213, 1)]) (.cons p2 (.cons p62213 .nil)) (by decide +kernel)
private theorem p1741979 : Nat.Prime 1741979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (124427, 1)]) (.cons p2 (.cons p7 (.cons p124427 .nil))) (by decide +kernel)
private theorem p4954188277 : Nat.Prime 4954188277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (79, 1), (1741979, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1741979 .nil)))) (by decide +kernel)
private theorem p4954189711 : Nat.Prime 4954189711 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1), (1361, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p1361 (.cons p1811 .nil)))))) (by decide +kernel)
private theorem row17595 : Covered 17595 17596 :=
  one (certified_pair (j:=17595) (d:=717) p4954188277 p4954189711 (by decide +kernel))
private theorem p195809 : Nat.Prime 195809 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (211, 1)]) (.cons p2 (.cons p29 (.cons p211 .nil))) (by decide +kernel)
private theorem p4954750937 : Nat.Prime 4954750937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (3163, 1), (195809, 1)]) (.cons p2 (.cons p3163 (.cons p195809 .nil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p6089 : Nat.Prime 6089 :=
  certified_prime (a:=3) (f:=[(2, 3), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p4954753259 : Nat.Prime 4954753259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (17, 1), (263, 1), (6089, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p263 (.cons p6089 .nil)))))) (by decide +kernel)
private theorem row17596 : Covered 17596 17597 :=
  one (certified_pair (j:=17596) (d:=1161) p4954750937 p4954753259 (by decide +kernel))
private theorem p58217 : Nat.Prime 58217 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (383, 1)]) (.cons p2 (.cons p19 (.cons p383 .nil))) (by decide +kernel)
private theorem p4955314607 : Nat.Prime 4955314607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (53, 1), (73, 1), (58217, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p73 (.cons p58217 .nil))))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p5639 : Nat.Prime 5639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2819, 1)]) (.cons p2 (.cons p2819 .nil)) (by decide +kernel)
private theorem p11279 : Nat.Prime 11279 :=
  certified_prime (a:=7) (f:=[(2, 1), (5639, 1)]) (.cons p2 (.cons p5639 .nil)) (by decide +kernel)
private theorem p4955315861 : Nat.Prime 4955315861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (1997, 1), (11279, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1997 (.cons p11279 .nil))))) (by decide +kernel)
private theorem row17597 : Covered 17597 17598 :=
  one (certified_pair (j:=17597) (d:=627) p4955314607 p4955315861 (by decide +kernel))
private theorem p6271 : Nat.Prime 6271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p75253 : Nat.Prime 75253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6271, 1)]) (.cons p2 (.cons p3 (.cons p6271 .nil))) (by decide +kernel)
private theorem p301013 : Nat.Prime 301013 :=
  certified_prime (a:=2) (f:=[(2, 2), (75253, 1)]) (.cons p2 (.cons p75253 .nil)) (by decide +kernel)
private theorem p4955878033 : Nat.Prime 4955878033 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (7, 3), (301013, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p301013 .nil)))) (by decide +kernel)
private theorem p7182433 : Nat.Prime 7182433 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (17, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p163 .nil)))) (by decide +kernel)
private theorem p4955878771 : Nat.Prime 4955878771 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (7182433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p7182433 .nil))))) (by decide +kernel)
private theorem row17598 : Covered 17598 17599 :=
  one (certified_pair (j:=17598) (d:=369) p4955878033 p4955878771 (by decide +kernel))
private theorem p635441 : Nat.Prime 635441 :=
  certified_prime (a:=12) (f:=[(2, 4), (5, 1), (13, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3812647 : Nat.Prime 3812647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (635441, 1)]) (.cons p2 (.cons p3 (.cons p635441 .nil))) (by decide +kernel)
private theorem p4956441101 : Nat.Prime 4956441101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (3812647, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3812647 .nil)))) (by decide +kernel)
private theorem p12391 : Nat.Prime 12391 :=
  certified_prime (a:=26) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p123911 : Nat.Prime 123911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (12391, 1)]) (.cons p2 (.cons p5 (.cons p12391 .nil))) (by decide +kernel)
private theorem p2478221 : Nat.Prime 2478221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (123911, 1)]) (.cons p2 (.cons p5 (.cons p123911 .nil))) (by decide +kernel)
private theorem p49564421 : Nat.Prime 49564421 :=
  certified_prime (a:=17) (f:=[(2, 2), (5, 1), (2478221, 1)]) (.cons p2 (.cons p5 (.cons p2478221 .nil))) (by decide +kernel)
private theorem p2478221051 : Nat.Prime 2478221051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (49564421, 1)]) (.cons p2 (.cons p5 (.cons p49564421 .nil))) (by decide +kernel)
private theorem p4956442103 : Nat.Prime 4956442103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2478221051, 1)]) (.cons p2 (.cons p2478221051 .nil)) (by decide +kernel)
private theorem row17599 : Covered 17599 17600 :=
  one (certified_pair (j:=17599) (d:=501) p4956441101 p4956442103 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p298399 : Nat.Prime 298399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1213 .nil)))) (by decide +kernel)
private theorem p4957004189 : Nat.Prime 4957004189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (4153, 1), (298399, 1)]) (.cons p2 (.cons p4153 (.cons p298399 .nil))) (by decide +kernel)
private theorem p4957005479 : Nat.Prime 4957005479 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (59, 1), (107, 1), (419, 1), (937, 1)]) (.cons p2 (.cons p59 (.cons p107 (.cons p419 (.cons p937 .nil))))) (by decide +kernel)
private theorem row17600 : Covered 17600 17601 :=
  one (certified_pair (j:=17600) (d:=645) p4957004189 p4957005479 (by decide +kernel))
private theorem p16631 : Nat.Prime 16631 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p1663 .nil))) (by decide +kernel)
private theorem p24841 : Nat.Prime 24841 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p826261343 : Nat.Prime 826261343 :=
  certified_prime (a:=5) (f:=[(2, 1), (16631, 1), (24841, 1)]) (.cons p2 (.cons p16631 (.cons p24841 .nil))) (by decide +kernel)
private theorem p4957568059 : Nat.Prime 4957568059 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (826261343, 1)]) (.cons p2 (.cons p3 (.cons p826261343 .nil))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p45389 : Nat.Prime 45389 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1621, 1)]) (.cons p2 (.cons p7 (.cons p1621 .nil))) (by decide +kernel)
private theorem p4957568137 : Nat.Prime 4957568137 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 2), (37, 1), (41, 1), (45389, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 (.cons p45389 .nil))))) (by decide +kernel)
private theorem row17601 : Covered 17601 17602 :=
  one (certified_pair (j:=17601) (d:=39) p4957568059 p4957568137 (by decide +kernel))
private theorem p4958131067 : Nat.Prime 4958131067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (163, 1), (197, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p163 (.cons p197 (.cons p269 .nil)))))) (by decide +kernel)
private theorem p34537 : Nat.Prime 34537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1439, 1)]) (.cons p2 (.cons p3 (.cons p1439 .nil))) (by decide +kernel)
private theorem p4958131721 : Nat.Prime 4958131721 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (37, 1), (97, 1), (34537, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p97 (.cons p34537 .nil))))) (by decide +kernel)
private theorem row17602 : Covered 17602 17603 :=
  one (certified_pair (j:=17602) (d:=327) p4958131067 p4958131721 (by decide +kernel))
private theorem p4958694581 : Nat.Prime 4958694581 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (47, 1), (107, 1), (7043, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p107 (.cons p7043 .nil)))))) (by decide +kernel)
private theorem p9187 : Nat.Prime 9187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p1531 .nil))) (by decide +kernel)
private theorem p165367 : Nat.Prime 165367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (9187, 1)]) (.cons p2 (.cons p3 (.cons p9187 .nil))) (by decide +kernel)
private theorem p4958694863 : Nat.Prime 4958694863 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (11, 1), (29, 1), (47, 1), (165367, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p47 (.cons p165367 .nil))))) (by decide +kernel)
private theorem row17603 : Covered 17603 17604 :=
  one (certified_pair (j:=17603) (d:=141) p4958694581 p4958694863 (by decide +kernel))
private theorem p18397 : Nat.Prime 18397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p331147 : Nat.Prime 331147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (18397, 1)]) (.cons p2 (.cons p3 (.cons p18397 .nil))) (by decide +kernel)
private theorem p4959257473 : Nat.Prime 4959257473 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 7), (3, 2), (13, 1), (331147, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p331147 .nil)))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p293621 : Nat.Prime 293621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p277 .nil)))) (by decide +kernel)
private theorem p4959258691 : Nat.Prime 4959258691 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (563, 1), (293621, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p563 (.cons p293621 .nil))))) (by decide +kernel)
private theorem row17604 : Covered 17604 17605 :=
  one (certified_pair (j:=17604) (d:=609) p4959257473 p4959258691 (by decide +kernel))
private theorem p3195761 : Nat.Prime 3195761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (43, 1), (929, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p929 .nil)))) (by decide +kernel)
private theorem p25566089 : Nat.Prime 25566089 :=
  certified_prime (a:=3) (f:=[(2, 3), (3195761, 1)]) (.cons p2 (.cons p3195761 .nil)) (by decide +kernel)
private theorem p4959821267 : Nat.Prime 4959821267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (97, 1), (25566089, 1)]) (.cons p2 (.cons p97 (.cons p25566089 .nil))) (by decide +kernel)
private theorem p5636161 : Nat.Prime 5636161 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 2), (5, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p103 .nil))))) (by decide +kernel)
private theorem p4959821681 : Nat.Prime 4959821681 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (5636161, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5636161 .nil)))) (by decide +kernel)
private theorem row17605 : Covered 17605 17606 :=
  one (certified_pair (j:=17605) (d:=207) p4959821267 p4959821681 (by decide +kernel))
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p486503 : Nat.Prime 486503 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (5657, 1)]) (.cons p2 (.cons p43 (.cons p5657 .nil))) (by decide +kernel)
private theorem p4960384589 : Nat.Prime 4960384589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2549, 1), (486503, 1)]) (.cons p2 (.cons p2549 (.cons p486503 .nil))) (by decide +kernel)
private theorem p4960385207 : Nat.Prime 4960385207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (31, 1), (653, 1), (761, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p31 (.cons p653 (.cons p761 .nil)))))) (by decide +kernel)
private theorem row17606 : Covered 17606 17607 :=
  one (certified_pair (j:=17606) (d:=309) p4960384589 p4960385207 (by decide +kernel))
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p81101 : Nat.Prime 81101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p4960948171 : Nat.Prime 4960948171 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2039, 1), (81101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2039 (.cons p81101 .nil))))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1028389 : Nat.Prime 1028389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1993 .nil)))) (by decide +kernel)
private theorem p4960948537 : Nat.Prime 4960948537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (67, 1), (1028389, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p1028389 .nil)))) (by decide +kernel)
private theorem row17607 : Covered 17607 17608 :=
  one (certified_pair (j:=17607) (d:=183) p4960948171 p4960948537 (by decide +kernel))
private theorem p5869 : Nat.Prime 5869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p177196849 : Nat.Prime 177196849 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (17, 1), (37, 1), (5869, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p5869 .nil))))) (by decide +kernel)
private theorem p4961511773 : Nat.Prime 4961511773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (177196849, 1)]) (.cons p2 (.cons p7 (.cons p177196849 .nil))) (by decide +kernel)
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p496151191 : Nat.Prime 496151191 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (457, 1), (4021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 (.cons p4021 .nil))))) (by decide +kernel)
private theorem p4961511911 : Nat.Prime 4961511911 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (496151191, 1)]) (.cons p2 (.cons p5 (.cons p496151191 .nil))) (by decide +kernel)
private theorem row17608 : Covered 17608 17609 :=
  one (certified_pair (j:=17608) (d:=69) p4961511773 p4961511911 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p5477 : Nat.Prime 5477 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p310129649 : Nat.Prime 310129649 :=
  certified_prime (a:=3) (f:=[(2, 4), (3539, 1), (5477, 1)]) (.cons p2 (.cons p3539 (.cons p5477 .nil))) (by decide +kernel)
private theorem p2481037193 : Nat.Prime 2481037193 :=
  certified_prime (a:=3) (f:=[(2, 3), (310129649, 1)]) (.cons p2 (.cons p310129649 .nil)) (by decide +kernel)
private theorem p4962074387 : Nat.Prime 4962074387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2481037193, 1)]) (.cons p2 (.cons p2481037193 .nil)) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6199 : Nat.Prime 6199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p4962076337 : Nat.Prime 4962076337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 2), (1021, 1), (6199, 1)]) (.cons p2 (.cons p7 (.cons p1021 (.cons p6199 .nil)))) (by decide +kernel)
private theorem row17609 : Covered 17609 17610 :=
  one (certified_pair (j:=17609) (d:=975) p4962074387 p4962076337 (by decide +kernel))
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p50993 : Nat.Prime 50993 :=
  certified_prime (a:=3) (f:=[(2, 4), (3187, 1)]) (.cons p2 (.cons p3187 .nil)) (by decide +kernel)
private theorem p4962638761 : Nat.Prime 4962638761 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (811, 1), (50993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p811 (.cons p50993 .nil))))) (by decide +kernel)
private theorem p976513 : Nat.Prime 976513 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p2543 .nil))) (by decide +kernel)
private theorem p4962639067 : Nat.Prime 4962639067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (976513, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p976513 .nil))))) (by decide +kernel)
private theorem row17610 : Covered 17610 17611 :=
  one (certified_pair (j:=17610) (d:=153) p4962638761 p4962639067 (by decide +kernel))
private theorem p95911 : Nat.Prime 95911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p139 .nil))))) (by decide +kernel)
private theorem p4963202429 : Nat.Prime 4963202429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (761, 1), (95911, 1)]) (.cons p2 (.cons p17 (.cons p761 (.cons p95911 .nil)))) (by decide +kernel)
private theorem p1151021 : Nat.Prime 1151021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (19, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p233 .nil))))) (by decide +kernel)
private theorem p354514469 : Nat.Prime 354514469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (1151021, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1151021 .nil)))) (by decide +kernel)
private theorem p4963202567 : Nat.Prime 4963202567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (354514469, 1)]) (.cons p2 (.cons p7 (.cons p354514469 .nil))) (by decide +kernel)
private theorem row17611 : Covered 17611 17612 :=
  one (certified_pair (j:=17611) (d:=69) p4963202429 p4963202567 (by decide +kernel))
private theorem p4934161 : Nat.Prime 4934161 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p4963765967 : Nat.Prime 4963765967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (503, 1), (4934161, 1)]) (.cons p2 (.cons p503 (.cons p4934161 .nil))) (by decide +kernel)
private theorem p51749 : Nat.Prime 51749 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (761, 1)]) (.cons p2 (.cons p17 (.cons p761 .nil))) (by decide +kernel)
private theorem p2276957 : Nat.Prime 2276957 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (51749, 1)]) (.cons p2 (.cons p11 (.cons p51749 .nil))) (by decide +kernel)
private theorem p4963766261 : Nat.Prime 4963766261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (109, 1), (2276957, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p2276957 .nil)))) (by decide +kernel)
private theorem row17612 : Covered 17612 17613 :=
  one (certified_pair (j:=17612) (d:=147) p4963765967 p4963766261 (by decide +kernel))
private theorem p8993351 : Nat.Prime 8993351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (41, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p107 .nil)))) (by decide +kernel)
private theorem p4964329753 : Nat.Prime 4964329753 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (8993351, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p8993351 .nil)))) (by decide +kernel)
private theorem p5337989 : Nat.Prime 5337989 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (131, 1), (167, 1)]) (.cons p2 (.cons p61 (.cons p131 (.cons p167 .nil)))) (by decide +kernel)
private theorem p4964329771 : Nat.Prime 4964329771 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (5337989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p5337989 .nil))))) (by decide +kernel)
private theorem row17613 : Covered 17613 17614 :=
  one (certified_pair (j:=17613) (d:=9) p4964329753 p4964329771 (by decide +kernel))
private theorem p6691231 : Nat.Prime 6691231 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p19 (.cons p43 .nil))))))) (by decide +kernel)
private theorem p4964893403 : Nat.Prime 4964893403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (6691231, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p6691231 .nil)))) (by decide +kernel)
private theorem p174329 : Nat.Prime 174329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1394633 : Nat.Prime 1394633 :=
  certified_prime (a:=3) (f:=[(2, 3), (174329, 1)]) (.cons p2 (.cons p174329 .nil)) (by decide +kernel)
private theorem p4964893481 : Nat.Prime 4964893481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (89, 1), (1394633, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p1394633 .nil)))) (by decide +kernel)
private theorem row17614 : Covered 17614 17615 :=
  one (certified_pair (j:=17614) (d:=39) p4964893403 p4964893481 (by decide +kernel))
private theorem p36833 : Nat.Prime 36833 :=
  certified_prime (a:=3) (f:=[(2, 5), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p4965456731 : Nat.Prime 4965456731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (17, 1), (61, 1), (36833, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p61 (.cons p36833 .nil)))))) (by decide +kernel)
private theorem p25763 : Nat.Prime 25763 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1171, 1)]) (.cons p2 (.cons p11 (.cons p1171 .nil))) (by decide +kernel)
private theorem p620682197 : Nat.Prime 620682197 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (317, 1), (25763, 1)]) (.cons p2 (.cons p19 (.cons p317 (.cons p25763 .nil)))) (by decide +kernel)
private theorem p4965457577 : Nat.Prime 4965457577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (620682197, 1)]) (.cons p2 (.cons p620682197 .nil)) (by decide +kernel)
private theorem row17615 : Covered 17615 17616 :=
  one (certified_pair (j:=17615) (d:=423) p4965456731 p4965457577 (by decide +kernel))
private theorem p30119 : Nat.Prime 30119 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (37, 2)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p413835061 : Nat.Prime 413835061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (229, 1), (30119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 (.cons p30119 .nil))))) (by decide +kernel)
private theorem p4966020733 : Nat.Prime 4966020733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (413835061, 1)]) (.cons p2 (.cons p3 (.cons p413835061 .nil))) (by decide +kernel)
private theorem p19183 : Nat.Prime 19183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p139 .nil)))) (by decide +kernel)
private theorem p1803203 : Nat.Prime 1803203 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (19183, 1)]) (.cons p2 (.cons p47 (.cons p19183 .nil))) (by decide +kernel)
private theorem p4966021063 : Nat.Prime 4966021063 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (17, 1), (1803203, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1803203 .nil)))) (by decide +kernel)
private theorem row17616 : Covered 17616 17617 :=
  one (certified_pair (j:=17616) (d:=165) p4966020733 p4966021063 (by decide +kernel))
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p949997 : Nat.Prime 949997 :=
  certified_prime (a:=2) (f:=[(2, 2), (439, 1), (541, 1)]) (.cons p2 (.cons p439 (.cons p541 .nil))) (by decide +kernel)
private theorem p4966584317 : Nat.Prime 4966584317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1307, 1), (949997, 1)]) (.cons p2 (.cons p1307 (.cons p949997 .nil))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11287693 : Nat.Prime 11287693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (89, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p89 (.cons p271 .nil))))) (by decide +kernel)
private theorem p45150773 : Nat.Prime 45150773 :=
  certified_prime (a:=2) (f:=[(2, 2), (11287693, 1)]) (.cons p2 (.cons p11287693 .nil)) (by decide +kernel)
private theorem p4966585031 : Nat.Prime 4966585031 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (45150773, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p45150773 .nil)))) (by decide +kernel)
private theorem row17617 : Covered 17617 17618 :=
  one (certified_pair (j:=17617) (d:=357) p4966584317 p4966585031 (by decide +kernel))
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p3459017 : Nat.Prime 3459017 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (1709, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p1709 .nil)))) (by decide +kernel)
private theorem p4967148413 : Nat.Prime 4967148413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (359, 1), (3459017, 1)]) (.cons p2 (.cons p359 (.cons p3459017 .nil))) (by decide +kernel)
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p1091681 : Nat.Prime 1091681 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (6823, 1)]) (.cons p2 (.cons p5 (.cons p6823 .nil))) (by decide +kernel)
private theorem p4967148551 : Nat.Prime 4967148551 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (13, 1), (1091681, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p1091681 .nil))))) (by decide +kernel)
private theorem row17618 : Covered 17618 17619 :=
  one (certified_pair (j:=17618) (d:=69) p4967148413 p4967148551 (by decide +kernel))
private theorem p4967712283 : Nat.Prime 4967712283 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (47, 1), (337, 1), (4021, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p337 (.cons p4021 .nil)))))) (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p4967712361 : Nat.Prime 4967712361 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (157, 1), (6761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p157 (.cons p6761 .nil)))))) (by decide +kernel)
private theorem row17619 : Covered 17619 17620 :=
  one (certified_pair (j:=17619) (d:=39) p4967712283 p4967712361 (by decide +kernel))
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p112915367 : Nat.Prime 112915367 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (809, 1), (3673, 1)]) (.cons p2 (.cons p19 (.cons p809 (.cons p3673 .nil)))) (by decide +kernel)
private theorem p4968276149 : Nat.Prime 4968276149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (112915367, 1)]) (.cons p2 (.cons p11 (.cons p112915367 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p4968276239 : Nat.Prime 4968276239 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (331, 1), (2447, 1), (3067, 1)]) (.cons p2 (.cons p331 (.cons p2447 (.cons p3067 .nil)))) (by decide +kernel)
private theorem row17620 : Covered 17620 17621 :=
  one (certified_pair (j:=17620) (d:=45) p4968276149 p4968276239 (by decide +kernel))
private theorem p50593 : Nat.Prime 50593 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4968839717 : Nat.Prime 4968839717 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (43, 1), (571, 1), (50593, 1)]) (.cons p2 (.cons p43 (.cons p571 (.cons p50593 .nil)))) (by decide +kernel)
private theorem p20877481 : Nat.Prime 20877481 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 3), (5, 1), (13, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1487 .nil))))) (by decide +kernel)
private theorem p4968840479 : Nat.Prime 4968840479 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (20877481, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p20877481 .nil)))) (by decide +kernel)
private theorem row17621 : Covered 17621 17622 :=
  one (certified_pair (j:=17621) (d:=381) p4968839717 p4968840479 (by decide +kernel))
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p4336303 : Nat.Prime 4336303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (313, 1), (2309, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p2309 .nil)))) (by decide +kernel)
private theorem p4969403239 : Nat.Prime 4969403239 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (191, 1), (4336303, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p4336303 .nil)))) (by decide +kernel)
private theorem p10433 : Nat.Prime 10433 :=
  certified_prime (a:=3) (f:=[(2, 6), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p4969404829 : Nat.Prime 4969404829 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (101, 1), (131, 1), (10433, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p131 (.cons p10433 .nil))))) (by decide +kernel)
private theorem row17622 : Covered 17622 17623 :=
  one (certified_pair (j:=17622) (d:=795) p4969403239 p4969404829 (by decide +kernel))
private theorem p4969967801 : Nat.Prime 4969967801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (29, 1), (163, 1), (751, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p163 (.cons p751 .nil)))))) (by decide +kernel)
private theorem p353081 : Nat.Prime 353081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p97 .nil))))) (by decide +kernel)
private theorem p108042787 : Nat.Prime 108042787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (353081, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p353081 .nil)))) (by decide +kernel)
private theorem p4969968203 : Nat.Prime 4969968203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (108042787, 1)]) (.cons p2 (.cons p23 (.cons p108042787 .nil))) (by decide +kernel)
private theorem row17623 : Covered 17623 17624 :=
  one (certified_pair (j:=17623) (d:=201) p4969967801 p4969968203 (by decide +kernel))
private theorem p21943 : Nat.Prime 21943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1536011 : Nat.Prime 1536011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (21943, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p21943 .nil)))) (by decide +kernel)
private theorem p4970531597 : Nat.Prime 4970531597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (809, 1), (1536011, 1)]) (.cons p2 (.cons p809 (.cons p1536011 .nil))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p355038029 : Nat.Prime 355038029 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (101, 1), (2011, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p101 (.cons p2011 .nil))))) (by decide +kernel)
private theorem p4970532407 : Nat.Prime 4970532407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (355038029, 1)]) (.cons p2 (.cons p7 (.cons p355038029 .nil))) (by decide +kernel)
private theorem row17624 : Covered 17624 17625 :=
  one (certified_pair (j:=17624) (d:=405) p4970531597 p4970532407 (by decide +kernel))
private theorem p622009 : Nat.Prime 622009 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (53, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p163 .nil)))) (by decide +kernel)
private theorem p276171997 : Nat.Prime 276171997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (622009, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p622009 .nil)))) (by decide +kernel)
private theorem p4971095947 : Nat.Prime 4971095947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (276171997, 1)]) (.cons p2 (.cons p3 (.cons p276171997 .nil))) (by decide +kernel)
private theorem p41425801 : Nat.Prime 41425801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (13, 1), (47, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p4971096121 : Nat.Prime 4971096121 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (41425801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41425801 .nil)))) (by decide +kernel)
private theorem row17625 : Covered 17625 17626 :=
  one (certified_pair (j:=17625) (d:=87) p4971095947 p4971096121 (by decide +kernel))
private theorem p18013 : Nat.Prime 18013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p69001 : Nat.Prime 69001 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4971660053 : Nat.Prime 4971660053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (18013, 1), (69001, 1)]) (.cons p2 (.cons p18013 (.cons p69001 .nil))) (by decide +kernel)
private theorem p15973 : Nat.Prime 15973 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 3)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p77813 : Nat.Prime 77813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (397, 1)]) (.cons p2 (.cons p7 (.cons p397 .nil))) (by decide +kernel)
private theorem p155627 : Nat.Prime 155627 :=
  certified_prime (a:=2) (f:=[(2, 1), (77813, 1)]) (.cons p2 (.cons p77813 .nil)) (by decide +kernel)
private theorem p4971660143 : Nat.Prime 4971660143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (15973, 1), (155627, 1)]) (.cons p2 (.cons p15973 (.cons p155627 .nil))) (by decide +kernel)
private theorem row17626 : Covered 17626 17627 :=
  one (certified_pair (j:=17626) (d:=45) p4971660053 p4971660143 (by decide +kernel))
private theorem p92297 : Nat.Prime 92297 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (139, 1)]) (.cons p2 (.cons p83 (.cons p139 .nil))) (by decide +kernel)
private theorem p2486111993 : Nat.Prime 2486111993 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (37, 1), (92297, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p92297 .nil))))) (by decide +kernel)
private theorem p4972223987 : Nat.Prime 4972223987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2486111993, 1)]) (.cons p2 (.cons p2486111993 .nil)) (by decide +kernel)
private theorem p86927 : Nat.Prime 86927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (887, 1)]) (.cons p2 (.cons p7 (.cons p887 .nil))) (by decide +kernel)
private theorem p4972224401 : Nat.Prime 4972224401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (11, 1), (13, 1), (86927, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p86927 .nil))))) (by decide +kernel)
private theorem row17627 : Covered 17627 17628 :=
  one (certified_pair (j:=17627) (d:=207) p4972223987 p4972224401 (by decide +kernel))
private theorem p8713 : Nat.Prime 8713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p828797987 : Nat.Prime 828797987 :=
  certified_prime (a:=2) (f:=[(2, 1), (199, 1), (239, 1), (8713, 1)]) (.cons p2 (.cons p199 (.cons p239 (.cons p8713 .nil)))) (by decide +kernel)
private theorem p4972787923 : Nat.Prime 4972787923 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (828797987, 1)]) (.cons p2 (.cons p3 (.cons p828797987 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p2302217 : Nat.Prime 2302217 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 3), (839, 1)]) (.cons p2 (.cons p7 (.cons p839 .nil))) (by decide +kernel)
private theorem p4972788721 : Nat.Prime 4972788721 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (2302217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2302217 .nil)))) (by decide +kernel)
private theorem row17628 : Covered 17628 17629 :=
  one (certified_pair (j:=17628) (d:=399) p4972787923 p4972788721 (by decide +kernel))
private theorem p35267 : Nat.Prime 35267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p229 .nil)))) (by decide +kernel)
private theorem p4973352341 : Nat.Prime 4973352341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (641, 1), (35267, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p641 (.cons p35267 .nil))))) (by decide +kernel)
private theorem p36457 : Nat.Prime 36457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p145829 : Nat.Prime 145829 :=
  certified_prime (a:=2) (f:=[(2, 2), (36457, 1)]) (.cons p2 (.cons p36457 .nil)) (by decide +kernel)
private theorem p12249637 : Nat.Prime 12249637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (145829, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p145829 .nil)))) (by decide +kernel)
private theorem p4973352623 : Nat.Prime 4973352623 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (12249637, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p12249637 .nil)))) (by decide +kernel)
private theorem row17629 : Covered 17629 17630 :=
  one (certified_pair (j:=17629) (d:=141) p4973352341 p4973352623 (by decide +kernel))
private theorem p59471 : Nat.Prime 59471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p313 .nil)))) (by decide +kernel)
private theorem p4973916557 : Nat.Prime 4973916557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (103, 1), (59471, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p103 (.cons p59471 .nil))))) (by decide +kernel)
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p191969 : Nat.Prime 191969 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (857, 1)]) (.cons p2 (.cons p7 (.cons p857 .nil))) (by decide +kernel)
private theorem p4973916791 : Nat.Prime 4973916791 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (2591, 1), (191969, 1)]) (.cons p2 (.cons p5 (.cons p2591 (.cons p191969 .nil)))) (by decide +kernel)
private theorem row17630 : Covered 17630 17631 :=
  one (certified_pair (j:=17630) (d:=117) p4973916557 p4973916791 (by decide +kernel))
private theorem p22133 : Nat.Prime 22133 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (503, 1)]) (.cons p2 (.cons p11 (.cons p503 .nil))) (by decide +kernel)
private theorem p4974480283 : Nat.Prime 4974480283 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (47, 1), (797, 1), (22133, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p797 (.cons p22133 .nil))))) (by decide +kernel)
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p4974481513 : Nat.Prime 4974481513 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 4), (7, 1), (11, 1), (13, 1), (7669, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p7669 .nil)))))) (by decide +kernel)
private theorem row17631 : Covered 17631 17632 :=
  one (certified_pair (j:=17631) (d:=615) p4974480283 p4974481513 (by decide +kernel))
private theorem p41221 : Nat.Prime 41221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p191347883 : Nat.Prime 191347883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (211, 1), (41221, 1)]) (.cons p2 (.cons p11 (.cons p211 (.cons p41221 .nil)))) (by decide +kernel)
private theorem p4975044959 : Nat.Prime 4975044959 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (13, 1), (191347883, 1)]) (.cons p2 (.cons p13 (.cons p191347883 .nil))) (by decide +kernel)
private theorem p719353 : Nat.Prime 719353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (97, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4975045349 : Nat.Prime 4975045349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1), (719353, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p719353 .nil))))) (by decide +kernel)
private theorem row17632 : Covered 17632 17633 :=
  one (certified_pair (j:=17632) (d:=195) p4975044959 p4975045349 (by decide +kernel))
private theorem p35597 : Nat.Prime 35597 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (809, 1)]) (.cons p2 (.cons p11 (.cons p809 .nil))) (by decide +kernel)
private theorem p1708657 : Nat.Prime 1708657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (35597, 1)]) (.cons p2 (.cons p3 (.cons p35597 .nil))) (by decide +kernel)
private theorem p2487804593 : Nat.Prime 2487804593 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (1708657, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1708657 .nil)))) (by decide +kernel)
private theorem p4975609187 : Nat.Prime 4975609187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2487804593, 1)]) (.cons p2 (.cons p2487804593 .nil)) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p173149 : Nat.Prime 173149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p307 .nil)))) (by decide +kernel)
private theorem p155487803 : Nat.Prime 155487803 :=
  certified_prime (a:=2) (f:=[(2, 1), (449, 1), (173149, 1)]) (.cons p2 (.cons p449 (.cons p173149 .nil))) (by decide +kernel)
private theorem p4975609697 : Nat.Prime 4975609697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (155487803, 1)]) (.cons p2 (.cons p155487803 .nil)) (by decide +kernel)
private theorem row17633 : Covered 17633 17634 :=
  one (certified_pair (j:=17633) (d:=255) p4975609187 p4975609697 (by decide +kernel))
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4976173591 : Nat.Prime 4976173591 :=
  certified_prime_with_fuel (fuel:=33) (a:=43) (f:=[(2, 1), (3, 1), (5, 1), (139, 1), (239, 1), (4993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p239 (.cons p4993 .nil)))))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p16091 : Nat.Prime 16091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1609, 1)]) (.cons p2 (.cons p5 (.cons p1609 .nil))) (by decide +kernel)
private theorem p25771 : Nat.Prime 25771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p859 .nil)))) (by decide +kernel)
private theorem p4976173933 : Nat.Prime 4976173933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (16091, 1), (25771, 1)]) (.cons p2 (.cons p3 (.cons p16091 (.cons p25771 .nil)))) (by decide +kernel)
private theorem row17634 : Covered 17634 17635 :=
  one (certified_pair (j:=17634) (d:=171) p4976173591 p4976173933 (by decide +kernel))
private theorem p6836177 : Nat.Prime 6836177 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (41, 1), (613, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p613 .nil)))) (by decide +kernel)
private theorem p4976736857 : Nat.Prime 4976736857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (6836177, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p6836177 .nil)))) (by decide +kernel)
private theorem p14951 : Nat.Prime 14951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p33287 : Nat.Prime 33287 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p4976739371 : Nat.Prime 4976739371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (14951, 1), (33287, 1)]) (.cons p2 (.cons p5 (.cons p14951 (.cons p33287 .nil)))) (by decide +kernel)
private theorem row17635 : Covered 17635 17636 :=
  one (certified_pair (j:=17635) (d:=1257) p4976736857 p4976739371 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p35281 : Nat.Prime 35281 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4977302357 : Nat.Prime 4977302357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (2713, 1), (35281, 1)]) (.cons p2 (.cons p13 (.cons p2713 (.cons p35281 .nil)))) (by decide +kernel)
private theorem p286019 : Nat.Prime 286019 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (1723, 1)]) (.cons p2 (.cons p83 (.cons p1723 .nil))) (by decide +kernel)
private theorem p4977302639 : Nat.Prime 4977302639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (113, 1), (286019, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p113 (.cons p286019 .nil))))) (by decide +kernel)
private theorem row17636 : Covered 17636 17637 :=
  one (certified_pair (j:=17636) (d:=141) p4977302357 p4977302639 (by decide +kernel))
private theorem p68351 : Nat.Prime 68351 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (1367, 1)]) (.cons p2 (.cons p5 (.cons p1367 .nil))) (by decide +kernel)
private theorem p4977866629 : Nat.Prime 4977866629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (17, 2), (68351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p68351 .nil))))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p18143 : Nat.Prime 18143 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (193, 1)]) (.cons p2 (.cons p47 (.cons p193 .nil))) (by decide +kernel)
private theorem p580577 : Nat.Prime 580577 :=
  certified_prime (a:=3) (f:=[(2, 5), (18143, 1)]) (.cons p2 (.cons p18143 .nil)) (by decide +kernel)
private theorem p4977867199 : Nat.Prime 4977867199 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (1429, 1), (580577, 1)]) (.cons p2 (.cons p3 (.cons p1429 (.cons p580577 .nil)))) (by decide +kernel)
private theorem row17637 : Covered 17637 17638 :=
  one (certified_pair (j:=17637) (d:=285) p4977866629 p4977867199 (by decide +kernel))
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p177801119 : Nat.Prime 177801119 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (1637, 1), (4937, 1)]) (.cons p2 (.cons p11 (.cons p1637 (.cons p4937 .nil)))) (by decide +kernel)
private theorem p355602239 : Nat.Prime 355602239 :=
  certified_prime (a:=11) (f:=[(2, 1), (177801119, 1)]) (.cons p2 (.cons p177801119 .nil)) (by decide +kernel)
private theorem p4978431347 : Nat.Prime 4978431347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (355602239, 1)]) (.cons p2 (.cons p7 (.cons p355602239 .nil))) (by decide +kernel)
private theorem p14983 : Nat.Prime 14983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p227 .nil)))) (by decide +kernel)
private theorem p4978431377 : Nat.Prime 4978431377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (1093, 1), (14983, 1)]) (.cons p2 (.cons p19 (.cons p1093 (.cons p14983 .nil)))) (by decide +kernel)
private theorem row17638 : Covered 17638 17639 :=
  one (certified_pair (j:=17638) (d:=15) p4978431347 p4978431377 (by decide +kernel))
private theorem p10733 : Nat.Prime 10733 :=
  certified_prime (a:=2) (f:=[(2, 2), (2683, 1)]) (.cons p2 (.cons p2683 .nil)) (by decide +kernel)
private theorem p1244748943 : Nat.Prime 1244748943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (379, 1), (10733, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p379 (.cons p10733 .nil))))) (by decide +kernel)
private theorem p4978995773 : Nat.Prime 4978995773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1244748943, 1)]) (.cons p2 (.cons p1244748943 .nil)) (by decide +kernel)
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p49463 : Nat.Prime 49463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3533, 1)]) (.cons p2 (.cons p7 (.cons p3533 .nil))) (by decide +kernel)
private theorem p98927 : Nat.Prime 98927 :=
  certified_prime (a:=5) (f:=[(2, 1), (49463, 1)]) (.cons p2 (.cons p49463 .nil)) (by decide +kernel)
private theorem p4978995911 : Nat.Prime 4978995911 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (719, 1), (98927, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p719 (.cons p98927 .nil))))) (by decide +kernel)
private theorem row17639 : Covered 17639 17640 :=
  one (certified_pair (j:=17639) (d:=69) p4978995773 p4978995911 (by decide +kernel))
private theorem p426917 : Nat.Prime 426917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p193 .nil)))) (by decide +kernel)
private theorem p4979559889 : Nat.Prime 4979559889 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 4), (3, 6), (426917, 1)]) (.cons p2 (.cons p3 (.cons p426917 .nil))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p167729 : Nat.Prime 167729 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (953, 1)]) (.cons p2 (.cons p11 (.cons p953 .nil))) (by decide +kernel)
private theorem p335459 : Nat.Prime 335459 :=
  certified_prime (a:=2) (f:=[(2, 1), (167729, 1)]) (.cons p2 (.cons p167729 .nil)) (by decide +kernel)
private theorem p670919 : Nat.Prime 670919 :=
  certified_prime (a:=7) (f:=[(2, 1), (335459, 1)]) (.cons p2 (.cons p335459 .nil)) (by decide +kernel)
private theorem p4979560819 : Nat.Prime 4979560819 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (1237, 1), (670919, 1)]) (.cons p2 (.cons p3 (.cons p1237 (.cons p670919 .nil)))) (by decide +kernel)
private theorem row17640 : Covered 17640 17641 :=
  one (certified_pair (j:=17640) (d:=465) p4979559889 p4979560819 (by decide +kernel))
private theorem p11953 : Nat.Prime 11953 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p191249 : Nat.Prime 191249 :=
  certified_prime (a:=3) (f:=[(2, 4), (11953, 1)]) (.cons p2 (.cons p11953 .nil)) (by decide +kernel)
private theorem p5737471 : Nat.Prime 5737471 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (191249, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191249 .nil)))) (by decide +kernel)
private theorem p4980124829 : Nat.Prime 4980124829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (5737471, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p5737471 .nil)))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p38197 : Nat.Prime 38197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p46982311 : Nat.Prime 46982311 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (38197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p38197 .nil))))) (by decide +kernel)
private theorem p4980124967 : Nat.Prime 4980124967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (46982311, 1)]) (.cons p2 (.cons p53 (.cons p46982311 .nil))) (by decide +kernel)
private theorem row17641 : Covered 17641 17642 :=
  one (certified_pair (j:=17641) (d:=69) p4980124829 p4980124967 (by decide +kernel))
private theorem p29611 : Nat.Prime 29611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p19010263 : Nat.Prime 19010263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (107, 1), (29611, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p29611 .nil)))) (by decide +kernel)
private theorem p4980688907 : Nat.Prime 4980688907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (131, 1), (19010263, 1)]) (.cons p2 (.cons p131 (.cons p19010263 .nil))) (by decide +kernel)
private theorem p4651 : Nat.Prime 4651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p213947 : Nat.Prime 213947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (4651, 1)]) (.cons p2 (.cons p23 (.cons p4651 .nil))) (by decide +kernel)
private theorem p1283683 : Nat.Prime 1283683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (213947, 1)]) (.cons p2 (.cons p3 (.cons p213947 .nil))) (by decide +kernel)
private theorem p4980690041 : Nat.Prime 4980690041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (97, 1), (1283683, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p1283683 .nil)))) (by decide +kernel)
private theorem row17642 : Covered 17642 17643 :=
  one (certified_pair (j:=17642) (d:=567) p4980688907 p4980690041 (by decide +kernel))
private theorem p5881 : Nat.Prime 5881 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p276736337 : Nat.Prime 276736337 :=
  certified_prime (a:=5) (f:=[(2, 4), (17, 1), (173, 1), (5881, 1)]) (.cons p2 (.cons p17 (.cons p173 (.cons p5881 .nil)))) (by decide +kernel)
private theorem p4981254067 : Nat.Prime 4981254067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (276736337, 1)]) (.cons p2 (.cons p3 (.cons p276736337 .nil))) (by decide +kernel)
private theorem p36787 : Nat.Prime 36787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6131, 1)]) (.cons p2 (.cons p3 (.cons p6131 .nil))) (by decide +kernel)
private theorem p4981254097 : Nat.Prime 4981254097 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (31, 1), (36787, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 (.cons p36787 .nil)))))) (by decide +kernel)
private theorem row17643 : Covered 17643 17644 :=
  one (certified_pair (j:=17643) (d:=15) p4981254067 p4981254097 (by decide +kernel))
private theorem p129277 : Nat.Prime 129277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4981818473 : Nat.Prime 4981818473 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (4817, 1), (129277, 1)]) (.cons p2 (.cons p4817 (.cons p129277 .nil))) (by decide +kernel)
private theorem p31189 : Nat.Prime 31189 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (23, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p113 .nil)))) (by decide +kernel)
private theorem p4981818971 : Nat.Prime 4981818971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (15973, 1), (31189, 1)]) (.cons p2 (.cons p5 (.cons p15973 (.cons p31189 .nil)))) (by decide +kernel)
private theorem row17644 : Covered 17644 17645 :=
  one (certified_pair (j:=17644) (d:=249) p4981818473 p4981818971 (by decide +kernel))
private theorem p5527 : Nat.Prime 5527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p386891 : Nat.Prime 386891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (5527, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5527 .nil)))) (by decide +kernel)
private theorem p4982382299 : Nat.Prime 4982382299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (137, 1), (386891, 1)]) (.cons p2 (.cons p47 (.cons p137 (.cons p386891 .nil)))) (by decide +kernel)
private theorem p955211 : Nat.Prime 955211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (1619, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p1619 .nil)))) (by decide +kernel)
private theorem p1910423 : Nat.Prime 1910423 :=
  certified_prime (a:=5) (f:=[(2, 1), (955211, 1)]) (.cons p2 (.cons p955211 .nil)) (by decide +kernel)
private theorem p3820847 : Nat.Prime 3820847 :=
  certified_prime (a:=5) (f:=[(2, 1), (1910423, 1)]) (.cons p2 (.cons p1910423 .nil)) (by decide +kernel)
private theorem p4982384489 : Nat.Prime 4982384489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (163, 1), (3820847, 1)]) (.cons p2 (.cons p163 (.cons p3820847 .nil))) (by decide +kernel)
private theorem row17645 : Covered 17645 17646 :=
  one (certified_pair (j:=17645) (d:=1095) p4982382299 p4982384489 (by decide +kernel))
private theorem p174583 : Nat.Prime 174583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (53, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4982947987 : Nat.Prime 4982947987 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (71, 1), (174583, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p71 (.cons p174583 .nil))))) (by decide +kernel)
private theorem p260179 : Nat.Prime 260179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p421 .nil)))) (by decide +kernel)
private theorem p4982948209 : Nat.Prime 4982948209 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 2), (7, 1), (19, 1), (260179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p260179 .nil))))) (by decide +kernel)
private theorem row17646 : Covered 17646 17647 :=
  one (certified_pair (j:=17646) (d:=111) p4982947987 p4982948209 (by decide +kernel))
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1245878017 : Nat.Prime 1245878017 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (449, 1), (3613, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p3613 .nil)))) (by decide +kernel)
private theorem p4983512069 : Nat.Prime 4983512069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1245878017, 1)]) (.cons p2 (.cons p1245878017 .nil)) (by decide +kernel)
private theorem p521179 : Nat.Prime 521179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (12409, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12409 .nil)))) (by decide +kernel)
private theorem p4983513599 : Nat.Prime 4983513599 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (683, 1), (521179, 1)]) (.cons p2 (.cons p7 (.cons p683 (.cons p521179 .nil)))) (by decide +kernel)
private theorem row17647 : Covered 17647 17648 :=
  one (certified_pair (j:=17647) (d:=765) p4983512069 p4983513599 (by decide +kernel))
private theorem p34611649 : Nat.Prime 34611649 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (71, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p2539 .nil)))) (by decide +kernel)
private theorem p623009683 : Nat.Prime 623009683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (34611649, 1)]) (.cons p2 (.cons p3 (.cons p34611649 .nil))) (by decide +kernel)
private theorem p2492038733 : Nat.Prime 2492038733 :=
  certified_prime (a:=2) (f:=[(2, 2), (623009683, 1)]) (.cons p2 (.cons p623009683 .nil)) (by decide +kernel)
private theorem p4984077467 : Nat.Prime 4984077467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2492038733, 1)]) (.cons p2 (.cons p2492038733 .nil)) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p4984077737 : Nat.Prime 4984077737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (599, 1), (4111, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p599 (.cons p4111 .nil))))) (by decide +kernel)
private theorem row17648 : Covered 17648 17649 :=
  one (certified_pair (j:=17648) (d:=135) p4984077467 p4984077737 (by decide +kernel))
private theorem p37762441 : Nat.Prime 37762441 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (107, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p107 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p4984642213 : Nat.Prime 4984642213 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (37762441, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37762441 .nil)))) (by decide +kernel)
private theorem p13903 : Nat.Prime 13903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 .nil)))) (by decide +kernel)
private theorem p4984642591 : Nat.Prime 4984642591 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (19, 1), (37, 1), (13903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p37 (.cons p13903 .nil))))))) (by decide +kernel)
private theorem row17649 : Covered 17649 17650 :=
  one (certified_pair (j:=17649) (d:=189) p4984642213 p4984642591 (by decide +kernel))
private theorem p37997 : Nat.Prime 37997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p59 .nil)))) (by decide +kernel)
private theorem p7599401 : Nat.Prime 7599401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (37997, 1)]) (.cons p2 (.cons p5 (.cons p37997 .nil))) (by decide +kernel)
private theorem p4985207057 : Nat.Prime 4985207057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (41, 1), (7599401, 1)]) (.cons p2 (.cons p41 (.cons p7599401 .nil))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p9041 : Nat.Prime 9041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p498520741 : Nat.Prime 498520741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (919, 1), (9041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p919 (.cons p9041 .nil))))) (by decide +kernel)
private theorem p4985207411 : Nat.Prime 4985207411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (498520741, 1)]) (.cons p2 (.cons p5 (.cons p498520741 .nil))) (by decide +kernel)
private theorem row17650 : Covered 17650 17651 :=
  one (certified_pair (j:=17650) (d:=177) p4985207057 p4985207411 (by decide +kernel))
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p85961587 : Nat.Prime 85961587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (113, 1), (6673, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p113 (.cons p6673 .nil))))) (by decide +kernel)
private theorem p4985772047 : Nat.Prime 4985772047 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (29, 1), (85961587, 1)]) (.cons p2 (.cons p29 (.cons p85961587 .nil))) (by decide +kernel)
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p4985772149 : Nat.Prime 4985772149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (4861, 1), (5233, 1)]) (.cons p2 (.cons p7 (.cons p4861 (.cons p5233 .nil)))) (by decide +kernel)
private theorem row17651 : Covered 17651 17652 :=
  one (certified_pair (j:=17651) (d:=51) p4985772047 p4985772149 (by decide +kernel))
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p200351 : Nat.Prime 200351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (4007, 1)]) (.cons p2 (.cons p5 (.cons p4007 .nil))) (by decide +kernel)
private theorem p4986335689 : Nat.Prime 4986335689 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 1), (17, 1), (61, 1), (200351, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p200351 .nil))))) (by decide +kernel)
private theorem p883163 : Nat.Prime 883163 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (199, 1), (317, 1)]) (.cons p2 (.cons p7 (.cons p199 (.cons p317 .nil)))) (by decide +kernel)
private theorem p4986338299 : Nat.Prime 4986338299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (941, 1), (883163, 1)]) (.cons p2 (.cons p3 (.cons p941 (.cons p883163 .nil)))) (by decide +kernel)
private theorem row17652 : Covered 17652 17653 :=
  one (certified_pair (j:=17652) (d:=1305) p4986335689 p4986338299 (by decide +kernel))
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p4986901901 : Nat.Prime 4986901901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (5261, 1), (9479, 1)]) (.cons p2 (.cons p5 (.cons p5261 (.cons p9479 .nil)))) (by decide +kernel)
private theorem p4986901943 : Nat.Prime 4986901943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (281, 1), (769, 1), (1049, 1)]) (.cons p2 (.cons p11 (.cons p281 (.cons p769 (.cons p1049 .nil))))) (by decide +kernel)
private theorem row17653 : Covered 17653 17654 :=
  one (certified_pair (j:=17653) (d:=21) p4986901901 p4986901943 (by decide +kernel))
private theorem p7333 : Nat.Prime 7333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p4987466621 : Nat.Prime 4987466621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (1097, 1), (7333, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1097 (.cons p7333 .nil))))) (by decide +kernel)
private theorem p359483 : Nat.Prime 359483 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1), (109, 1)]) (.cons p2 (.cons p17 (.cons p97 (.cons p109 .nil)))) (by decide +kernel)
private theorem p4987467143 : Nat.Prime 4987467143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (991, 1), (359483, 1)]) (.cons p2 (.cons p7 (.cons p991 (.cons p359483 .nil)))) (by decide +kernel)
private theorem row17654 : Covered 17654 17655 :=
  one (certified_pair (j:=17654) (d:=261) p4987466621 p4987467143 (by decide +kernel))
private theorem p44879 : Nat.Prime 44879 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (1181, 1)]) (.cons p2 (.cons p19 (.cons p1181 .nil))) (by decide +kernel)
private theorem p37788119 : Nat.Prime 37788119 :=
  certified_prime (a:=13) (f:=[(2, 1), (421, 1), (44879, 1)]) (.cons p2 (.cons p421 (.cons p44879 .nil))) (by decide +kernel)
private theorem p4988031709 : Nat.Prime 4988031709 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (37788119, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37788119 .nil)))) (by decide +kernel)
private theorem p4988032039 : Nat.Prime 4988032039 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (19, 1), (41, 1), (73, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p41 (.cons p73 (.cons p443 .nil))))))) (by decide +kernel)
private theorem row17655 : Covered 17655 17656 :=
  one (certified_pair (j:=17655) (d:=165) p4988031709 p4988032039 (by decide +kernel))
private theorem p4988596673 : Nat.Prime 4988596673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (89, 1), (919, 1), (953, 1)]) (.cons p2 (.cons p89 (.cons p919 (.cons p953 .nil)))) (by decide +kernel)
private theorem p301681 : Nat.Prime 301681 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p419 .nil)))) (by decide +kernel)
private theorem p47062237 : Nat.Prime 47062237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (301681, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p301681 .nil)))) (by decide +kernel)
private theorem p4988597123 : Nat.Prime 4988597123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (53, 1), (47062237, 1)]) (.cons p2 (.cons p53 (.cons p47062237 .nil))) (by decide +kernel)
private theorem row17656 : Covered 17656 17657 :=
  one (certified_pair (j:=17656) (d:=225) p4988596673 p4988597123 (by decide +kernel))
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p10799 : Nat.Prime 10799 :=
  certified_prime (a:=19) (f:=[(2, 1), (5399, 1)]) (.cons p2 (.cons p5399 .nil)) (by decide +kernel)
private theorem p215981 : Nat.Prime 215981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (10799, 1)]) (.cons p2 (.cons p5 (.cons p10799 .nil))) (by decide +kernel)
private theorem p9071203 : Nat.Prime 9071203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (215981, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p215981 .nil)))) (by decide +kernel)
private theorem p4989161651 : Nat.Prime 4989161651 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 2), (11, 1), (9071203, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p9071203 .nil)))) (by decide +kernel)
private theorem p23986357 : Nat.Prime 23986357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (71, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p71 (.cons p599 .nil))))) (by decide +kernel)
private theorem p4989162257 : Nat.Prime 4989162257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (23986357, 1)]) (.cons p2 (.cons p13 (.cons p23986357 .nil))) (by decide +kernel)
private theorem row17657 : Covered 17657 17658 :=
  one (certified_pair (j:=17657) (d:=303) p4989161651 p4989162257 (by decide +kernel))
private theorem p171539 : Nat.Prime 171539 :=
  certified_prime (a:=2) (f:=[(2, 1), (199, 1), (431, 1)]) (.cons p2 (.cons p199 (.cons p431 .nil))) (by decide +kernel)
private theorem p4989726433 : Nat.Prime 4989726433 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (101, 1), (171539, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p171539 .nil)))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p43943 : Nat.Prime 43943 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (173, 1)]) (.cons p2 (.cons p127 (.cons p173 .nil))) (by decide +kernel)
private theorem p4989727651 : Nat.Prime 4989727651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (757, 1), (43943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p757 (.cons p43943 .nil))))) (by decide +kernel)
private theorem row17658 : Covered 17658 17659 :=
  one (certified_pair (j:=17658) (d:=609) p4989726433 p4989727651 (by decide +kernel))
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p4090403 : Nat.Prime 4090403 :=
  certified_prime (a:=2) (f:=[(2, 1), (1187, 1), (1723, 1)]) (.cons p2 (.cons p1187 (.cons p1723 .nil))) (by decide +kernel)
private theorem p4990291661 : Nat.Prime 4990291661 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (61, 1), (4090403, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p4090403 .nil)))) (by decide +kernel)
private theorem p11188997 : Nat.Prime 11188997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (59, 1), (521, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p59 (.cons p521 .nil))))) (by decide +kernel)
private theorem p4990292663 : Nat.Prime 4990292663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (223, 1), (11188997, 1)]) (.cons p2 (.cons p223 (.cons p11188997 .nil))) (by decide +kernel)
private theorem row17659 : Covered 17659 17660 :=
  one (certified_pair (j:=17659) (d:=501) p4990291661 p4990292663 (by decide +kernel))
private theorem p29357981 : Nat.Prime 29357981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (79, 1), (1093, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p79 (.cons p1093 .nil))))) (by decide +kernel)
private theorem p4990856771 : Nat.Prime 4990856771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (29357981, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29357981 .nil)))) (by decide +kernel)
private theorem p64877 : Nat.Prime 64877 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (331, 1)]) (.cons p2 (.cons p7 (.cons p331 .nil))) (by decide +kernel)
private theorem p4990857857 : Nat.Prime 4990857857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (601, 1), (64877, 1)]) (.cons p2 (.cons p601 (.cons p64877 .nil))) (by decide +kernel)
private theorem row17660 : Covered 17660 17661 :=
  one (certified_pair (j:=17660) (d:=543) p4990856771 p4990857857 (by decide +kernel))
private theorem p4991421997 : Nat.Prime 4991421997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (47, 1), (233, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p233 (.cons p1151 .nil)))))) (by decide +kernel)
private theorem p37699 : Nat.Prime 37699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4991422999 : Nat.Prime 4991422999 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (22067, 1), (37699, 1)]) (.cons p2 (.cons p3 (.cons p22067 (.cons p37699 .nil)))) (by decide +kernel)
private theorem row17661 : Covered 17661 17662 :=
  one (certified_pair (j:=17661) (d:=501) p4991421997 p4991422999 (by decide +kernel))
private theorem p8831 : Nat.Prime 8831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p883 .nil))) (by decide +kernel)
private theorem p4991987681 : Nat.Prime 4991987681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (3533, 1), (8831, 1)]) (.cons p2 (.cons p5 (.cons p3533 (.cons p8831 .nil)))) (by decide +kernel)
private theorem p32839 : Nat.Prime 32839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p421 .nil)))) (by decide +kernel)
private theorem p4991987747 : Nat.Prime 4991987747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 2), (263, 1), (32839, 1)]) (.cons p2 (.cons p17 (.cons p263 (.cons p32839 .nil)))) (by decide +kernel)
private theorem row17662 : Covered 17662 17663 :=
  one (certified_pair (j:=17662) (d:=33) p4991987681 p4991987747 (by decide +kernel))
private theorem p128621 : Nat.Prime 128621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p109 .nil)))) (by decide +kernel)
private theorem p4992552737 : Nat.Prime 4992552737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (1213, 1), (128621, 1)]) (.cons p2 (.cons p1213 (.cons p128621 .nil))) (by decide +kernel)
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2444933 : Nat.Prime 2444933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (3011, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p3011 .nil)))) (by decide +kernel)
private theorem p4992553187 : Nat.Prime 4992553187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1021, 1), (2444933, 1)]) (.cons p2 (.cons p1021 (.cons p2444933 .nil))) (by decide +kernel)
private theorem row17663 : Covered 17663 17664 :=
  one (certified_pair (j:=17663) (d:=225) p4992552737 p4992553187 (by decide +kernel))
private theorem p3152221 : Nat.Prime 3152221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (107, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p491 .nil))))) (by decide +kernel)
private theorem p277395449 : Nat.Prime 277395449 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (3152221, 1)]) (.cons p2 (.cons p11 (.cons p3152221 .nil))) (by decide +kernel)
private theorem p4993118083 : Nat.Prime 4993118083 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (277395449, 1)]) (.cons p2 (.cons p3 (.cons p277395449 .nil))) (by decide +kernel)
private theorem p4993118401 : Nat.Prime 4993118401 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 6), (3, 1), (5, 2), (61, 1), (17053, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p17053 .nil))))) (by decide +kernel)
private theorem row17664 : Covered 17664 17665 :=
  one (certified_pair (j:=17664) (d:=159) p4993118083 p4993118401 (by decide +kernel))
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p53773 : Nat.Prime 53773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4481, 1)]) (.cons p2 (.cons p3 (.cons p4481 .nil))) (by decide +kernel)
private theorem p4993683419 : Nat.Prime 4993683419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (787, 1), (53773, 1)]) (.cons p2 (.cons p59 (.cons p787 (.cons p53773 .nil)))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p4993683689 : Nat.Prime 4993683689 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (37, 1), (127, 1), (2711, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p127 (.cons p2711 .nil))))) (by decide +kernel)
private theorem row17665 : Covered 17665 17666 :=
  one (certified_pair (j:=17665) (d:=135) p4993683419 p4993683689 (by decide +kernel))
private theorem p35327 : Nat.Prime 35327 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1039, 1)]) (.cons p2 (.cons p17 (.cons p1039 .nil))) (by decide +kernel)
private theorem p32430187 : Nat.Prime 32430187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 1), (35327, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p35327 .nil)))) (by decide +kernel)
private theorem p4994248799 : Nat.Prime 4994248799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (32430187, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p32430187 .nil)))) (by decide +kernel)
private theorem p113505659 : Nat.Prime 113505659 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (19, 1), (47, 1), (1297, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p47 (.cons p1297 .nil))))) (by decide +kernel)
private theorem p4994248997 : Nat.Prime 4994248997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (113505659, 1)]) (.cons p2 (.cons p11 (.cons p113505659 .nil))) (by decide +kernel)
private theorem row17666 : Covered 17666 17667 :=
  one (certified_pair (j:=17666) (d:=99) p4994248799 p4994248997 (by decide +kernel))
private theorem p11099587 : Nat.Prime 11099587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (157, 1), (11783, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p11783 .nil)))) (by decide +kernel)
private theorem p4994814151 : Nat.Prime 4994814151 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (11099587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11099587 .nil)))) (by decide +kernel)
private theorem p10037 : Nat.Prime 10037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (193, 1)]) (.cons p2 (.cons p13 (.cons p193 .nil))) (by decide +kernel)
private theorem p2910731 : Nat.Prime 2910731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (10037, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p10037 .nil)))) (by decide +kernel)
private theorem p4994814397 : Nat.Prime 4994814397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (2910731, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p2910731 .nil))))) (by decide +kernel)
private theorem row17667 : Covered 17667 17668 :=
  one (certified_pair (j:=17667) (d:=123) p4994814151 p4994814397 (by decide +kernel))
private theorem p647741 : Nat.Prime 647741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (139, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p233 .nil)))) (by decide +kernel)
private theorem p4995378593 : Nat.Prime 4995378593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (241, 1), (647741, 1)]) (.cons p2 (.cons p241 (.cons p647741 .nil))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p4995380771 : Nat.Prime 4995380771 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (347, 1), (563, 1), (2557, 1)]) (.cons p2 (.cons p5 (.cons p347 (.cons p563 (.cons p2557 .nil))))) (by decide +kernel)
private theorem row17668 : Covered 17668 17669 :=
  one (certified_pair (j:=17668) (d:=1089) p4995378593 p4995380771 (by decide +kernel))
private theorem p16993 : Nat.Prime 16993 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1699301 : Nat.Prime 1699301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (16993, 1)]) (.cons p2 (.cons p5 (.cons p16993 .nil))) (by decide +kernel)
private theorem p71370643 : Nat.Prime 71370643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1699301, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1699301 .nil)))) (by decide +kernel)
private theorem p4995945011 : Nat.Prime 4995945011 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (71370643, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71370643 .nil)))) (by decide +kernel)
private theorem p312246577 : Nat.Prime 312246577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (197, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p4995945233 : Nat.Prime 4995945233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (312246577, 1)]) (.cons p2 (.cons p312246577 .nil)) (by decide +kernel)
private theorem row17669 : Covered 17669 17670 :=
  one (certified_pair (j:=17669) (d:=111) p4995945011 p4995945233 (by decide +kernel))
private theorem p4996510489 : Nat.Prime 4996510489 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 3), (37, 2), (61, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p61 (.cons p277 .nil))))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4996510699 : Nat.Prime 4996510699 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (17, 1), (59, 1), (461, 1), (1801, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p461 (.cons p1801 .nil)))))) (by decide +kernel)
private theorem row17670 : Covered 17670 17671 :=
  one (certified_pair (j:=17670) (d:=105) p4996510489 p4996510699 (by decide +kernel))
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p15173 : Nat.Prime 15173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3793, 1)]) (.cons p2 (.cons p3793 .nil)) (by decide +kernel)
private theorem p227139811 : Nat.Prime 227139811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (499, 1), (15173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p499 (.cons p15173 .nil))))) (by decide +kernel)
private theorem p4997075843 : Nat.Prime 4997075843 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (227139811, 1)]) (.cons p2 (.cons p11 (.cons p227139811 .nil))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p68611 : Nat.Prime 68611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2287 .nil)))) (by decide +kernel)
private theorem p4997076353 : Nat.Prime 4997076353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (569, 1), (68611, 1)]) (.cons p2 (.cons p569 (.cons p68611 .nil))) (by decide +kernel)
private theorem row17671 : Covered 17671 17672 :=
  one (certified_pair (j:=17671) (d:=255) p4997075843 p4997076353 (by decide +kernel))
private theorem p27459569 : Nat.Prime 27459569 :=
  certified_prime (a:=3) (f:=[(2, 4), (383, 1), (4481, 1)]) (.cons p2 (.cons p383 (.cons p4481 .nil))) (by decide +kernel)
private theorem p4997641559 : Nat.Prime 4997641559 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (7, 1), (13, 1), (27459569, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p27459569 .nil)))) (by decide +kernel)
private theorem p7349473 : Nat.Prime 7349473 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (13, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p151 .nil)))) (by decide +kernel)
private theorem p73494731 : Nat.Prime 73494731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7349473, 1)]) (.cons p2 (.cons p5 (.cons p7349473 .nil))) (by decide +kernel)
private theorem p4997641709 : Nat.Prime 4997641709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (73494731, 1)]) (.cons p2 (.cons p17 (.cons p73494731 .nil))) (by decide +kernel)
private theorem row17672 : Covered 17672 17673 :=
  one (certified_pair (j:=17672) (d:=75) p4997641559 p4997641709 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p10987 : Nat.Prime 10987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p1831 .nil))) (by decide +kernel)
private theorem p833034341 : Nat.Prime 833034341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (223, 1), (10987, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p223 (.cons p10987 .nil))))) (by decide +kernel)
private theorem p4998206047 : Nat.Prime 4998206047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (833034341, 1)]) (.cons p2 (.cons p3 (.cons p833034341 .nil))) (by decide +kernel)
private theorem p1928321 : Nat.Prime 1928321 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 1), (23, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p131 .nil)))) (by decide +kernel)
private theorem p15426569 : Nat.Prime 15426569 :=
  certified_prime (a:=3) (f:=[(2, 3), (1928321, 1)]) (.cons p2 (.cons p1928321 .nil)) (by decide +kernel)
private theorem p4998208357 : Nat.Prime 4998208357 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 4), (15426569, 1)]) (.cons p2 (.cons p3 (.cons p15426569 .nil))) (by decide +kernel)
private theorem row17673 : Covered 17673 17674 :=
  one (certified_pair (j:=17673) (d:=1155) p4998206047 p4998208357 (by decide +kernel))
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p130489 : Nat.Prime 130489 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5437, 1)]) (.cons p2 (.cons p3 (.cons p5437 .nil))) (by decide +kernel)
private theorem p4998772613 : Nat.Prime 4998772613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (157, 1), (130489, 1)]) (.cons p2 (.cons p61 (.cons p157 (.cons p130489 .nil)))) (by decide +kernel)
private theorem p13883 : Nat.Prime 13883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p631 .nil))) (by decide +kernel)
private theorem p83299 : Nat.Prime 83299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13883, 1)]) (.cons p2 (.cons p3 (.cons p13883 .nil))) (by decide +kernel)
private theorem p4998772991 : Nat.Prime 4998772991 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (353, 1), (83299, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p353 (.cons p83299 .nil))))) (by decide +kernel)
private theorem row17674 : Covered 17674 17675 :=
  one (certified_pair (j:=17674) (d:=189) p4998772613 p4998772991 (by decide +kernel))
private theorem p8839 : Nat.Prime 8839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p4999338401 : Nat.Prime 4999338401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 2), (7, 1), (101, 1), (8839, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p8839 .nil))))) (by decide +kernel)
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p20063 : Nat.Prime 20063 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1433, 1)]) (.cons p2 (.cons p7 (.cons p1433 .nil))) (by decide +kernel)
private theorem p4999338467 : Nat.Prime 4999338467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (5417, 1), (20063, 1)]) (.cons p2 (.cons p23 (.cons p5417 (.cons p20063 .nil)))) (by decide +kernel)
private theorem row17675 : Covered 17675 17676 :=
  one (certified_pair (j:=17675) (d:=33) p4999338401 p4999338467 (by decide +kernel))
private theorem p4999903423 : Nat.Prime 4999903423 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (239, 1), (317, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p239 (.cons p317 (.cons p647 .nil)))))) (by decide +kernel)
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p4999904773 : Nat.Prime 4999904773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (61, 1), (131, 1), (2267, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 (.cons p131 (.cons p2267 .nil)))))) (by decide +kernel)
private theorem row17676 : Covered 17676 17677 :=
  one (certified_pair (j:=17676) (d:=675) p4999903423 p4999904773 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5000469587 : Nat.Prime 5000469587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (137, 1), (677, 1), (3851, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p677 (.cons p3851 .nil))))) (by decide +kernel)
private theorem p5000470001 : Nat.Prime 5000470001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 4), (29, 1), (43, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p43 (.cons p401 .nil))))) (by decide +kernel)
private theorem row17677 : Covered 17677 17678 :=
  one (certified_pair (j:=17677) (d:=207) p5000469587 p5000470001 (by decide +kernel))
private theorem p227319793 : Nat.Prime 227319793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (421, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p421 (.cons p1607 .nil))))) (by decide +kernel)
private theorem p5001035447 : Nat.Prime 5001035447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (227319793, 1)]) (.cons p2 (.cons p11 (.cons p227319793 .nil))) (by decide +kernel)
private theorem p27541 : Nat.Prime 27541 :=
  certified_prime (a:=19) (f:=[(2, 2), (3, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p165247 : Nat.Prime 165247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (27541, 1)]) (.cons p2 (.cons p3 (.cons p27541 .nil))) (by decide +kernel)
private theorem p12889267 : Nat.Prime 12889267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (165247, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p165247 .nil)))) (by decide +kernel)
private theorem p5001035597 : Nat.Prime 5001035597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (97, 1), (12889267, 1)]) (.cons p2 (.cons p97 (.cons p12889267 .nil))) (by decide +kernel)
private theorem row17678 : Covered 17678 17679 :=
  one (certified_pair (j:=17678) (d:=75) p5001035447 p5001035597 (by decide +kernel))
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5954287 : Nat.Prime 5954287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (23, 1), (3319, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p3319 .nil))))) (by decide +kernel)
private theorem p5001601081 : Nat.Prime 5001601081 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (5954287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5954287 .nil))))) (by decide +kernel)
private theorem p42841 : Nat.Prime 42841 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p12081163 : Nat.Prime 12081163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (42841, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p42841 .nil)))) (by decide +kernel)
private theorem p5001601483 : Nat.Prime 5001601483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (12081163, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p12081163 .nil)))) (by decide +kernel)
private theorem row17679 : Covered 17679 17680 :=
  one (certified_pair (j:=17679) (d:=201) p5001601081 p5001601483 (by decide +kernel))
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p8443 : Nat.Prime 8443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p185747 : Nat.Prime 185747 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (8443, 1)]) (.cons p2 (.cons p11 (.cons p8443 .nil))) (by decide +kernel)
private theorem p5002166711 : Nat.Prime 5002166711 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (2693, 1), (185747, 1)]) (.cons p2 (.cons p5 (.cons p2693 (.cons p185747 .nil)))) (by decide +kernel)
private theorem p563561 : Nat.Prime 563561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (73, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p193 .nil)))) (by decide +kernel)
private theorem p5002167437 : Nat.Prime 5002167437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (317, 1), (563561, 1)]) (.cons p2 (.cons p7 (.cons p317 (.cons p563561 .nil)))) (by decide +kernel)
private theorem row17680 : Covered 17680 17681 :=
  one (certified_pair (j:=17680) (d:=363) p5002166711 p5002167437 (by decide +kernel))
private theorem p21089 : Nat.Prime 21089 :=
  certified_prime (a:=3) (f:=[(2, 5), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p2501366291 : Nat.Prime 2501366291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (409, 1), (21089, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p409 (.cons p21089 .nil))))) (by decide +kernel)
private theorem p5002732583 : Nat.Prime 5002732583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2501366291, 1)]) (.cons p2 (.cons p2501366291 .nil)) (by decide +kernel)
private theorem p5002733213 : Nat.Prime 5002733213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (101, 1), (107, 1), (6091, 1)]) (.cons p2 (.cons p19 (.cons p101 (.cons p107 (.cons p6091 .nil))))) (by decide +kernel)
private theorem row17681 : Covered 17681 17682 :=
  one (certified_pair (j:=17681) (d:=315) p5002732583 p5002733213 (by decide +kernel))
private theorem p16661 : Nat.Prime 16661 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5003298301 : Nat.Prime 5003298301 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (16661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p16661 .nil))))))) (by decide +kernel)
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p106867 : Nat.Prime 106867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1979, 1)]) (.cons p2 (.cons p3 (.cons p1979 .nil))) (by decide +kernel)
private theorem p5003299207 : Nat.Prime 5003299207 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (17, 2), (106867, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p106867 .nil)))) (by decide +kernel)
private theorem row17682 : Covered 17682 17683 :=
  one (certified_pair (j:=17682) (d:=453) p5003298301 p5003299207 (by decide +kernel))
private theorem p285023 : Nat.Prime 285023 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (83, 1), (101, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p101 .nil)))) (by decide +kernel)
private theorem p11970967 : Nat.Prime 11970967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (285023, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p285023 .nil)))) (by decide +kernel)
private theorem p5003864207 : Nat.Prime 5003864207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (11970967, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p11970967 .nil)))) (by decide +kernel)
private theorem p38833 : Nat.Prime 38833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p178709467 : Nat.Prime 178709467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1), (38833, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p38833 .nil))))) (by decide +kernel)
private theorem p5003865077 : Nat.Prime 5003865077 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (178709467, 1)]) (.cons p2 (.cons p7 (.cons p178709467 .nil))) (by decide +kernel)
private theorem row17683 : Covered 17683 17684 :=
  one (certified_pair (j:=17683) (d:=435) p5003864207 p5003865077 (by decide +kernel))
private theorem p9679 : Nat.Prime 9679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p1613 .nil))) (by decide +kernel)
private theorem p250221509 : Nat.Prime 250221509 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (281, 1), (9679, 1)]) (.cons p2 (.cons p23 (.cons p281 (.cons p9679 .nil)))) (by decide +kernel)
private theorem p5004430181 : Nat.Prime 5004430181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (250221509, 1)]) (.cons p2 (.cons p5 (.cons p250221509 .nil))) (by decide +kernel)
private theorem p13421 : Nat.Prime 13421 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p80527 : Nat.Prime 80527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13421, 1)]) (.cons p2 (.cons p3 (.cons p13421 .nil))) (by decide +kernel)
private theorem p5004430943 : Nat.Prime 5004430943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (193, 1), (80527, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p193 (.cons p80527 .nil))))) (by decide +kernel)
private theorem row17684 : Covered 17684 17685 :=
  one (certified_pair (j:=17684) (d:=381) p5004430181 p5004430943 (by decide +kernel))
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p18537023 : Nat.Prime 18537023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (337, 1), (3929, 1)]) (.cons p2 (.cons p7 (.cons p337 (.cons p3929 .nil)))) (by decide +kernel)
private theorem p5004996211 : Nat.Prime 5004996211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (18537023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18537023 .nil)))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p157747 : Nat.Prime 157747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p431 .nil)))) (by decide +kernel)
private theorem p5004996817 : Nat.Prime 5004996817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (661, 1), (157747, 1)]) (.cons p2 (.cons p3 (.cons p661 (.cons p157747 .nil)))) (by decide +kernel)
private theorem row17685 : Covered 17685 17686 :=
  one (certified_pair (j:=17685) (d:=303) p5004996211 p5004996817 (by decide +kernel))
private theorem p7213 : Nat.Prime 7213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p5783 : Nat.Prime 5783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p173491 : Nat.Prime 173491 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (5783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5783 .nil)))) (by decide +kernel)
private theorem p5005562333 : Nat.Prime 5005562333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7213, 1), (173491, 1)]) (.cons p2 (.cons p7213 (.cons p173491 .nil))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p74051 : Nat.Prime 74051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (1481, 1)]) (.cons p2 (.cons p5 (.cons p1481 .nil))) (by decide +kernel)
private theorem p444307 : Nat.Prime 444307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (74051, 1)]) (.cons p2 (.cons p3 (.cons p74051 .nil))) (by decide +kernel)
private theorem p5005562663 : Nat.Prime 5005562663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (131, 1), (444307, 1)]) (.cons p2 (.cons p43 (.cons p131 (.cons p444307 .nil)))) (by decide +kernel)
private theorem row17686 : Covered 17686 17687 :=
  one (certified_pair (j:=17686) (d:=165) p5005562333 p5005562663 (by decide +kernel))
private theorem p378793 : Nat.Prime 378793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (5261, 1)]) (.cons p2 (.cons p3 (.cons p5261 .nil))) (by decide +kernel)
private theorem p5006128289 : Nat.Prime 5006128289 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (59, 1), (378793, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p378793 .nil)))) (by decide +kernel)
private theorem p2637581 : Nat.Prime 2637581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (19, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p631 .nil))))) (by decide +kernel)
private theorem p5006128739 : Nat.Prime 5006128739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (73, 1), (2637581, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p2637581 .nil)))) (by decide +kernel)
private theorem row17687 : Covered 17687 17688 :=
  one (certified_pair (j:=17687) (d:=225) p5006128289 p5006128739 (by decide +kernel))
private theorem p39735671 : Nat.Prime 39735671 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (337, 1), (907, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p337 (.cons p907 .nil))))) (by decide +kernel)
private theorem p5006694547 : Nat.Prime 5006694547 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (39735671, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p39735671 .nil)))) (by decide +kernel)
private theorem p5006694577 : Nat.Prime 5006694577 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (97, 1), (181, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97 (.cons p181 (.cons p457 .nil)))))) (by decide +kernel)
private theorem row17688 : Covered 17688 17689 :=
  one (certified_pair (j:=17688) (d:=15) p5006694547 p5006694577 (by decide +kernel))
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p500726059 : Nat.Prime 500726059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (337, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p337 (.cons p2081 .nil)))))) (by decide +kernel)
private theorem p5007260591 : Nat.Prime 5007260591 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (500726059, 1)]) (.cons p2 (.cons p5 (.cons p500726059 .nil))) (by decide +kernel)
private theorem p9935041 : Nat.Prime 9935041 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (5, 1), (79, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p131 .nil))))) (by decide +kernel)
private theorem p178830739 : Nat.Prime 178830739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (9935041, 1)]) (.cons p2 (.cons p3 (.cons p9935041 .nil))) (by decide +kernel)
private theorem p5007260693 : Nat.Prime 5007260693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (178830739, 1)]) (.cons p2 (.cons p7 (.cons p178830739 .nil))) (by decide +kernel)
private theorem row17689 : Covered 17689 17690 :=
  one (certified_pair (j:=17689) (d:=51) p5007260591 p5007260693 (by decide +kernel))
private theorem p529033 : Nat.Prime 529033 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p67 .nil))))) (by decide +kernel)
private theorem p5007826379 : Nat.Prime 5007826379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4733, 1), (529033, 1)]) (.cons p2 (.cons p4733 (.cons p529033 .nil))) (by decide +kernel)
private theorem p18521 : Nat.Prime 18521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p463 .nil))) (by decide +kernel)
private theorem p111127 : Nat.Prime 111127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (18521, 1)]) (.cons p2 (.cons p3 (.cons p18521 .nil))) (by decide +kernel)
private theorem p5007827129 : Nat.Prime 5007827129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (43, 1), (131, 1), (111127, 1)]) (.cons p2 (.cons p43 (.cons p131 (.cons p111127 .nil)))) (by decide +kernel)
private theorem row17690 : Covered 17690 17691 :=
  one (certified_pair (j:=17690) (d:=375) p5007826379 p5007827129 (by decide +kernel))
private theorem p26261 : Nat.Prime 26261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p5008392877 : Nat.Prime 5008392877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (691, 1), (26261, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p691 (.cons p26261 .nil))))) (by decide +kernel)
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p92748017 : Nat.Prime 92748017 :=
  certified_prime (a:=3) (f:=[(2, 4), (983, 1), (5897, 1)]) (.cons p2 (.cons p983 (.cons p5897 .nil))) (by decide +kernel)
private theorem p5008392919 : Nat.Prime 5008392919 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (92748017, 1)]) (.cons p2 (.cons p3 (.cons p92748017 .nil))) (by decide +kernel)
private theorem row17691 : Covered 17691 17692 :=
  one (certified_pair (j:=17691) (d:=21) p5008392877 p5008392919 (by decide +kernel))
private theorem p1252239697 : Nat.Prime 1252239697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (257, 1), (11279, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p11279 .nil)))) (by decide +kernel)
private theorem p5008958789 : Nat.Prime 5008958789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1252239697, 1)]) (.cons p2 (.cons p1252239697 .nil)) (by decide +kernel)
private theorem p434881 : Nat.Prime 434881 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p5008959359 : Nat.Prime 5008959359 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (13, 1), (443, 1), (434881, 1)]) (.cons p2 (.cons p13 (.cons p443 (.cons p434881 .nil)))) (by decide +kernel)
private theorem row17692 : Covered 17692 17693 :=
  one (certified_pair (j:=17692) (d:=285) p5008958789 p5008959359 (by decide +kernel))
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p13219 : Nat.Prime 13219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p2203 .nil))) (by decide +kernel)
private theorem p5009525117 : Nat.Prime 5009525117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (5573, 1), (13219, 1)]) (.cons p2 (.cons p17 (.cons p5573 (.cons p13219 .nil)))) (by decide +kernel)
private theorem p8609 : Nat.Prime 8609 :=
  certified_prime (a:=3) (f:=[(2, 5), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p15313 : Nat.Prime 15313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5009525447 : Nat.Prime 5009525447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (8609, 1), (15313, 1)]) (.cons p2 (.cons p19 (.cons p8609 (.cons p15313 .nil)))) (by decide +kernel)
private theorem row17693 : Covered 17693 17694 :=
  one (certified_pair (j:=17693) (d:=165) p5009525117 p5009525447 (by decide +kernel))
private theorem p6325873 : Nat.Prime 6325873 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (67, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p281 .nil))))) (by decide +kernel)
private theorem p75910477 : Nat.Prime 75910477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6325873, 1)]) (.cons p2 (.cons p3 (.cons p6325873 .nil))) (by decide +kernel)
private theorem p5010091483 : Nat.Prime 5010091483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (75910477, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p75910477 .nil)))) (by decide +kernel)
private theorem p94033 : Nat.Prime 94033 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 2), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p376133 : Nat.Prime 376133 :=
  certified_prime (a:=2) (f:=[(2, 2), (94033, 1)]) (.cons p2 (.cons p94033 .nil)) (by decide +kernel)
private theorem p5010091561 : Nat.Prime 5010091561 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (37, 1), (376133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p376133 .nil))))) (by decide +kernel)
private theorem row17694 : Covered 17694 17695 :=
  one (certified_pair (j:=17694) (d:=39) p5010091483 p5010091561 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p5010657581 : Nat.Prime 5010657581 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (1229, 1), (10729, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1229 (.cons p10729 .nil))))) (by decide +kernel)
private theorem p72673 : Nat.Prime 72673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p2505329003 : Nat.Prime 2505329003 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1567, 1), (72673, 1)]) (.cons p2 (.cons p11 (.cons p1567 (.cons p72673 .nil)))) (by decide +kernel)
private theorem p5010658007 : Nat.Prime 5010658007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2505329003, 1)]) (.cons p2 (.cons p2505329003 .nil)) (by decide +kernel)
private theorem row17695 : Covered 17695 17696 :=
  one (certified_pair (j:=17695) (d:=213) p5010657581 p5010658007 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p7559 : Nat.Prime 7559 :=
  certified_prime (a:=13) (f:=[(2, 1), (3779, 1)]) (.cons p2 (.cons p3779 .nil)) (by decide +kernel)
private theorem p5011223933 : Nat.Prime 5011223933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (19, 1), (61, 1), (7559, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p61 (.cons p7559 .nil)))))) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p5555681 : Nat.Prime 5555681 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1), (2671, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2671 .nil)))) (by decide +kernel)
private theorem p5011224263 : Nat.Prime 5011224263 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (11, 1), (41, 1), (5555681, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p5555681 .nil)))) (by decide +kernel)
private theorem row17696 : Covered 17696 17697 :=
  one (certified_pair (j:=17696) (d:=165) p5011223933 p5011224263 (by decide +kernel))
private theorem p15241 : Nat.Prime 15241 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p5011789477 : Nat.Prime 5011789477 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (67, 1), (409, 1), (15241, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p409 (.cons p15241 .nil))))) (by decide +kernel)
private theorem p1796341 : Nat.Prime 1796341 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p5011791391 : Nat.Prime 5011791391 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (31, 1), (1796341, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1796341 .nil))))) (by decide +kernel)
private theorem row17697 : Covered 17697 17698 :=
  one (certified_pair (j:=17697) (d:=957) p5011789477 p5011791391 (by decide +kernel))
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p10229299 : Nat.Prime 10229299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (337, 1), (5059, 1)]) (.cons p2 (.cons p3 (.cons p337 (.cons p5059 .nil)))) (by decide +kernel)
private theorem p5012356511 : Nat.Prime 5012356511 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (7, 2), (10229299, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p10229299 .nil)))) (by decide +kernel)
private theorem p37409 : Nat.Prime 37409 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p5012357093 : Nat.Prime 5012357093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (41, 1), (43, 1), (37409, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p43 (.cons p37409 .nil))))) (by decide +kernel)
private theorem row17698 : Covered 17698 17699 :=
  one (certified_pair (j:=17698) (d:=291) p5012356511 p5012357093 (by decide +kernel))
private theorem p14683 : Nat.Prime 14683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p2447 .nil))) (by decide +kernel)
private theorem p34141 : Nat.Prime 34141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p569 .nil)))) (by decide +kernel)
private theorem p5012923031 : Nat.Prime 5012923031 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (14683, 1), (34141, 1)]) (.cons p2 (.cons p5 (.cons p14683 (.cons p34141 .nil)))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1253230843 : Nat.Prime 1253230843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (47, 1), (151, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 (.cons p151 (.cons p1549 .nil)))))) (by decide +kernel)
private theorem p5012923373 : Nat.Prime 5012923373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1253230843, 1)]) (.cons p2 (.cons p1253230843 .nil)) (by decide +kernel)
private theorem row17699 : Covered 17699 17700 :=
  one (certified_pair (j:=17699) (d:=171) p5012923031 p5012923373 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p5013489571 : Nat.Prime 5013489571 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (1109, 1), (4861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1109 (.cons p4861 .nil)))))) (by decide +kernel)
private theorem p52223851 : Nat.Prime 52223851 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (59, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p281 .nil)))))) (by decide +kernel)
private theorem p5013489697 : Nat.Prime 5013489697 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (52223851, 1)]) (.cons p2 (.cons p3 (.cons p52223851 .nil))) (by decide +kernel)
private theorem row17700 : Covered 17700 17701 :=
  one (certified_pair (j:=17700) (d:=63) p5013489571 p5013489697 (by decide +kernel))
private theorem p124529 : Nat.Prime 124529 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (181, 1)]) (.cons p2 (.cons p43 (.cons p181 .nil))) (by decide +kernel)
private theorem p249059 : Nat.Prime 249059 :=
  certified_prime (a:=2) (f:=[(2, 1), (124529, 1)]) (.cons p2 (.cons p124529 .nil)) (by decide +kernel)
private theorem p5014055789 : Nat.Prime 5014055789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (719, 1), (249059, 1)]) (.cons p2 (.cons p7 (.cons p719 (.cons p249059 .nil)))) (by decide +kernel)
private theorem p29231 : Nat.Prime 29231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (37, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1110779 : Nat.Prime 1110779 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (29231, 1)]) (.cons p2 (.cons p19 (.cons p29231 .nil))) (by decide +kernel)
private theorem p5014056407 : Nat.Prime 5014056407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (61, 1), (1110779, 1)]) (.cons p2 (.cons p37 (.cons p61 (.cons p1110779 .nil)))) (by decide +kernel)
private theorem row17701 : Covered 17701 17702 :=
  one (certified_pair (j:=17701) (d:=309) p5014055789 p5014056407 (by decide +kernel))
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p5014621961 : Nat.Prime 5014621961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (137, 1), (241, 1), (3797, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p241 (.cons p3797 .nil))))) (by decide +kernel)
private theorem p33889 : Nat.Prime 33889 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p353 .nil))) (by decide +kernel)
private theorem p42496807 : Nat.Prime 42496807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (33889, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p33889 .nil))))) (by decide +kernel)
private theorem p5014623227 : Nat.Prime 5014623227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (42496807, 1)]) (.cons p2 (.cons p59 (.cons p42496807 .nil))) (by decide +kernel)
private theorem row17702 : Covered 17702 17703 :=
  one (certified_pair (j:=17702) (d:=633) p5014621961 p5014623227 (by decide +kernel))
private theorem p5015188657 : Nat.Prime 5015188657 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 3), (103, 1), (269, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p269 (.cons p419 .nil))))) (by decide +kernel)
private theorem p75987721 : Nat.Prime 75987721 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 4), (5, 1), (47, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p499 .nil))))) (by decide +kernel)
private theorem p5015189587 : Nat.Prime 5015189587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (75987721, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p75987721 .nil)))) (by decide +kernel)
private theorem row17703 : Covered 17703 17704 :=
  one (certified_pair (j:=17703) (d:=465) p5015188657 p5015189587 (by decide +kernel))
private theorem p7937 : Nat.Prime 7937 :=
  certified_prime (a:=3) (f:=[(2, 8), (31, 1)]) (.cons p2 (.cons p31 .nil)) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p45139 : Nat.Prime 45139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7523, 1)]) (.cons p2 (.cons p3 (.cons p7523 .nil))) (by decide +kernel)
private theorem p5015755403 : Nat.Prime 5015755403 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (7937, 1), (45139, 1)]) (.cons p2 (.cons p7 (.cons p7937 (.cons p45139 .nil)))) (by decide +kernel)
private theorem p11617 : Nat.Prime 11617 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p125393899 : Nat.Prime 125393899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (257, 1), (11617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 (.cons p11617 .nil))))) (by decide +kernel)
private theorem p5015755961 : Nat.Prime 5015755961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (125393899, 1)]) (.cons p2 (.cons p5 (.cons p125393899 .nil))) (by decide +kernel)
private theorem row17704 : Covered 17704 17705 :=
  one (certified_pair (j:=17704) (d:=279) p5015755403 p5015755961 (by decide +kernel))
private theorem p9649 : Nat.Prime 9649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p5016322121 : Nat.Prime 5016322121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (317, 1), (9649, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p317 (.cons p9649 .nil))))) (by decide +kernel)
private theorem p397301 : Nat.Prime 397301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (29, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p137 .nil)))) (by decide +kernel)
private theorem p5016322427 : Nat.Prime 5016322427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (107, 1), (397301, 1)]) (.cons p2 (.cons p59 (.cons p107 (.cons p397301 .nil)))) (by decide +kernel)
private theorem row17705 : Covered 17705 17706 :=
  one (certified_pair (j:=17705) (d:=153) p5016322121 p5016322427 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p22159 : Nat.Prime 22159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (1231, 1)]) (.cons p2 (.cons p3 (.cons p1231 .nil))) (by decide +kernel)
private theorem p2526127 : Nat.Prime 2526127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (22159, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p22159 .nil)))) (by decide +kernel)
private theorem p5016888223 : Nat.Prime 5016888223 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (331, 1), (2526127, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p2526127 .nil)))) (by decide +kernel)
private theorem p13417 : Nat.Prime 13417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1019693 : Nat.Prime 1019693 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (13417, 1)]) (.cons p2 (.cons p19 (.cons p13417 .nil))) (by decide +kernel)
private theorem p418074131 : Nat.Prime 418074131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (1019693, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1019693 .nil)))) (by decide +kernel)
private theorem p5016889573 : Nat.Prime 5016889573 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (418074131, 1)]) (.cons p2 (.cons p3 (.cons p418074131 .nil))) (by decide +kernel)
private theorem row17706 : Covered 17706 17707 :=
  one (certified_pair (j:=17706) (d:=675) p5016888223 p5016889573 (by decide +kernel))
private theorem p84869 : Nat.Prime 84869 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (433, 1)]) (.cons p2 (.cons p7 (.cons p433 .nil))) (by decide +kernel)
private theorem p5017455281 : Nat.Prime 5017455281 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (739, 1), (84869, 1)]) (.cons p2 (.cons p5 (.cons p739 (.cons p84869 .nil)))) (by decide +kernel)
private theorem p160981 : Nat.Prime 160981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2683 .nil)))) (by decide +kernel)
private theorem p313590989 : Nat.Prime 313590989 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1), (160981, 1)]) (.cons p2 (.cons p487 (.cons p160981 .nil))) (by decide +kernel)
private theorem p2508727913 : Nat.Prime 2508727913 :=
  certified_prime (a:=3) (f:=[(2, 3), (313590989, 1)]) (.cons p2 (.cons p313590989 .nil)) (by decide +kernel)
private theorem p5017455827 : Nat.Prime 5017455827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2508727913, 1)]) (.cons p2 (.cons p2508727913 .nil)) (by decide +kernel)
private theorem row17707 : Covered 17707 17708 :=
  one (certified_pair (j:=17707) (d:=273) p5017455281 p5017455827 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p5018021951 : Nat.Prime 5018021951 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 2), (67, 1), (811, 1), (1847, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p811 (.cons p1847 .nil))))) (by decide +kernel)
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p22699 : Nat.Prime 22699 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (13, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p5018022533 : Nat.Prime 5018022533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (3251, 1), (22699, 1)]) (.cons p2 (.cons p17 (.cons p3251 (.cons p22699 .nil)))) (by decide +kernel)
private theorem row17708 : Covered 17708 17709 :=
  one (certified_pair (j:=17708) (d:=291) p5018021951 p5018022533 (by decide +kernel))
private theorem p1548947 : Nat.Prime 1548947 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (43, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p43 (.cons p83 .nil))))) (by decide +kernel)
private theorem p27881047 : Nat.Prime 27881047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1548947, 1)]) (.cons p2 (.cons p3 (.cons p1548947 .nil))) (by decide +kernel)
private theorem p5018588461 : Nat.Prime 5018588461 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (27881047, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p27881047 .nil)))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p237151 : Nat.Prime 237151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p5018589463 : Nat.Prime 5018589463 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (3527, 1), (237151, 1)]) (.cons p2 (.cons p3 (.cons p3527 (.cons p237151 .nil)))) (by decide +kernel)
private theorem row17709 : Covered 17709 17710 :=
  one (certified_pair (j:=17709) (d:=501) p5018588461 p5018589463 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p343589 : Nat.Prime 343589 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (1753, 1)]) (.cons p2 (.cons p7 (.cons p1753 .nil))) (by decide +kernel)
private theorem p687179 : Nat.Prime 687179 :=
  certified_prime (a:=2) (f:=[(2, 1), (343589, 1)]) (.cons p2 (.cons p343589 .nil)) (by decide +kernel)
private theorem p5019155417 : Nat.Prime 5019155417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (83, 1), (687179, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p687179 .nil)))) (by decide +kernel)
private theorem p110749 : Nat.Prime 110749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p839 .nil)))) (by decide +kernel)
private theorem p442997 : Nat.Prime 442997 :=
  certified_prime (a:=2) (f:=[(2, 2), (110749, 1)]) (.cons p2 (.cons p110749 .nil)) (by decide +kernel)
private theorem p5019156011 : Nat.Prime 5019156011 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (103, 1), (442997, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p103 (.cons p442997 .nil))))) (by decide +kernel)
private theorem row17710 : Covered 17710 17711 :=
  one (certified_pair (j:=17710) (d:=297) p5019155417 p5019156011 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p173309 : Nat.Prime 173309 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (1171, 1)]) (.cons p2 (.cons p37 (.cons p1171 .nil))) (by decide +kernel)
private theorem p5019721877 : Nat.Prime 5019721877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (557, 1), (173309, 1)]) (.cons p2 (.cons p13 (.cons p557 (.cons p173309 .nil)))) (by decide +kernel)
private theorem p6370207 : Nat.Prime 6370207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (19, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p173 .nil))))) (by decide +kernel)
private theorem p2509861559 : Nat.Prime 2509861559 :=
  certified_prime (a:=7) (f:=[(2, 1), (197, 1), (6370207, 1)]) (.cons p2 (.cons p197 (.cons p6370207 .nil))) (by decide +kernel)
private theorem p5019723119 : Nat.Prime 5019723119 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (2509861559, 1)]) (.cons p2 (.cons p2509861559 .nil)) (by decide +kernel)
private theorem row17711 : Covered 17711 17712 :=
  one (certified_pair (j:=17711) (d:=621) p5019721877 p5019723119 (by decide +kernel))
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p790099 : Nat.Prime 790099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (3559, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p3559 .nil)))) (by decide +kernel)
private theorem p5020289047 : Nat.Prime 5020289047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (353, 1), (790099, 1)]) (.cons p2 (.cons p3 (.cons p353 (.cons p790099 .nil)))) (by decide +kernel)
private theorem p3637891 : Nat.Prime 3637891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (83, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p487 .nil))))) (by decide +kernel)
private theorem p5020289581 : Nat.Prime 5020289581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (3637891, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p3637891 .nil))))) (by decide +kernel)
private theorem row17712 : Covered 17712 17713 :=
  one (certified_pair (j:=17712) (d:=267) p5020289047 p5020289581 (by decide +kernel))
private theorem p406547 : Nat.Prime 406547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (71, 1), (409, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p409 .nil)))) (by decide +kernel)
private theorem p5020855451 : Nat.Prime 5020855451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (19, 1), (406547, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p406547 .nil))))) (by decide +kernel)
private theorem p5865487 : Nat.Prime 5865487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (181, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p181 (.cons p491 .nil))))) (by decide +kernel)
private theorem p5020856873 : Nat.Prime 5020856873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (107, 1), (5865487, 1)]) (.cons p2 (.cons p107 (.cons p5865487 .nil))) (by decide +kernel)
private theorem row17713 : Covered 17713 17714 :=
  one (certified_pair (j:=17713) (d:=711) p5020855451 p5020856873 (by decide +kernel))
private theorem p32917 : Nat.Prime 32917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem p5021422517 : Nat.Prime 5021422517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (3467, 1), (32917, 1)]) (.cons p2 (.cons p11 (.cons p3467 (.cons p32917 .nil)))) (by decide +kernel)
private theorem p21503 : Nat.Prime 21503 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (827, 1)]) (.cons p2 (.cons p13 (.cons p827 .nil))) (by decide +kernel)
private theorem p5021423567 : Nat.Prime 5021423567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (1979, 1), (21503, 1)]) (.cons p2 (.cons p59 (.cons p1979 (.cons p21503 .nil)))) (by decide +kernel)
private theorem row17714 : Covered 17714 17715 :=
  one (certified_pair (j:=17714) (d:=525) p5021422517 p5021423567 (by decide +kernel))
private theorem p16607 : Nat.Prime 16607 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (23, 1)]) (.cons p2 (.cons p19 (.cons p23 .nil))) (by decide +kernel)
private theorem p232499 : Nat.Prime 232499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (16607, 1)]) (.cons p2 (.cons p7 (.cons p16607 .nil))) (by decide +kernel)
private theorem p464999 : Nat.Prime 464999 :=
  certified_prime (a:=13) (f:=[(2, 1), (232499, 1)]) (.cons p2 (.cons p232499 .nil)) (by decide +kernel)
private theorem p5021989201 : Nat.Prime 5021989201 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 3), (5, 2), (464999, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p464999 .nil)))) (by decide +kernel)
private theorem p11959 : Nat.Prime 11959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p1993 .nil))) (by decide +kernel)
private theorem p5021990707 : Nat.Prime 5021990707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (179, 1), (11959, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p179 (.cons p11959 .nil)))))) (by decide +kernel)
private theorem row17715 : Covered 17715 17716 :=
  one (certified_pair (j:=17715) (d:=753) p5021989201 p5021990707 (by decide +kernel))
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p996539 : Nat.Prime 996539 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (3637, 1)]) (.cons p2 (.cons p137 (.cons p3637 .nil))) (by decide +kernel)
private theorem p29896171 : Nat.Prime 29896171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (996539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p996539 .nil)))) (by decide +kernel)
private theorem p1255639183 : Nat.Prime 1255639183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (29896171, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29896171 .nil)))) (by decide +kernel)
private theorem p5022556733 : Nat.Prime 5022556733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1255639183, 1)]) (.cons p2 (.cons p1255639183 .nil)) (by decide +kernel)
private theorem p17299 : Nat.Prime 17299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 2)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p5022557063 : Nat.Prime 5022557063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (179, 1), (811, 1), (17299, 1)]) (.cons p2 (.cons p179 (.cons p811 (.cons p17299 .nil)))) (by decide +kernel)
private theorem row17716 : Covered 17716 17717 :=
  one (certified_pair (j:=17716) (d:=165) p5022556733 p5022557063 (by decide +kernel))
private theorem p32429 : Nat.Prime 32429 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 2), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p5448073 : Nat.Prime 5448073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (32429, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p32429 .nil)))) (by decide +kernel)
private theorem p5023123307 : Nat.Prime 5023123307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (461, 1), (5448073, 1)]) (.cons p2 (.cons p461 (.cons p5448073 .nil))) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p14083 : Nat.Prime 14083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2347, 1)]) (.cons p2 (.cons p3 (.cons p2347 .nil))) (by decide +kernel)
private theorem p5023124441 : Nat.Prime 5023124441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (241, 1), (14083, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p241 (.cons p14083 .nil))))) (by decide +kernel)
private theorem row17717 : Covered 17717 17718 :=
  one (certified_pair (j:=17717) (d:=567) p5023123307 p5023124441 (by decide +kernel))
private theorem p5023690537 : Nat.Prime 5023690537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (83, 1), (109, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 (.cons p109 (.cons p1361 .nil)))))) (by decide +kernel)
private theorem p343289 : Nat.Prime 343289 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (47, 1), (83, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p83 .nil)))) (by decide +kernel)
private theorem p5023691227 : Nat.Prime 5023691227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (271, 1), (343289, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p343289 .nil)))) (by decide +kernel)
private theorem row17718 : Covered 17718 17719 :=
  one (certified_pair (j:=17718) (d:=345) p5023690537 p5023691227 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p907561 : Nat.Prime 907561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (2521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2521 .nil)))) (by decide +kernel)
private theorem p5024257697 : Nat.Prime 5024257697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (173, 1), (907561, 1)]) (.cons p2 (.cons p173 (.cons p907561 .nil))) (by decide +kernel)
private theorem p90599 : Nat.Prime 90599 :=
  certified_prime (a:=11) (f:=[(2, 1), (97, 1), (467, 1)]) (.cons p2 (.cons p97 (.cons p467 .nil))) (by decide +kernel)
private theorem p2512129073 : Nat.Prime 2512129073 :=
  certified_prime (a:=3) (f:=[(2, 4), (1733, 1), (90599, 1)]) (.cons p2 (.cons p1733 (.cons p90599 .nil))) (by decide +kernel)
private theorem p5024258147 : Nat.Prime 5024258147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2512129073, 1)]) (.cons p2 (.cons p2512129073 .nil)) (by decide +kernel)
private theorem row17719 : Covered 17719 17720 :=
  one (certified_pair (j:=17719) (d:=225) p5024257697 p5024258147 (by decide +kernel))
private theorem p65053 : Nat.Prime 65053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p139 .nil)))) (by decide +kernel)
private theorem p5024823827 : Nat.Prime 5024823827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (3511, 1), (65053, 1)]) (.cons p2 (.cons p11 (.cons p3511 (.cons p65053 .nil)))) (by decide +kernel)
private theorem p38113 : Nat.Prime 38113 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p609809 : Nat.Prime 609809 :=
  certified_prime (a:=3) (f:=[(2, 4), (38113, 1)]) (.cons p2 (.cons p38113 .nil)) (by decide +kernel)
private theorem p5024826161 : Nat.Prime 5024826161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (103, 1), (609809, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p609809 .nil)))) (by decide +kernel)
private theorem row17720 : Covered 17720 17721 :=
  one (certified_pair (j:=17720) (d:=1167) p5024823827 p5024826161 (by decide +kernel))
private theorem p10259 : Nat.Prime 10259 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (223, 1)]) (.cons p2 (.cons p23 (.cons p223 .nil))) (by decide +kernel)
private theorem p25380767 : Nat.Prime 25380767 :=
  certified_prime (a:=5) (f:=[(2, 1), (1237, 1), (10259, 1)]) (.cons p2 (.cons p1237 (.cons p10259 .nil))) (by decide +kernel)
private theorem p5025391867 : Nat.Prime 5025391867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (25380767, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p25380767 .nil)))) (by decide +kernel)
private theorem p865253 : Nat.Prime 865253 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1), (1087, 1)]) (.cons p2 (.cons p199 (.cons p1087 .nil))) (by decide +kernel)
private theorem p1730507 : Nat.Prime 1730507 :=
  certified_prime (a:=2) (f:=[(2, 1), (865253, 1)]) (.cons p2 (.cons p865253 .nil)) (by decide +kernel)
private theorem p5025392329 : Nat.Prime 5025392329 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 1), (11, 2), (1730507, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1730507 .nil)))) (by decide +kernel)
private theorem row17721 : Covered 17721 17722 :=
  one (certified_pair (j:=17721) (d:=231) p5025391867 p5025392329 (by decide +kernel))
private theorem p33587 : Nat.Prime 33587 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (2399, 1)]) (.cons p2 (.cons p7 (.cons p2399 .nil))) (by decide +kernel)
private theorem p11688277 : Nat.Prime 11688277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (33587, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p33587 .nil)))) (by decide +kernel)
private theorem p5025959111 : Nat.Prime 5025959111 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (43, 1), (11688277, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p11688277 .nil)))) (by decide +kernel)
private theorem p5025959357 : Nat.Prime 5025959357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (23, 1), (389, 1), (751, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p23 (.cons p389 (.cons p751 .nil)))))) (by decide +kernel)
private theorem row17722 : Covered 17722 17723 :=
  one (certified_pair (j:=17722) (d:=123) p5025959111 p5025959357 (by decide +kernel))
private theorem p28393 : Nat.Prime 28393 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5026526363 : Nat.Prime 5026526363 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (619, 1), (28393, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p619 (.cons p28393 .nil))))) (by decide +kernel)
private theorem p5026526441 : Nat.Prime 5026526441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 2), (613, 1), (1213, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p613 (.cons p1213 .nil))))) (by decide +kernel)
private theorem row17723 : Covered 17723 17724 :=
  one (certified_pair (j:=17723) (d:=39) p5026526363 p5026526441 (by decide +kernel))
private theorem p5659 : Nat.Prime 5659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p418924453 : Nat.Prime 418924453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (199, 1), (5659, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p199 (.cons p5659 .nil))))) (by decide +kernel)
private theorem p5027093437 : Nat.Prime 5027093437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (418924453, 1)]) (.cons p2 (.cons p3 (.cons p418924453 .nil))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p1825379 : Nat.Prime 1825379 :=
  certified_prime (a:=2) (f:=[(2, 1), (383, 1), (2383, 1)]) (.cons p2 (.cons p383 (.cons p2383 .nil))) (by decide +kernel)
private theorem p5027093767 : Nat.Prime 5027093767 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (17, 1), (1825379, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1825379 .nil)))) (by decide +kernel)
private theorem row17724 : Covered 17724 17725 :=
  one (certified_pair (j:=17724) (d:=165) p5027093437 p5027093767 (by decide +kernel))
private theorem p632251 : Nat.Prime 632251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 3), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p89779643 : Nat.Prime 89779643 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (632251, 1)]) (.cons p2 (.cons p71 (.cons p632251 .nil))) (by decide +kernel)
private theorem p5027660009 : Nat.Prime 5027660009 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (7, 1), (89779643, 1)]) (.cons p2 (.cons p7 (.cons p89779643 .nil))) (by decide +kernel)
private theorem p5147 : Nat.Prime 5147 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p31 (.cons p83 .nil))) (by decide +kernel)
private theorem p81401 : Nat.Prime 81401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (11, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p488407 : Nat.Prime 488407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (81401, 1)]) (.cons p2 (.cons p3 (.cons p81401 .nil))) (by decide +kernel)
private theorem p5027661659 : Nat.Prime 5027661659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5147, 1), (488407, 1)]) (.cons p2 (.cons p5147 (.cons p488407 .nil))) (by decide +kernel)
private theorem row17725 : Covered 17725 17726 :=
  one (certified_pair (j:=17725) (d:=825) p5027660009 p5027661659 (by decide +kernel))
private theorem p62852851 : Nat.Prime 62852851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (197, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 (.cons p709 .nil))))) (by decide +kernel)
private theorem p2514114041 : Nat.Prime 2514114041 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (62852851, 1)]) (.cons p2 (.cons p5 (.cons p62852851 .nil))) (by decide +kernel)
private theorem p5028228083 : Nat.Prime 5028228083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2514114041, 1)]) (.cons p2 (.cons p2514114041 .nil)) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p5028228113 : Nat.Prime 5028228113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (229, 1), (1063, 1), (1291, 1)]) (.cons p2 (.cons p229 (.cons p1063 (.cons p1291 .nil)))) (by decide +kernel)
private theorem row17726 : Covered 17726 17727 :=
  one (certified_pair (j:=17726) (d:=15) p5028228083 p5028228113 (by decide +kernel))
private theorem p78653 : Nat.Prime 78653 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (53, 2)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p157307 : Nat.Prime 157307 :=
  certified_prime (a:=2) (f:=[(2, 1), (78653, 1)]) (.cons p2 (.cons p78653 .nil)) (by decide +kernel)
private theorem p1258457 : Nat.Prime 1258457 :=
  certified_prime (a:=3) (f:=[(2, 3), (157307, 1)]) (.cons p2 (.cons p157307 .nil)) (by decide +kernel)
private theorem p93125819 : Nat.Prime 93125819 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (1258457, 1)]) (.cons p2 (.cons p37 (.cons p1258457 .nil))) (by decide +kernel)
private theorem p5028794227 : Nat.Prime 5028794227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (93125819, 1)]) (.cons p2 (.cons p3 (.cons p93125819 .nil))) (by decide +kernel)
private theorem p5028796561 : Nat.Prime 5028796561 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (59, 1), (131, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p131 (.cons p2711 .nil)))))) (by decide +kernel)
private theorem row17727 : Covered 17727 17728 :=
  one (certified_pair (j:=17727) (d:=1167) p5028794227 p5028796561 (by decide +kernel))
private theorem p424777 : Nat.Prime 424777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1609 .nil)))) (by decide +kernel)
private theorem p1699109 : Nat.Prime 1699109 :=
  certified_prime (a:=2) (f:=[(2, 2), (424777, 1)]) (.cons p2 (.cons p424777 .nil)) (by decide +kernel)
private theorem p5029362641 : Nat.Prime 5029362641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (1699109, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1699109 .nil)))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p66791 : Nat.Prime 66791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6679, 1)]) (.cons p2 (.cons p5 (.cons p6679 .nil))) (by decide +kernel)
private theorem p10018651 : Nat.Prime 10018651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (66791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p66791 .nil)))) (by decide +kernel)
private theorem p5029362803 : Nat.Prime 5029362803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (251, 1), (10018651, 1)]) (.cons p2 (.cons p251 (.cons p10018651 .nil))) (by decide +kernel)
private theorem row17728 : Covered 17728 17729 :=
  one (certified_pair (j:=17728) (d:=81) p5029362641 p5029362803 (by decide +kernel))
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p5029930001 : Nat.Prime 5029930001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 4), (79, 1), (6367, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p6367 .nil)))) (by decide +kernel)
private theorem p1462189 : Nat.Prime 1462189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p103 .nil))))) (by decide +kernel)
private theorem p2514965081 : Nat.Prime 2514965081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1), (1462189, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1462189 .nil)))) (by decide +kernel)
private theorem p5029930163 : Nat.Prime 5029930163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2514965081, 1)]) (.cons p2 (.cons p2514965081 .nil)) (by decide +kernel)
private theorem row17729 : Covered 17729 17730 :=
  one (certified_pair (j:=17729) (d:=81) p5029930001 p5029930163 (by decide +kernel))
private theorem p203351 : Nat.Prime 203351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (83, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p5030497039 : Nat.Prime 5030497039 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (31, 1), (203351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p31 (.cons p203351 .nil)))))) (by decide +kernel)
private theorem p724021 : Nat.Prime 724021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1097 .nil))))) (by decide +kernel)
private theorem p5030497909 : Nat.Prime 5030497909 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (193, 1), (724021, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p724021 .nil)))) (by decide +kernel)
private theorem row17730 : Covered 17730 17731 :=
  one (certified_pair (j:=17730) (d:=435) p5030497039 p5030497909 (by decide +kernel))
private theorem p33099109 : Nat.Prime 33099109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (181, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 (.cons p311 .nil))))) (by decide +kernel)
private theorem p132396437 : Nat.Prime 132396437 :=
  certified_prime (a:=2) (f:=[(2, 2), (33099109, 1)]) (.cons p2 (.cons p33099109 .nil)) (by decide +kernel)
private theorem p5031064607 : Nat.Prime 5031064607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (132396437, 1)]) (.cons p2 (.cons p19 (.cons p132396437 .nil))) (by decide +kernel)
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p1625021 : Nat.Prime 1625021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (2621, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p2621 .nil)))) (by decide +kernel)
private theorem p29250379 : Nat.Prime 29250379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1625021, 1)]) (.cons p2 (.cons p3 (.cons p1625021 .nil))) (by decide +kernel)
private theorem p5031065189 : Nat.Prime 5031065189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 1), (29250379, 1)]) (.cons p2 (.cons p43 (.cons p29250379 .nil))) (by decide +kernel)
private theorem row17731 : Covered 17731 17732 :=
  one (certified_pair (j:=17731) (d:=291) p5031064607 p5031065189 (by decide +kernel))
private theorem p4242523 : Nat.Prime 4242523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (541, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p541 (.cons p1307 .nil)))) (by decide +kernel)
private theorem p5031632279 : Nat.Prime 5031632279 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (593, 1), (4242523, 1)]) (.cons p2 (.cons p593 (.cons p4242523 .nil))) (by decide +kernel)
private theorem p5031632429 : Nat.Prime 5031632429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (137, 1), (1171, 1), (7841, 1)]) (.cons p2 (.cons p137 (.cons p1171 (.cons p7841 .nil)))) (by decide +kernel)
private theorem row17732 : Covered 17732 17733 :=
  one (certified_pair (j:=17732) (d:=75) p5031632279 p5031632429 (by decide +kernel))
private theorem p92317 : Nat.Prime 92317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5032199671 : Nat.Prime 5032199671 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (79, 1), (92317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p79 (.cons p92317 .nil)))))) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p88883 : Nat.Prime 88883 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2339, 1)]) (.cons p2 (.cons p19 (.cons p2339 .nil))) (by decide +kernel)
private theorem p59907143 : Nat.Prime 59907143 :=
  certified_prime (a:=5) (f:=[(2, 1), (337, 1), (88883, 1)]) (.cons p2 (.cons p337 (.cons p88883 .nil))) (by decide +kernel)
private theorem p5032200013 : Nat.Prime 5032200013 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (59907143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59907143 .nil)))) (by decide +kernel)
private theorem row17733 : Covered 17733 17734 :=
  one (certified_pair (j:=17733) (d:=171) p5032199671 p5032200013 (by decide +kernel))
private theorem p54413 : Nat.Prime 54413 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (223, 1)]) (.cons p2 (.cons p61 (.cons p223 .nil))) (by decide +kernel)
private theorem p5032767197 : Nat.Prime 5032767197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (1217, 1), (54413, 1)]) (.cons p2 (.cons p19 (.cons p1217 (.cons p54413 .nil)))) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1258191881 : Nat.Prime 1258191881 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 2), (47, 1), (5531, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 (.cons p5531 .nil))))) (by decide +kernel)
private theorem p2516383763 : Nat.Prime 2516383763 :=
  certified_prime (a:=2) (f:=[(2, 1), (1258191881, 1)]) (.cons p2 (.cons p1258191881 .nil)) (by decide +kernel)
private theorem p5032767527 : Nat.Prime 5032767527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2516383763, 1)]) (.cons p2 (.cons p2516383763 .nil)) (by decide +kernel)
private theorem row17734 : Covered 17734 17735 :=
  one (certified_pair (j:=17734) (d:=165) p5032767197 p5032767527 (by decide +kernel))
private theorem p21851 : Nat.Prime 21851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p28793 : Nat.Prime 28793 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (61, 1)]) (.cons p2 (.cons p59 (.cons p61 .nil))) (by decide +kernel)
private theorem p57587 : Nat.Prime 57587 :=
  certified_prime (a:=2) (f:=[(2, 1), (28793, 1)]) (.cons p2 (.cons p28793 .nil)) (by decide +kernel)
private theorem p5033334149 : Nat.Prime 5033334149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (21851, 1), (57587, 1)]) (.cons p2 (.cons p21851 (.cons p57587 .nil))) (by decide +kernel)
private theorem p478727 : Nat.Prime 478727 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (4057, 1)]) (.cons p2 (.cons p59 (.cons p4057 .nil))) (by decide +kernel)
private theorem p5033335679 : Nat.Prime 5033335679 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (751, 1), (478727, 1)]) (.cons p2 (.cons p7 (.cons p751 (.cons p478727 .nil)))) (by decide +kernel)
private theorem row17735 : Covered 17735 17736 :=
  one (certified_pair (j:=17735) (d:=765) p5033334149 p5033335679 (by decide +kernel))
private theorem p36541 : Nat.Prime 36541 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p365411 : Nat.Prime 365411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (36541, 1)]) (.cons p2 (.cons p5 (.cons p36541 .nil))) (by decide +kernel)
private theorem p20463017 : Nat.Prime 20463017 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (365411, 1)]) (.cons p2 (.cons p7 (.cons p365411 .nil))) (by decide +kernel)
private theorem p5033902183 : Nat.Prime 5033902183 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (20463017, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p20463017 .nil)))) (by decide +kernel)
private theorem p16883 : Nat.Prime 16883 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (367, 1)]) (.cons p2 (.cons p23 (.cons p367 .nil))) (by decide +kernel)
private theorem p24847 : Nat.Prime 24847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p101 .nil)))) (by decide +kernel)
private theorem p5033902813 : Nat.Prime 5033902813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (16883, 1), (24847, 1)]) (.cons p2 (.cons p3 (.cons p16883 (.cons p24847 .nil)))) (by decide +kernel)
private theorem row17736 : Covered 17736 17737 :=
  one (certified_pair (j:=17736) (d:=315) p5033902183 p5033902813 (by decide +kernel))
private theorem p14221 : Nat.Prime 14221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p654167 : Nat.Prime 654167 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (14221, 1)]) (.cons p2 (.cons p23 (.cons p14221 .nil))) (by decide +kernel)
private theorem p48408359 : Nat.Prime 48408359 :=
  certified_prime (a:=19) (f:=[(2, 1), (37, 1), (654167, 1)]) (.cons p2 (.cons p37 (.cons p654167 .nil))) (by decide +kernel)
private theorem p5034469337 : Nat.Prime 5034469337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (48408359, 1)]) (.cons p2 (.cons p13 (.cons p48408359 .nil))) (by decide +kernel)
private theorem p21019 : Nat.Prime 21019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p113 .nil)))) (by decide +kernel)
private theorem p503447089 : Nat.Prime 503447089 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (499, 1), (21019, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p21019 .nil)))) (by decide +kernel)
private theorem p5034470891 : Nat.Prime 5034470891 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (503447089, 1)]) (.cons p2 (.cons p5 (.cons p503447089 .nil))) (by decide +kernel)
private theorem row17737 : Covered 17737 17738 :=
  one (certified_pair (j:=17737) (d:=777) p5034469337 p5034470891 (by decide +kernel))
private theorem p1399399 : Nat.Prime 1399399 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p233 .nil)))))) (by decide +kernel)
private theorem p5035037603 : Nat.Prime 5035037603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (257, 1), (1399399, 1)]) (.cons p2 (.cons p7 (.cons p257 (.cons p1399399 .nil)))) (by decide +kernel)
private theorem p2860817 : Nat.Prime 2860817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (41, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p89 .nil)))) (by decide +kernel)
private theorem p5035037921 : Nat.Prime 5035037921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (2860817, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2860817 .nil)))) (by decide +kernel)
private theorem row17738 : Covered 17738 17739 :=
  one (certified_pair (j:=17738) (d:=159) p5035037603 p5035037921 (by decide +kernel))
private theorem p634367 : Nat.Prime 634367 :=
  certified_prime (a:=5) (f:=[(2, 1), (419, 1), (757, 1)]) (.cons p2 (.cons p419 (.cons p757 .nil))) (by decide +kernel)
private theorem p5035605247 : Nat.Prime 5035605247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 4), (7, 2), (634367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p634367 .nil)))) (by decide +kernel)
private theorem p50461 : Nat.Prime 50461 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3330427 : Nat.Prime 3330427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (50461, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p50461 .nil)))) (by decide +kernel)
private theorem p419633803 : Nat.Prime 419633803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (3330427, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3330427 .nil)))) (by decide +kernel)
private theorem p5035605637 : Nat.Prime 5035605637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (419633803, 1)]) (.cons p2 (.cons p3 (.cons p419633803 .nil))) (by decide +kernel)
private theorem row17739 : Covered 17739 17740 :=
  one (certified_pair (j:=17739) (d:=195) p5035605247 p5035605637 (by decide +kernel))
private theorem p6379 : Nat.Prime 6379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p178613 : Nat.Prime 178613 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (6379, 1)]) (.cons p2 (.cons p7 (.cons p6379 .nil))) (by decide +kernel)
private theorem p5036172149 : Nat.Prime 5036172149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (53, 1), (178613, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p53 (.cons p178613 .nil))))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p3571 : Nat.Prime 3571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p5036174159 : Nat.Prime 5036174159 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (463, 1), (1523, 1), (3571, 1)]) (.cons p2 (.cons p463 (.cons p1523 (.cons p3571 .nil)))) (by decide +kernel)
private theorem row17740 : Covered 17740 17741 :=
  one (certified_pair (j:=17740) (d:=1005) p5036172149 p5036174159 (by decide +kernel))
private theorem p61007 : Nat.Prime 61007 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (47, 1), (59, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1830211 : Nat.Prime 1830211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (61007, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61007 .nil)))) (by decide +kernel)
private theorem p5036740673 : Nat.Prime 5036740673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (43, 1), (1830211, 1)]) (.cons p2 (.cons p43 (.cons p1830211 .nil))) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p18935117 : Nat.Prime 18935117 :=
  certified_prime (a:=2) (f:=[(2, 2), (1741, 1), (2719, 1)]) (.cons p2 (.cons p1741 (.cons p2719 .nil))) (by decide +kernel)
private theorem p5036741123 : Nat.Prime 5036741123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (18935117, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p18935117 .nil)))) (by decide +kernel)
private theorem row17741 : Covered 17741 17742 :=
  one (certified_pair (j:=17741) (d:=225) p5036740673 p5036741123 (by decide +kernel))
private theorem p23747 : Nat.Prime 23747 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (383, 1)]) (.cons p2 (.cons p31 (.cons p383 .nil))) (by decide +kernel)
private theorem p5037308629 : Nat.Prime 5037308629 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (1607, 1), (23747, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1607 (.cons p23747 .nil))))) (by decide +kernel)
private theorem p5037308719 : Nat.Prime 5037308719 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (1439, 1), (44879, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1439 (.cons p44879 .nil))))) (by decide +kernel)
private theorem row17742 : Covered 17742 17743 :=
  one (certified_pair (j:=17742) (d:=45) p5037308629 p5037308719 (by decide +kernel))
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p56443 : Nat.Prime 56443 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p409 .nil)))) (by decide +kernel)
private theorem p1259469103 : Nat.Prime 1259469103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3719, 1), (56443, 1)]) (.cons p2 (.cons p3 (.cons p3719 (.cons p56443 .nil)))) (by decide +kernel)
private theorem p5037876413 : Nat.Prime 5037876413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1259469103, 1)]) (.cons p2 (.cons p1259469103 .nil)) (by decide +kernel)
private theorem p14393933 : Nat.Prime 14393933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (439, 1), (1171, 1)]) (.cons p2 (.cons p7 (.cons p439 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p5037876551 : Nat.Prime 5037876551 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (14393933, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p14393933 .nil)))) (by decide +kernel)
private theorem row17743 : Covered 17743 17744 :=
  one (certified_pair (j:=17743) (d:=69) p5037876413 p5037876551 (by decide +kernel))
private theorem p3089 : Nat.Prime 3089 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p6159467 : Nat.Prime 6159467 :=
  certified_prime (a:=2) (f:=[(2, 1), (997, 1), (3089, 1)]) (.cons p2 (.cons p997 (.cons p3089 .nil))) (by decide +kernel)
private theorem p5038444007 : Nat.Prime 5038444007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (409, 1), (6159467, 1)]) (.cons p2 (.cons p409 (.cons p6159467 .nil))) (by decide +kernel)
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p30643 : Nat.Prime 30643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5107, 1)]) (.cons p2 (.cons p3 (.cons p5107 .nil))) (by decide +kernel)
private theorem p1259611159 : Nat.Prime 1259611159 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (31, 1), (30643, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p31 (.cons p30643 .nil)))))) (by decide +kernel)
private theorem p5038444637 : Nat.Prime 5038444637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1259611159, 1)]) (.cons p2 (.cons p1259611159 .nil)) (by decide +kernel)
private theorem row17744 : Covered 17744 17745 :=
  one (certified_pair (j:=17744) (d:=315) p5038444007 p5038444637 (by decide +kernel))
private theorem p8741 : Nat.Prime 8741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p839835281 : Nat.Prime 839835281 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1201, 1), (8741, 1)]) (.cons p2 (.cons p5 (.cons p1201 (.cons p8741 .nil)))) (by decide +kernel)
private theorem p5039011687 : Nat.Prime 5039011687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (839835281, 1)]) (.cons p2 (.cons p3 (.cons p839835281 .nil))) (by decide +kernel)
private theorem p6221 : Nat.Prime 6221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p1866301 : Nat.Prime 1866301 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (6221, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6221 .nil)))) (by decide +kernel)
private theorem p5039012701 : Nat.Prime 5039012701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 2), (1866301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1866301 .nil)))) (by decide +kernel)
private theorem row17745 : Covered 17745 17746 :=
  one (certified_pair (j:=17745) (d:=507) p5039011687 p5039012701 (by decide +kernel))
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p254627 : Nat.Prime 254627 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (7489, 1)]) (.cons p2 (.cons p17 (.cons p7489 .nil))) (by decide +kernel)
private theorem p2037017 : Nat.Prime 2037017 :=
  certified_prime (a:=3) (f:=[(2, 3), (254627, 1)]) (.cons p2 (.cons p254627 .nil)) (by decide +kernel)
private theorem p5039580059 : Nat.Prime 5039580059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1237, 1), (2037017, 1)]) (.cons p2 (.cons p1237 (.cons p2037017 .nil))) (by decide +kernel)
private theorem p234007 : Nat.Prime 234007 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (43, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p907 .nil)))) (by decide +kernel)
private theorem p936029 : Nat.Prime 936029 :=
  certified_prime (a:=2) (f:=[(2, 2), (234007, 1)]) (.cons p2 (.cons p234007 .nil)) (by decide +kernel)
private theorem p5039580137 : Nat.Prime 5039580137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (673, 1), (936029, 1)]) (.cons p2 (.cons p673 (.cons p936029 .nil))) (by decide +kernel)
private theorem row17746 : Covered 17746 17747 :=
  one (certified_pair (j:=17746) (d:=39) p5039580059 p5039580137 (by decide +kernel))
private theorem p180005281 : Nat.Prime 180005281 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (13, 2), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p317 .nil)))))) (by decide +kernel)
private theorem p5040147869 : Nat.Prime 5040147869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (180005281, 1)]) (.cons p2 (.cons p7 (.cons p180005281 .nil))) (by decide +kernel)
private theorem p143243 : Nat.Prime 143243 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (383, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p383 .nil)))) (by decide +kernel)
private theorem p5040148199 : Nat.Prime 5040148199 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (73, 1), (241, 1), (143243, 1)]) (.cons p2 (.cons p73 (.cons p241 (.cons p143243 .nil)))) (by decide +kernel)
private theorem row17747 : Covered 17747 17748 :=
  one (certified_pair (j:=17747) (d:=165) p5040147869 p5040148199 (by decide +kernel))
private theorem p1339903 : Nat.Prime 1339903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 6), (919, 1)]) (.cons p2 (.cons p3 (.cons p919 .nil))) (by decide +kernel)
private theorem p5040715087 : Nat.Prime 5040715087 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (19, 1), (1339903, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p1339903 .nil))))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8287 : Nat.Prime 8287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p5040716917 : Nat.Prime 5040716917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (173, 1), (293, 1), (8287, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p293 (.cons p8287 .nil))))) (by decide +kernel)
private theorem row17748 : Covered 17748 17749 :=
  one (certified_pair (j:=17748) (d:=915) p5040715087 p5040716917 (by decide +kernel))
private theorem p5041283531 : Nat.Prime 5041283531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (137, 1), (233, 1), (929, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p137 (.cons p233 (.cons p929 .nil)))))) (by decide +kernel)
private theorem p17749 : Nat.Prime 17749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p11252867 : Nat.Prime 11252867 :=
  certified_prime (a:=2) (f:=[(2, 1), (317, 1), (17749, 1)]) (.cons p2 (.cons p317 (.cons p17749 .nil))) (by decide +kernel)
private theorem p90022937 : Nat.Prime 90022937 :=
  certified_prime (a:=3) (f:=[(2, 3), (11252867, 1)]) (.cons p2 (.cons p11252867 .nil)) (by decide +kernel)
private theorem p5041284473 : Nat.Prime 5041284473 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (90022937, 1)]) (.cons p2 (.cons p7 (.cons p90022937 .nil))) (by decide +kernel)
private theorem row17749 : Covered 17749 17750 :=
  one (certified_pair (j:=17749) (d:=471) p5041283531 p5041284473 (by decide +kernel))
private theorem p504185203 : Nat.Prime 504185203 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (131, 1), (263, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p263 (.cons p271 .nil))))) (by decide +kernel)
private theorem p5041852031 : Nat.Prime 5041852031 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (504185203, 1)]) (.cons p2 (.cons p5 (.cons p504185203 .nil))) (by decide +kernel)
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p5041852037 : Nat.Prime 5041852037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 2), (2731, 2)]) (.cons p2 (.cons p13 (.cons p2731 .nil))) (by decide +kernel)
private theorem row17750 : Covered 17750 17751 :=
  one (certified_pair (j:=17750) (d:=3) p5041852031 p5041852037 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p5042419777 : Nat.Prime 5042419777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 4), (17, 1), (29, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p1973 .nil))))) (by decide +kernel)
private theorem p409753 : Nat.Prime 409753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p5042420419 : Nat.Prime 5042420419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (293, 1), (409753, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p293 (.cons p409753 .nil))))) (by decide +kernel)
private theorem row17751 : Covered 17751 17752 :=
  one (certified_pair (j:=17751) (d:=321) p5042419777 p5042420419 (by decide +kernel))
private theorem p42701 : Nat.Prime 42701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p5042988101 : Nat.Prime 5042988101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (1181, 1), (42701, 1)]) (.cons p2 (.cons p5 (.cons p1181 (.cons p42701 .nil)))) (by decide +kernel)
private theorem p292381 : Nat.Prime 292381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p443 .nil))))) (by decide +kernel)
private theorem p6432383 : Nat.Prime 6432383 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (292381, 1)]) (.cons p2 (.cons p11 (.cons p292381 .nil))) (by decide +kernel)
private theorem p360213449 : Nat.Prime 360213449 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (6432383, 1)]) (.cons p2 (.cons p7 (.cons p6432383 .nil))) (by decide +kernel)
private theorem p5042988287 : Nat.Prime 5042988287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (360213449, 1)]) (.cons p2 (.cons p7 (.cons p360213449 .nil))) (by decide +kernel)
private theorem row17752 : Covered 17752 17753 :=
  one (certified_pair (j:=17752) (d:=93) p5042988101 p5042988287 (by decide +kernel))
private theorem p63617 : Nat.Prime 63617 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p5043555761 : Nat.Prime 5043555761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (991, 1), (63617, 1)]) (.cons p2 (.cons p5 (.cons p991 (.cons p63617 .nil)))) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p11437 : Nat.Prime 11437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p953 .nil))) (by decide +kernel)
private theorem p5043556883 : Nat.Prime 5043556883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (2423, 1), (11437, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2423 (.cons p11437 .nil))))) (by decide +kernel)
private theorem row17753 : Covered 17753 17754 :=
  one (certified_pair (j:=17753) (d:=561) p5043555761 p5043556883 (by decide +kernel))
private theorem p35323 : Nat.Prime 35323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5044124401 : Nat.Prime 5044124401 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 4), (3, 1), (5, 2), (7, 1), (17, 1), (35323, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p35323 .nil)))))) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p5044124563 : Nat.Prime 5044124563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (2087, 1), (5099, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p2087 (.cons p5099 .nil))))) (by decide +kernel)
private theorem row17754 : Covered 17754 17755 :=
  one (certified_pair (j:=17754) (d:=81) p5044124401 p5044124563 (by decide +kernel))
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p129757 : Nat.Prime 129757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p983 .nil)))) (by decide +kernel)
private theorem p5044692647 : Nat.Prime 5044692647 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (2777, 1), (129757, 1)]) (.cons p2 (.cons p7 (.cons p2777 (.cons p129757 .nil)))) (by decide +kernel)
private theorem p17851 : Nat.Prime 17851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p50446927 : Nat.Prime 50446927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (157, 1), (17851, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p17851 .nil)))) (by decide +kernel)
private theorem p5044692701 : Nat.Prime 5044692701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (50446927, 1)]) (.cons p2 (.cons p5 (.cons p50446927 .nil))) (by decide +kernel)
private theorem row17755 : Covered 17755 17756 :=
  one (certified_pair (j:=17755) (d:=27) p5044692647 p5044692701 (by decide +kernel))
private theorem p9421 : Nat.Prime 9421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p56527 : Nat.Prime 56527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9421, 1)]) (.cons p2 (.cons p3 (.cons p9421 .nil))) (by decide +kernel)
private theorem p5045260859 : Nat.Prime 5045260859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (4057, 1), (56527, 1)]) (.cons p2 (.cons p11 (.cons p4057 (.cons p56527 .nil)))) (by decide +kernel)
private theorem p1239013 : Nat.Prime 1239013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (127, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p271 .nil)))) (by decide +kernel)
private theorem p5045260937 : Nat.Prime 5045260937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (509, 1), (1239013, 1)]) (.cons p2 (.cons p509 (.cons p1239013 .nil))) (by decide +kernel)
private theorem row17756 : Covered 17756 17757 :=
  one (certified_pair (j:=17756) (d:=39) p5045260859 p5045260937 (by decide +kernel))
private theorem p41023 : Nat.Prime 41023 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (43, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p53 .nil)))) (by decide +kernel)
private theorem p5045829001 : Nat.Prime 5045829001 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 3), (41, 1), (41023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p41023 .nil))))) (by decide +kernel)
private theorem p41017 : Nat.Prime 41017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p1709 .nil))) (by decide +kernel)
private theorem p5045829307 : Nat.Prime 5045829307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (101, 1), (41017, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p101 (.cons p41017 .nil)))))) (by decide +kernel)
private theorem row17757 : Covered 17757 17758 :=
  one (certified_pair (j:=17757) (d:=153) p5045829001 p5045829307 (by decide +kernel))
private theorem p11981 : Nat.Prime 11981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p599 .nil))) (by decide +kernel)
private theorem p504639721 : Nat.Prime 504639721 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 4), (5, 1), (13, 1), (11981, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p11981 .nil))))) (by decide +kernel)
private theorem p5046397211 : Nat.Prime 5046397211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (504639721, 1)]) (.cons p2 (.cons p5 (.cons p504639721 .nil))) (by decide +kernel)
private theorem p630799709 : Nat.Prime 630799709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (521, 1), (3931, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p521 (.cons p3931 .nil))))) (by decide +kernel)
private theorem p5046397673 : Nat.Prime 5046397673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (630799709, 1)]) (.cons p2 (.cons p630799709 .nil)) (by decide +kernel)
private theorem row17758 : Covered 17758 17759 :=
  one (certified_pair (j:=17758) (d:=231) p5046397211 p5046397673 (by decide +kernel))
private theorem p86111 : Nat.Prime 86111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (79, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p109 .nil)))) (by decide +kernel)
private theorem p5046965711 : Nat.Prime 5046965711 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (5861, 1), (86111, 1)]) (.cons p2 (.cons p5 (.cons p5861 (.cons p86111 .nil)))) (by decide +kernel)
private theorem p180248779 : Nat.Prime 180248779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (61, 1), (167, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p167 (.cons p983 .nil))))) (by decide +kernel)
private theorem p5046965813 : Nat.Prime 5046965813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (180248779, 1)]) (.cons p2 (.cons p7 (.cons p180248779 .nil))) (by decide +kernel)
private theorem row17759 : Covered 17759 17760 :=
  one (certified_pair (j:=17759) (d:=51) p5046965711 p5046965813 (by decide +kernel))
private theorem p392011 : Nat.Prime 392011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (73, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p179 .nil))))) (by decide +kernel)
private theorem p22736639 : Nat.Prime 22736639 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (392011, 1)]) (.cons p2 (.cons p29 (.cons p392011 .nil))) (by decide +kernel)
private theorem p5047533859 : Nat.Prime 5047533859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (22736639, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p22736639 .nil)))) (by decide +kernel)
private theorem p762007 : Nat.Prime 762007 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (18143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p18143 .nil)))) (by decide +kernel)
private theorem p5047534369 : Nat.Prime 5047534369 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 5), (3, 2), (23, 1), (762007, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p762007 .nil)))) (by decide +kernel)
private theorem row17760 : Covered 17760 17761 :=
  one (certified_pair (j:=17760) (d:=255) p5047533859 p5047534369 (by decide +kernel))
private theorem p6781 : Nat.Prime 6781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p5048101889 : Nat.Prime 5048101889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 10), (727, 1), (6781, 1)]) (.cons p2 (.cons p727 (.cons p6781 .nil))) (by decide +kernel)
private theorem p102433 : Nat.Prime 102433 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p5048103107 : Nat.Prime 5048103107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (601, 1), (102433, 1)]) (.cons p2 (.cons p41 (.cons p601 (.cons p102433 .nil)))) (by decide +kernel)
private theorem row17761 : Covered 17761 17762 :=
  one (certified_pair (j:=17761) (d:=609) p5048101889 p5048103107 (by decide +kernel))
private theorem p5048670371 : Nat.Prime 5048670371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (127, 1), (379, 1), (617, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p127 (.cons p379 (.cons p617 .nil)))))) (by decide +kernel)
private theorem p17207 : Nat.Prime 17207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1229, 1)]) (.cons p2 (.cons p7 (.cons p1229 .nil))) (by decide +kernel)
private theorem p5048671457 : Nat.Prime 5048671457 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (53, 1), (173, 1), (17207, 1)]) (.cons p2 (.cons p53 (.cons p173 (.cons p17207 .nil)))) (by decide +kernel)
private theorem row17762 : Covered 17762 17763 :=
  one (certified_pair (j:=17762) (d:=543) p5048670371 p5048671457 (by decide +kernel))
private theorem p84153973 : Nat.Prime 84153973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (167, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p167 (.cons p857 .nil))))) (by decide +kernel)
private theorem p841539731 : Nat.Prime 841539731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (84153973, 1)]) (.cons p2 (.cons p5 (.cons p84153973 .nil))) (by decide +kernel)
private theorem p5049238387 : Nat.Prime 5049238387 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (841539731, 1)]) (.cons p2 (.cons p3 (.cons p841539731 .nil))) (by decide +kernel)
private theorem p5009167 : Nat.Prime 5009167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (31, 1), (47, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 (.cons p191 .nil))))) (by decide +kernel)
private theorem p5049240337 : Nat.Prime 5049240337 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 2), (7, 1), (5009167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5009167 .nil)))) (by decide +kernel)
private theorem row17763 : Covered 17763 17764 :=
  one (certified_pair (j:=17763) (d:=975) p5049238387 p5049240337 (by decide +kernel))
private theorem p56957 : Nat.Prime 56957 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (491, 1)]) (.cons p2 (.cons p29 (.cons p491 .nil))) (by decide +kernel)
private theorem p194223371 : Nat.Prime 194223371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (31, 1), (56957, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p56957 .nil))))) (by decide +kernel)
private theorem p5049807647 : Nat.Prime 5049807647 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (13, 1), (194223371, 1)]) (.cons p2 (.cons p13 (.cons p194223371 .nil))) (by decide +kernel)
private theorem p5049808037 : Nat.Prime 5049808037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (127, 1), (313, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p127 (.cons p313 (.cons p349 .nil)))))) (by decide +kernel)
private theorem row17764 : Covered 17764 17765 :=
  one (certified_pair (j:=17764) (d:=195) p5049807647 p5049808037 (by decide +kernel))
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p12883613 : Nat.Prime 12883613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (227, 1), (2027, 1)]) (.cons p2 (.cons p7 (.cons p227 (.cons p2027 .nil)))) (by decide +kernel)
private theorem p5050376297 : Nat.Prime 5050376297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (12883613, 1)]) (.cons p2 (.cons p7 (.cons p12883613 .nil))) (by decide +kernel)
private theorem p9461 : Nat.Prime 9461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p53381 : Nat.Prime 53381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5050376411 : Nat.Prime 5050376411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (9461, 1), (53381, 1)]) (.cons p2 (.cons p5 (.cons p9461 (.cons p53381 .nil)))) (by decide +kernel)
private theorem row17765 : Covered 17765 17766 :=
  one (certified_pair (j:=17765) (d:=57) p5050376297 p5050376411 (by decide +kernel))
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p6599 : Nat.Prime 6599 :=
  certified_prime (a:=13) (f:=[(2, 1), (3299, 1)]) (.cons p2 (.cons p3299 .nil)) (by decide +kernel)
private theorem p448733 : Nat.Prime 448733 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (6599, 1)]) (.cons p2 (.cons p17 (.cons p6599 .nil))) (by decide +kernel)
private theorem p897467 : Nat.Prime 897467 :=
  certified_prime (a:=2) (f:=[(2, 1), (448733, 1)]) (.cons p2 (.cons p448733 .nil)) (by decide +kernel)
private theorem p120260579 : Nat.Prime 120260579 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (897467, 1)]) (.cons p2 (.cons p67 (.cons p897467 .nil))) (by decide +kernel)
private theorem p5050944319 : Nat.Prime 5050944319 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (120260579, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p120260579 .nil)))) (by decide +kernel)
private theorem p149101 : Nat.Prime 149101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p71 .nil))))) (by decide +kernel)
private theorem p5050945477 : Nat.Prime 5050945477 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (941, 1), (149101, 1)]) (.cons p2 (.cons p3 (.cons p941 (.cons p149101 .nil)))) (by decide +kernel)
private theorem row17766 : Covered 17766 17767 :=
  one (certified_pair (j:=17766) (d:=579) p5050944319 p5050945477 (by decide +kernel))
private theorem p5051513471 : Nat.Prime 5051513471 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (47, 1), (331, 1), (1709, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47 (.cons p331 (.cons p1709 .nil)))))) (by decide +kernel)
private theorem p35537 : Nat.Prime 35537 :=
  certified_prime (a:=3) (f:=[(2, 4), (2221, 1)]) (.cons p2 (.cons p2221 .nil)) (by decide +kernel)
private theorem p5051513477 : Nat.Prime 5051513477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (35537, 2)]) (.cons p2 (.cons p35537 .nil)) (by decide +kernel)
private theorem row17767 : Covered 17767 17768 :=
  one (certified_pair (j:=17767) (d:=3) p5051513471 p5051513477 (by decide +kernel))
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p5052080987 : Nat.Prime 5052080987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (463, 1), (1217, 1), (4483, 1)]) (.cons p2 (.cons p463 (.cons p1217 (.cons p4483 .nil)))) (by decide +kernel)
private theorem p45289 : Nat.Prime 45289 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1086937 : Nat.Prime 1086937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (45289, 1)]) (.cons p2 (.cons p3 (.cons p45289 .nil))) (by decide +kernel)
private theorem p5052083177 : Nat.Prime 5052083177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (83, 1), (1086937, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p1086937 .nil)))) (by decide +kernel)
private theorem row17768 : Covered 17768 17769 :=
  one (certified_pair (j:=17768) (d:=1095) p5052080987 p5052083177 (by decide +kernel))
private theorem p76555307 : Nat.Prime 76555307 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (149, 1), (8287, 1)]) (.cons p2 (.cons p31 (.cons p149 (.cons p8287 .nil)))) (by decide +kernel)
private theorem p5052650263 : Nat.Prime 5052650263 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (3, 1), (11, 1), (76555307, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p76555307 .nil)))) (by decide +kernel)
private theorem p13963 : Nat.Prime 13963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p5052651181 : Nat.Prime 5052651181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1), (163, 1), (13963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p163 (.cons p13963 .nil)))))) (by decide +kernel)
private theorem row17769 : Covered 17769 17770 :=
  one (certified_pair (j:=17769) (d:=459) p5052650263 p5052651181 (by decide +kernel))
private theorem p8429 : Nat.Prime 8429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p5053219217 : Nat.Prime 5053219217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (89, 1), (421, 1), (8429, 1)]) (.cons p2 (.cons p89 (.cons p421 (.cons p8429 .nil)))) (by decide +kernel)
private theorem p12907 : Nat.Prime 12907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p5053219571 : Nat.Prime 5053219571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (17, 1), (47, 1), (12907, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p47 (.cons p12907 .nil)))))) (by decide +kernel)
private theorem row17770 : Covered 17770 17771 :=
  one (certified_pair (j:=17770) (d:=177) p5053219217 p5053219571 (by decide +kernel))
private theorem p5053787777 : Nat.Prime 5053787777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (29, 1), (613, 1), (2221, 1)]) (.cons p2 (.cons p29 (.cons p613 (.cons p2221 .nil)))) (by decide +kernel)
private theorem p154333 : Nat.Prime 154333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1429, 1)]) (.cons p2 (.cons p3 (.cons p1429 .nil))) (by decide +kernel)
private theorem p5053788419 : Nat.Prime 5053788419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (2339, 1), (154333, 1)]) (.cons p2 (.cons p7 (.cons p2339 (.cons p154333 .nil)))) (by decide +kernel)
private theorem row17771 : Covered 17771 17772 :=
  one (certified_pair (j:=17771) (d:=321) p5053787777 p5053788419 (by decide +kernel))
private theorem p168478543 : Nat.Prime 168478543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1), (103, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p103 (.cons p439 .nil))))) (by decide +kernel)
private theorem p5054356291 : Nat.Prime 5054356291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (168478543, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p168478543 .nil)))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p52861 : Nat.Prime 52861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p881 .nil)))) (by decide +kernel)
private theorem p5054357377 : Nat.Prime 5054357377 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 7), (3, 2), (83, 1), (52861, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p52861 .nil)))) (by decide +kernel)
private theorem row17772 : Covered 17772 17773 :=
  one (certified_pair (j:=17772) (d:=543) p5054356291 p5054357377 (by decide +kernel))
private theorem p633767 : Nat.Prime 633767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (29, 1), (223, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p223 .nil)))) (by decide +kernel)
private theorem p5054925593 : Nat.Prime 5054925593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (997, 1), (633767, 1)]) (.cons p2 (.cons p997 (.cons p633767 .nil))) (by decide +kernel)
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12967 : Nat.Prime 12967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p5054925611 : Nat.Prime 5054925611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (5569, 1), (12967, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5569 (.cons p12967 .nil))))) (by decide +kernel)
private theorem row17773 : Covered 17773 17774 :=
  one (certified_pair (j:=17773) (d:=9) p5054925593 p5054925611 (by decide +kernel))
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p5055494351 : Nat.Prime 5055494351 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (19, 1), (2281, 1), (2333, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2281 (.cons p2333 .nil))))) (by decide +kernel)
private theorem p93787 : Nat.Prime 93787 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p1263873613 : Nat.Prime 1263873613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1123, 1), (93787, 1)]) (.cons p2 (.cons p3 (.cons p1123 (.cons p93787 .nil)))) (by decide +kernel)
private theorem p5055494453 : Nat.Prime 5055494453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1263873613, 1)]) (.cons p2 (.cons p1263873613 .nil)) (by decide +kernel)
private theorem row17774 : Covered 17774 17775 :=
  one (certified_pair (j:=17774) (d:=51) p5055494351 p5055494453 (by decide +kernel))
private theorem p5056062601 : Nat.Prime 5056062601 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (41, 1), (47, 1), (4373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p47 (.cons p4373 .nil)))))) (by decide +kernel)
private theorem p34297 : Nat.Prime 34297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p1429 .nil))) (by decide +kernel)
private theorem p40127491 : Nat.Prime 40127491 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (34297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p34297 .nil))))) (by decide +kernel)
private theorem p5056063867 : Nat.Prime 5056063867 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (40127491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p40127491 .nil)))) (by decide +kernel)
private theorem row17775 : Covered 17775 17776 :=
  one (certified_pair (j:=17775) (d:=633) p5056062601 p5056063867 (by decide +kernel))
private theorem p10578727 : Nat.Prime 10578727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (181, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p181 (.cons p191 .nil))))) (by decide +kernel)
private theorem p5056631507 : Nat.Prime 5056631507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (239, 1), (10578727, 1)]) (.cons p2 (.cons p239 (.cons p10578727 .nil))) (by decide +kernel)
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p5056632689 : Nat.Prime 5056632689 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (313, 1), (373, 1), (2707, 1)]) (.cons p2 (.cons p313 (.cons p373 (.cons p2707 .nil)))) (by decide +kernel)
private theorem row17776 : Covered 17776 17777 :=
  one (certified_pair (j:=17776) (d:=591) p5056631507 p5056632689 (by decide +kernel))
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p5057200847 : Nat.Prime 5057200847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (47, 1), (769, 1), (1627, 1)]) (.cons p2 (.cons p43 (.cons p47 (.cons p769 (.cons p1627 .nil))))) (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p39877 : Nat.Prime 39877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3323, 1)]) (.cons p2 (.cons p3 (.cons p3323 .nil))) (by decide +kernel)
private theorem p5057201141 : Nat.Prime 5057201141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (373, 1), (39877, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p373 (.cons p39877 .nil))))) (by decide +kernel)
private theorem row17777 : Covered 17777 17778 :=
  one (certified_pair (j:=17777) (d:=147) p5057200847 p5057201141 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p25693 : Nat.Prime 25693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2141, 1)]) (.cons p2 (.cons p3 (.cons p2141 .nil))) (by decide +kernel)
private theorem p5057769823 : Nat.Prime 5057769823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (109, 1), (25693, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p109 (.cons p25693 .nil)))))) (by decide +kernel)
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p17713 : Nat.Prime 17713 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p5057770021 : Nat.Prime 5057770021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (4759, 1), (17713, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4759 (.cons p17713 .nil))))) (by decide +kernel)
private theorem row17778 : Covered 17778 17779 :=
  one (certified_pair (j:=17778) (d:=99) p5057769823 p5057770021 (by decide +kernel))
private theorem p426073 : Nat.Prime 426073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (41, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p433 .nil)))) (by decide +kernel)
private theorem p5058338657 : Nat.Prime 5058338657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (53, 1), (426073, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p426073 .nil)))) (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p77347 : Nat.Prime 77347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4297, 1)]) (.cons p2 (.cons p3 (.cons p4297 .nil))) (by decide +kernel)
private theorem p5058339107 : Nat.Prime 5058339107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (1721, 1), (77347, 1)]) (.cons p2 (.cons p19 (.cons p1721 (.cons p77347 .nil)))) (by decide +kernel)
private theorem row17779 : Covered 17779 17780 :=
  one (certified_pair (j:=17779) (d:=225) p5058338657 p5058339107 (by decide +kernel))
private theorem p9623 : Nat.Prime 9623 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (283, 1)]) (.cons p2 (.cons p17 (.cons p283 .nil))) (by decide +kernel)
private theorem p52571 : Nat.Prime 52571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (751, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p751 .nil)))) (by decide +kernel)
private theorem p5058907331 : Nat.Prime 5058907331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (9623, 1), (52571, 1)]) (.cons p2 (.cons p5 (.cons p9623 (.cons p52571 .nil)))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p5058908417 : Nat.Prime 5058908417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (17, 1), (503, 1), (2311, 1)]) (.cons p2 (.cons p17 (.cons p503 (.cons p2311 .nil)))) (by decide +kernel)
private theorem row17780 : Covered 17780 17781 :=
  one (certified_pair (j:=17780) (d:=543) p5058907331 p5058908417 (by decide +kernel))
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p85297 : Nat.Prime 85297 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p5059476853 : Nat.Prime 5059476853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (4943, 1), (85297, 1)]) (.cons p2 (.cons p3 (.cons p4943 (.cons p85297 .nil)))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p64865089 : Nat.Prime 64865089 :=
  certified_prime (a:=41) (f:=[(2, 6), (3, 2), (19, 1), (5927, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p5927 .nil)))) (by decide +kernel)
private theorem p5059476943 : Nat.Prime 5059476943 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (64865089, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p64865089 .nil)))) (by decide +kernel)
private theorem row17781 : Covered 17781 17782 :=
  one (certified_pair (j:=17781) (d:=45) p5059476853 p5059476943 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p54013 : Nat.Prime 54013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p643 .nil)))) (by decide +kernel)
private theorem p5060045867 : Nat.Prime 5060045867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (1511, 1), (54013, 1)]) (.cons p2 (.cons p31 (.cons p1511 (.cons p54013 .nil)))) (by decide +kernel)
private theorem p18071593 : Nat.Prime 18071593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (11, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p127 .nil))))) (by decide +kernel)
private theorem p5060046041 : Nat.Prime 5060046041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (18071593, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p18071593 .nil)))) (by decide +kernel)
private theorem row17782 : Covered 17782 17783 :=
  one (certified_pair (j:=17782) (d:=87) p5060045867 p5060046041 (by decide +kernel))
private theorem p251197 : Nat.Prime 251197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p173 .nil)))) (by decide +kernel)
private theorem p5060614763 : Nat.Prime 5060614763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (1439, 1), (251197, 1)]) (.cons p2 (.cons p7 (.cons p1439 (.cons p251197 .nil)))) (by decide +kernel)
private theorem p3012271 : Nat.Prime 3012271 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (41, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p41 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p126515383 : Nat.Prime 126515383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (3012271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3012271 .nil)))) (by decide +kernel)
private theorem p5060615321 : Nat.Prime 5060615321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (126515383, 1)]) (.cons p2 (.cons p5 (.cons p126515383 .nil))) (by decide +kernel)
private theorem row17783 : Covered 17783 17784 :=
  one (certified_pair (j:=17783) (d:=279) p5060614763 p5060615321 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p50273 : Nat.Prime 50273 :=
  certified_prime (a:=3) (f:=[(2, 5), (1571, 1)]) (.cons p2 (.cons p1571 .nil)) (by decide +kernel)
private theorem p5061184003 : Nat.Prime 5061184003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (47, 1), (50273, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p47 (.cons p50273 .nil)))))) (by decide +kernel)
private theorem p5061184321 : Nat.Prime 5061184321 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 6), (3, 1), (5, 1), (41, 1), (149, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p149 (.cons p863 .nil)))))) (by decide +kernel)
private theorem row17784 : Covered 17784 17785 :=
  one (certified_pair (j:=17784) (d:=159) p5061184003 p5061184321 (by decide +kernel))
private theorem p7459 : Nat.Prime 7459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 .nil)))) (by decide +kernel)
private theorem p5061751991 : Nat.Prime 5061751991 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (79, 1), (859, 1), (7459, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p859 (.cons p7459 .nil))))) (by decide +kernel)
private theorem p6971 : Nat.Prime 6971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p5061754637 : Nat.Prime 5061754637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (167, 1), (1087, 1), (6971, 1)]) (.cons p2 (.cons p167 (.cons p1087 (.cons p6971 .nil)))) (by decide +kernel)
private theorem row17785 : Covered 17785 17786 :=
  one (certified_pair (j:=17785) (d:=1323) p5061751991 p5061754637 (by decide +kernel))
private theorem p21701 : Nat.Prime 21701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5062322477 : Nat.Prime 5062322477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (2011, 1), (21701, 1)]) (.cons p2 (.cons p29 (.cons p2011 (.cons p21701 .nil)))) (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p230105569 : Nat.Prime 230105569 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (7, 2), (11, 1), (4447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p4447 .nil))))) (by decide +kernel)
private theorem p5062322519 : Nat.Prime 5062322519 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (230105569, 1)]) (.cons p2 (.cons p11 (.cons p230105569 .nil))) (by decide +kernel)
private theorem row17786 : Covered 17786 17787 :=
  one (certified_pair (j:=17786) (d:=21) p5062322477 p5062322519 (by decide +kernel))
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p18523 : Nat.Prime 18523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5062891591 : Nat.Prime 5062891591 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (3037, 1), (18523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3037 (.cons p18523 .nil))))) (by decide +kernel)
private theorem p66463 : Nat.Prime 66463 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p53 .nil))))) (by decide +kernel)
private theorem p797557 : Nat.Prime 797557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (66463, 1)]) (.cons p2 (.cons p3 (.cons p66463 .nil))) (by decide +kernel)
private theorem p5062891837 : Nat.Prime 5062891837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (23, 2), (797557, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p797557 .nil)))) (by decide +kernel)
private theorem row17787 : Covered 17787 17788 :=
  one (certified_pair (j:=17787) (d:=123) p5062891591 p5062891837 (by decide +kernel))
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p5063460887 : Nat.Prime 5063460887 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (41, 1), (853, 1), (6581, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p853 (.cons p6581 .nil))))) (by decide +kernel)
private theorem p30139649 : Nat.Prime 30139649 :=
  certified_prime (a:=6) (f:=[(2, 8), (7, 1), (11, 2), (139, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p139 .nil)))) (by decide +kernel)
private theorem p1265865259 : Nat.Prime 1265865259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (30139649, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p30139649 .nil)))) (by decide +kernel)
private theorem p5063461037 : Nat.Prime 5063461037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1265865259, 1)]) (.cons p2 (.cons p1265865259 .nil)) (by decide +kernel)
private theorem row17788 : Covered 17788 17789 :=
  one (certified_pair (j:=17788) (d:=75) p5063460887 p5063461037 (by decide +kernel))
private theorem p15991 : Nat.Prime 15991 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p97385191 : Nat.Prime 97385191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (15991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p15991 .nil)))))) (by decide +kernel)
private theorem p5064029933 : Nat.Prime 5064029933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (97385191, 1)]) (.cons p2 (.cons p13 (.cons p97385191 .nil))) (by decide +kernel)
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p5064030551 : Nat.Prime 5064030551 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 2), (17, 1), (751, 1), (7933, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p751 (.cons p7933 .nil))))) (by decide +kernel)
private theorem row17789 : Covered 17789 17790 :=
  one (certified_pair (j:=17789) (d:=309) p5064029933 p5064030551 (by decide +kernel))
private theorem p18787 : Nat.Prime 18787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p5064599461 : Nat.Prime 5064599461 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (4493, 1), (18787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4493 (.cons p18787 .nil))))) (by decide +kernel)
private theorem p24133 : Nat.Prime 24133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (2011, 1)]) (.cons p2 (.cons p3 (.cons p2011 .nil))) (by decide +kernel)
private theorem p5064599647 : Nat.Prime 5064599647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (89, 1), (131, 1), (24133, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p131 (.cons p24133 .nil))))) (by decide +kernel)
private theorem row17790 : Covered 17790 17791 :=
  one (certified_pair (j:=17790) (d:=93) p5064599461 p5064599647 (by decide +kernel))
private theorem p13879 : Nat.Prime 13879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p133293917 : Nat.Prime 133293917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 4), (13879, 1)]) (.cons p2 (.cons p7 (.cons p13879 .nil))) (by decide +kernel)
private theorem p5065168847 : Nat.Prime 5065168847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (133293917, 1)]) (.cons p2 (.cons p19 (.cons p133293917 .nil))) (by decide +kernel)
private theorem p17957 : Nat.Prime 17957 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 2)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p2478067 : Nat.Prime 2478067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (17957, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p17957 .nil)))) (by decide +kernel)
private theorem p5065168949 : Nat.Prime 5065168949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (73, 1), (2478067, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p2478067 .nil)))) (by decide +kernel)
private theorem row17791 : Covered 17791 17792 :=
  one (certified_pair (j:=17791) (d:=51) p5065168847 p5065168949 (by decide +kernel))
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p574477 : Nat.Prime 574477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (977, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p977 .nil)))) (by decide +kernel)
private theorem p5065738187 : Nat.Prime 5065738187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4409, 1), (574477, 1)]) (.cons p2 (.cons p4409 (.cons p574477 .nil))) (by decide +kernel)
private theorem p21107243 : Nat.Prime 21107243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (37, 2), (593, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p593 .nil)))) (by decide +kernel)
private theorem p126643459 : Nat.Prime 126643459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (21107243, 1)]) (.cons p2 (.cons p3 (.cons p21107243 .nil))) (by decide +kernel)
private theorem p5065738361 : Nat.Prime 5065738361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (126643459, 1)]) (.cons p2 (.cons p5 (.cons p126643459 .nil))) (by decide +kernel)
private theorem row17792 : Covered 17792 17793 :=
  one (certified_pair (j:=17792) (d:=87) p5065738187 p5065738361 (by decide +kernel))
private theorem p505619 : Nat.Prime 505619 :=
  certified_prime (a:=2) (f:=[(2, 1), (241, 1), (1049, 1)]) (.cons p2 (.cons p241 (.cons p1049 .nil))) (by decide +kernel)
private theorem p1011239 : Nat.Prime 1011239 :=
  certified_prime (a:=11) (f:=[(2, 1), (505619, 1)]) (.cons p2 (.cons p505619 .nil)) (by decide +kernel)
private theorem p5066307391 : Nat.Prime 5066307391 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (167, 1), (1011239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p1011239 .nil))))) (by decide +kernel)
private theorem p5066307973 : Nat.Prime 5066307973 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 7), (11, 1), (17, 1), (19, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 (.cons p163 .nil)))))) (by decide +kernel)
private theorem row17793 : Covered 17793 17794 :=
  one (certified_pair (j:=17793) (d:=291) p5066307391 p5066307973 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p1225067 : Nat.Prime 1225067 :=
  certified_prime (a:=2) (f:=[(2, 1), (211, 1), (2903, 1)]) (.cons p2 (.cons p211 (.cons p2903 .nil))) (by decide +kernel)
private theorem p5066877113 : Nat.Prime 5066877113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (47, 1), (1225067, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p1225067 .nil)))) (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p22129 : Nat.Prime 22129 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p5066877131 : Nat.Prime 5066877131 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (3271, 1), (22129, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3271 (.cons p22129 .nil))))) (by decide +kernel)
private theorem row17794 : Covered 17794 17795 :=
  one (certified_pair (j:=17794) (d:=9) p5066877113 p5066877131 (by decide +kernel))
private theorem p5067446381 : Nat.Prime 5067446381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (307, 1), (479, 1), (1723, 1)]) (.cons p2 (.cons p5 (.cons p307 (.cons p479 (.cons p1723 .nil))))) (by decide +kernel)
private theorem p5067446807 : Nat.Prime 5067446807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (113, 1), (821, 1), (881, 1)]) (.cons p2 (.cons p31 (.cons p113 (.cons p821 (.cons p881 .nil))))) (by decide +kernel)
private theorem row17795 : Covered 17795 17796 :=
  one (certified_pair (j:=17795) (d:=213) p5067446381 p5067446807 (by decide +kernel))
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p7474949 : Nat.Prime 7474949 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1), (3343, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p3343 .nil)))) (by decide +kernel)
private theorem p5068015423 : Nat.Prime 5068015423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (113, 1), (7474949, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p7474949 .nil)))) (by decide +kernel)
private theorem p149711 : Nat.Prime 149711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (1361, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p5068016773 : Nat.Prime 5068016773 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (31, 1), (149711, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 (.cons p149711 .nil)))))) (by decide +kernel)
private theorem row17796 : Covered 17796 17797 :=
  one (certified_pair (j:=17796) (d:=675) p5068015423 p5068016773 (by decide +kernel))
private theorem p5068585061 : Nat.Prime 5068585061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (647, 1), (5087, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p647 (.cons p5087 .nil)))))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p47816851 : Nat.Prime 47816851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (191, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p1669 .nil))))) (by decide +kernel)
private theorem p5068586207 : Nat.Prime 5068586207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (47816851, 1)]) (.cons p2 (.cons p53 (.cons p47816851 .nil))) (by decide +kernel)
private theorem row17797 : Covered 17797 17798 :=
  one (certified_pair (j:=17797) (d:=573) p5068585061 p5068586207 (by decide +kernel))
private theorem p15607 : Nat.Prime 15607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p9052061 : Nat.Prime 9052061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (15607, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p15607 .nil)))) (by decide +kernel)
private theorem p181041221 : Nat.Prime 181041221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (9052061, 1)]) (.cons p2 (.cons p5 (.cons p9052061 .nil))) (by decide +kernel)
private theorem p362082443 : Nat.Prime 362082443 :=
  certified_prime (a:=2) (f:=[(2, 1), (181041221, 1)]) (.cons p2 (.cons p181041221 .nil)) (by decide +kernel)
private theorem p5069154203 : Nat.Prime 5069154203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (362082443, 1)]) (.cons p2 (.cons p7 (.cons p362082443 .nil))) (by decide +kernel)
private theorem p39541 : Nat.Prime 39541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p659 .nil)))) (by decide +kernel)
private theorem p5069156201 : Nat.Prime 5069156201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (641, 1), (39541, 1)]) (.cons p2 (.cons p5 (.cons p641 (.cons p39541 .nil)))) (by decide +kernel)
private theorem row17798 : Covered 17798 17799 :=
  one (certified_pair (j:=17798) (d:=999) p5069154203 p5069156201 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p136879 : Nat.Prime 136879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (3259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3259 .nil)))) (by decide +kernel)
private theorem p5069724403 : Nat.Prime 5069724403 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (6173, 1), (136879, 1)]) (.cons p2 (.cons p3 (.cons p6173 (.cons p136879 .nil)))) (by decide +kernel)
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p5069725201 : Nat.Prime 5069725201 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 4), (5, 2), (37, 1), (4229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p4229 .nil))))) (by decide +kernel)
private theorem row17799 : Covered 17799 17800 :=
  one (certified_pair (j:=17799) (d:=399) p5069724403 p5069725201 (by decide +kernel))
private theorem p7879 : Nat.Prime 7879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p63378677 : Nat.Prime 63378677 :=
  certified_prime (a:=2) (f:=[(2, 2), (2011, 1), (7879, 1)]) (.cons p2 (.cons p2011 (.cons p7879 .nil))) (by decide +kernel)
private theorem p5070294161 : Nat.Prime 5070294161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (63378677, 1)]) (.cons p2 (.cons p5 (.cons p63378677 .nil))) (by decide +kernel)
private theorem p5431 : Nat.Prime 5431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p2535147353 : Nat.Prime 2535147353 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (37, 1), (83, 1), (5431, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p83 (.cons p5431 .nil))))) (by decide +kernel)
private theorem p5070294707 : Nat.Prime 5070294707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2535147353, 1)]) (.cons p2 (.cons p2535147353 .nil)) (by decide +kernel)
private theorem row17800 : Covered 17800 17801 :=
  one (certified_pair (j:=17800) (d:=273) p5070294161 p5070294707 (by decide +kernel))
private theorem p5070864017 : Nat.Prime 5070864017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (227, 1), (1151, 1), (1213, 1)]) (.cons p2 (.cons p227 (.cons p1151 (.cons p1213 .nil)))) (by decide +kernel)
private theorem p5070864179 : Nat.Prime 5070864179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (89, 1), (107, 1), (443, 1), (601, 1)]) (.cons p2 (.cons p89 (.cons p107 (.cons p443 (.cons p601 .nil))))) (by decide +kernel)
private theorem row17801 : Covered 17801 17802 :=
  one (certified_pair (j:=17801) (d:=81) p5070864017 p5070864179 (by decide +kernel))
private theorem p3189581 : Nat.Prime 3189581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (101, 1), (1579, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p1579 .nil)))) (by decide +kernel)
private theorem p5071433791 : Nat.Prime 5071433791 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (3189581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p3189581 .nil))))) (by decide +kernel)
private theorem p5071433797 : Nat.Prime 5071433797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11, 2), (13, 2), (83, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p83 .nil))))) (by decide +kernel)
private theorem row17802 : Covered 17802 17803 :=
  one (certified_pair (j:=17802) (d:=3) p5071433791 p5071433797 (by decide +kernel))
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p101440067 : Nat.Prime 101440067 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (107, 1), (5209, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p107 (.cons p5209 .nil))))) (by decide +kernel)
private theorem p5072003351 : Nat.Prime 5072003351 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (101440067, 1)]) (.cons p2 (.cons p5 (.cons p101440067 .nil))) (by decide +kernel)
private theorem p1153777 : Nat.Prime 1153777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (43, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5072003693 : Nat.Prime 5072003693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (157, 1), (1153777, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p1153777 .nil)))) (by decide +kernel)
private theorem row17803 : Covered 17803 17804 :=
  one (certified_pair (j:=17803) (d:=171) p5072003351 p5072003693 (by decide +kernel))
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p37811 : Nat.Prime 37811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (19, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p199 .nil)))) (by decide +kernel)
private theorem p5072572517 : Nat.Prime 5072572517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (3049, 1), (37811, 1)]) (.cons p2 (.cons p11 (.cons p3049 (.cons p37811 .nil)))) (by decide +kernel)
private theorem p28497607 : Nat.Prime 28497607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (457, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p457 (.cons p547 .nil))))) (by decide +kernel)
private theorem p5072574047 : Nat.Prime 5072574047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (89, 1), (28497607, 1)]) (.cons p2 (.cons p89 (.cons p28497607 .nil))) (by decide +kernel)
private theorem row17804 : Covered 17804 17805 :=
  one (certified_pair (j:=17804) (d:=765) p5072572517 p5072574047 (by decide +kernel))
private theorem p77351 : Nat.Prime 77351 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 2), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p5073142687 : Nat.Prime 5073142687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (643, 1), (77351, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p643 (.cons p77351 .nil))))) (by decide +kernel)
private theorem p5073143461 : Nat.Prime 5073143461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (11, 1), (103, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p103 (.cons p1523 .nil))))))) (by decide +kernel)
private theorem row17805 : Covered 17805 17806 :=
  one (certified_pair (j:=17805) (d:=387) p5073142687 p5073143461 (by decide +kernel))
private theorem p5073712733 : Nat.Prime 5073712733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (107, 1), (619, 1), (1741, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p619 (.cons p1741 .nil))))) (by decide +kernel)
private theorem p5073713063 : Nat.Prime 5073713063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (163, 1), (929, 1), (1523, 1)]) (.cons p2 (.cons p11 (.cons p163 (.cons p929 (.cons p1523 .nil))))) (by decide +kernel)
private theorem row17806 : Covered 17806 17807 :=
  one (certified_pair (j:=17806) (d:=165) p5073712733 p5073713063 (by decide +kernel))
private theorem p3232027 : Nat.Prime 3232027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (113, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p227 .nil))))) (by decide +kernel)
private theorem p5074282391 : Nat.Prime 5074282391 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (157, 1), (3232027, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p3232027 .nil)))) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p181224397 : Nat.Prime 181224397 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 2), (1559, 1), (3229, 1)]) (.cons p2 (.cons p3 (.cons p1559 (.cons p3229 .nil)))) (by decide +kernel)
private theorem p5074283117 : Nat.Prime 5074283117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (181224397, 1)]) (.cons p2 (.cons p7 (.cons p181224397 .nil))) (by decide +kernel)
private theorem row17807 : Covered 17807 17808 :=
  one (certified_pair (j:=17807) (d:=363) p5074282391 p5074283117 (by decide +kernel))
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p6041491 : Nat.Prime 6041491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (2213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p2213 .nil)))))) (by decide +kernel)
private theorem p5074852441 : Nat.Prime 5074852441 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (6041491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6041491 .nil))))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p14838751 : Nat.Prime 14838751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 4), (1319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1319 .nil)))) (by decide +kernel)
private theorem p5074852843 : Nat.Prime 5074852843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (14838751, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p14838751 .nil)))) (by decide +kernel)
private theorem row17808 : Covered 17808 17809 :=
  one (certified_pair (j:=17808) (d:=201) p5074852441 p5074852843 (by decide +kernel))
private theorem p157231 : Nat.Prime 157231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p943387 : Nat.Prime 943387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (157231, 1)]) (.cons p2 (.cons p3 (.cons p157231 .nil))) (by decide +kernel)
private theorem p5075422061 : Nat.Prime 5075422061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (269, 1), (943387, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p943387 .nil)))) (by decide +kernel)
private theorem p12611 : Nat.Prime 12611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p10061 : Nat.Prime 10061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p20123 : Nat.Prime 20123 :=
  certified_prime (a:=2) (f:=[(2, 1), (10061, 1)]) (.cons p2 (.cons p10061 .nil)) (by decide +kernel)
private theorem p2537711531 : Nat.Prime 2537711531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (12611, 1), (20123, 1)]) (.cons p2 (.cons p5 (.cons p12611 (.cons p20123 .nil)))) (by decide +kernel)
private theorem p5075423063 : Nat.Prime 5075423063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2537711531, 1)]) (.cons p2 (.cons p2537711531 .nil)) (by decide +kernel)
private theorem row17809 : Covered 17809 17810 :=
  one (certified_pair (j:=17809) (d:=501) p5075422061 p5075423063 (by decide +kernel))
private theorem p1268998121 : Nat.Prime 1268998121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (47, 1), (137, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p47 (.cons p137 (.cons p379 .nil)))))) (by decide +kernel)
private theorem p2537996243 : Nat.Prime 2537996243 :=
  certified_prime (a:=2) (f:=[(2, 1), (1268998121, 1)]) (.cons p2 (.cons p1268998121 .nil)) (by decide +kernel)
private theorem p5075992487 : Nat.Prime 5075992487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2537996243, 1)]) (.cons p2 (.cons p2537996243 .nil)) (by decide +kernel)
private theorem p2616491 : Nat.Prime 2616491 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (19, 1), (47, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47 (.cons p293 .nil))))) (by decide +kernel)
private theorem p5075992541 : Nat.Prime 5075992541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (97, 1), (2616491, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p2616491 .nil)))) (by decide +kernel)
private theorem row17810 : Covered 17810 17811 :=
  one (certified_pair (j:=17810) (d:=27) p5075992487 p5075992541 (by decide +kernel))
private theorem p60383 : Nat.Prime 60383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (227, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p227 .nil)))) (by decide +kernel)
private theorem p120767 : Nat.Prime 120767 :=
  certified_prime (a:=5) (f:=[(2, 1), (60383, 1)]) (.cons p2 (.cons p60383 .nil)) (by decide +kernel)
private theorem p5076561613 : Nat.Prime 5076561613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (113, 1), (120767, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p113 (.cons p120767 .nil))))) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p32009 : Nat.Prime 32009 :=
  certified_prime (a:=3) (f:=[(2, 3), (4001, 1)]) (.cons p2 (.cons p4001 .nil)) (by decide +kernel)
private theorem p5076563383 : Nat.Prime 5076563383 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (89, 1), (32009, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p32009 .nil))))) (by decide +kernel)
private theorem row17811 : Covered 17811 17812 :=
  one (certified_pair (j:=17811) (d:=885) p5076561613 p5076563383 (by decide +kernel))
private theorem p15137 : Nat.Prime 15137 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p230778703 : Nat.Prime 230778703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 2), (15137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p15137 .nil))))) (by decide +kernel)
private theorem p5077131467 : Nat.Prime 5077131467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (230778703, 1)]) (.cons p2 (.cons p11 (.cons p230778703 .nil))) (by decide +kernel)
private theorem p22853 : Nat.Prime 22853 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (197, 1)]) (.cons p2 (.cons p29 (.cons p197 .nil))) (by decide +kernel)
private theorem p45707 : Nat.Prime 45707 :=
  certified_prime (a:=2) (f:=[(2, 1), (22853, 1)]) (.cons p2 (.cons p22853 .nil)) (by decide +kernel)
private theorem p5077133561 : Nat.Prime 5077133561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (2777, 1), (45707, 1)]) (.cons p2 (.cons p5 (.cons p2777 (.cons p45707 .nil)))) (by decide +kernel)
private theorem row17812 : Covered 17812 17813 :=
  one (certified_pair (j:=17812) (d:=1047) p5077131467 p5077133561 (by decide +kernel))
private theorem p42433 : Nat.Prime 42433 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1269425629 : Nat.Prime 1269425629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (277, 1), (42433, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p42433 .nil)))) (by decide +kernel)
private theorem p5077702517 : Nat.Prime 5077702517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1269425629, 1)]) (.cons p2 (.cons p1269425629 .nil)) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p25163 : Nat.Prime 25163 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (547, 1)]) (.cons p2 (.cons p23 (.cons p547 .nil))) (by decide +kernel)
private theorem p603913 : Nat.Prime 603913 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (25163, 1)]) (.cons p2 (.cons p3 (.cons p25163 .nil))) (by decide +kernel)
private theorem p2415653 : Nat.Prime 2415653 :=
  certified_prime (a:=2) (f:=[(2, 2), (603913, 1)]) (.cons p2 (.cons p603913 .nil)) (by decide +kernel)
private theorem p5077702607 : Nat.Prime 5077702607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1051, 1), (2415653, 1)]) (.cons p2 (.cons p1051 (.cons p2415653 .nil))) (by decide +kernel)
private theorem row17813 : Covered 17813 17814 :=
  one (certified_pair (j:=17813) (d:=45) p5077702517 p5077702607 (by decide +kernel))
private theorem p1070011 : Nat.Prime 1070011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1321 .nil)))) (by decide +kernel)
private theorem p5078272207 : Nat.Prime 5078272207 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (113, 1), (1070011, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p1070011 .nil))))) (by decide +kernel)
private theorem p7836841 : Nat.Prime 7836841 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (1979, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1979 .nil))))) (by decide +kernel)
private theorem p47021047 : Nat.Prime 47021047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7836841, 1)]) (.cons p2 (.cons p3 (.cons p7836841 .nil))) (by decide +kernel)
private theorem p5078273077 : Nat.Prime 5078273077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (47021047, 1)]) (.cons p2 (.cons p3 (.cons p47021047 .nil))) (by decide +kernel)
private theorem row17814 : Covered 17814 17815 :=
  one (certified_pair (j:=17814) (d:=435) p5078272207 p5078273077 (by decide +kernel))
private theorem p1073297 : Nat.Prime 1073297 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (37, 2)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p2539420703 : Nat.Prime 2539420703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 2), (1073297, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1073297 .nil)))) (by decide +kernel)
private theorem p5078841407 : Nat.Prime 5078841407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2539420703, 1)]) (.cons p2 (.cons p2539420703 .nil)) (by decide +kernel)
private theorem p42359 : Nat.Prime 42359 :=
  certified_prime (a:=7) (f:=[(2, 1), (21179, 1)]) (.cons p2 (.cons p21179 .nil)) (by decide +kernel)
private theorem p5078844101 : Nat.Prime 5078844101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (109, 1), (42359, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 (.cons p42359 .nil))))) (by decide +kernel)
private theorem row17815 : Covered 17815 17816 :=
  one (certified_pair (j:=17815) (d:=1347) p5078841407 p5078844101 (by decide +kernel))
private theorem p80279 : Nat.Prime 80279 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p89 .nil)))) (by decide +kernel)
private theorem p5079412889 : Nat.Prime 5079412889 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (11, 1), (719, 1), (80279, 1)]) (.cons p2 (.cons p11 (.cons p719 (.cons p80279 .nil)))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p2539706453 : Nat.Prime 2539706453 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (1913, 1), (5441, 1)]) (.cons p2 (.cons p61 (.cons p1913 (.cons p5441 .nil)))) (by decide +kernel)
private theorem p5079412907 : Nat.Prime 5079412907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2539706453, 1)]) (.cons p2 (.cons p2539706453 .nil)) (by decide +kernel)
private theorem row17816 : Covered 17816 17817 :=
  one (certified_pair (j:=17816) (d:=9) p5079412889 p5079412907 (by decide +kernel))
private theorem p24877 : Nat.Prime 24877 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p5079982909 : Nat.Prime 5079982909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (13, 1), (17, 1), (24877, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p17 (.cons p24877 .nil))))))) (by decide +kernel)
private theorem p5079983239 : Nat.Prime 5079983239 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (11, 1), (131, 1), (139, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 (.cons p139 (.cons p1409 .nil)))))) (by decide +kernel)
private theorem row17817 : Covered 17817 17818 :=
  one (certified_pair (j:=17817) (d:=165) p5079982909 p5079983239 (by decide +kernel))
private theorem p155893 : Nat.Prime 155893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1181 .nil)))) (by decide +kernel)
private theorem p5080552871 : Nat.Prime 5080552871 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (3259, 1), (155893, 1)]) (.cons p2 (.cons p5 (.cons p3259 (.cons p155893 .nil)))) (by decide +kernel)
private theorem p12331441 : Nat.Prime 12331441 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 1), (11, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p173 .nil))))) (by decide +kernel)
private theorem p5080553693 : Nat.Prime 5080553693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (103, 1), (12331441, 1)]) (.cons p2 (.cons p103 (.cons p12331441 .nil))) (by decide +kernel)
private theorem row17818 : Covered 17818 17819 :=
  one (certified_pair (j:=17818) (d:=411) p5080552871 p5080553693 (by decide +kernel))
private theorem p108109 : Nat.Prime 108109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p10810901 : Nat.Prime 10810901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (108109, 1)]) (.cons p2 (.cons p5 (.cons p108109 .nil))) (by decide +kernel)
private theorem p5081123471 : Nat.Prime 5081123471 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (47, 1), (10810901, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p10810901 .nil)))) (by decide +kernel)
private theorem p4999 : Nat.Prime 4999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5081123573 : Nat.Prime 5081123573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (1171, 1), (4999, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p1171 (.cons p4999 .nil))))) (by decide +kernel)
private theorem row17819 : Covered 17819 17820 :=
  one (certified_pair (j:=17819) (d:=51) p5081123471 p5081123573 (by decide +kernel))
private theorem p21407 : Nat.Prime 21407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p139 .nil)))) (by decide +kernel)
private theorem p385327 : Nat.Prime 385327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (21407, 1)]) (.cons p2 (.cons p3 (.cons p21407 .nil))) (by decide +kernel)
private theorem p5081692477 : Nat.Prime 5081692477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (157, 1), (385327, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p157 (.cons p385327 .nil))))) (by decide +kernel)
private theorem p124643 : Nat.Prime 124643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p307 .nil)))) (by decide +kernel)
private theorem p5081695111 : Nat.Prime 5081695111 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (151, 1), (124643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p124643 .nil))))) (by decide +kernel)
private theorem row17820 : Covered 17820 17821 :=
  one (certified_pair (j:=17820) (d:=1317) p5081692477 p5081695111 (by decide +kernel))
private theorem p181509409 : Nat.Prime 181509409 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (17, 1), (131, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p131 (.cons p283 .nil))))) (by decide +kernel)
private theorem p5082263453 : Nat.Prime 5082263453 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (181509409, 1)]) (.cons p2 (.cons p7 (.cons p181509409 .nil))) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p8117 : Nat.Prime 8117 :=
  certified_prime (a:=2) (f:=[(2, 2), (2029, 1)]) (.cons p2 (.cons p2029 .nil)) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p16477 : Nat.Prime 16477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p1373 .nil))) (by decide +kernel)
private theorem p5082264743 : Nat.Prime 5082264743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (8117, 1), (16477, 1)]) (.cons p2 (.cons p19 (.cons p8117 (.cons p16477 .nil)))) (by decide +kernel)
private theorem row17821 : Covered 17821 17822 :=
  one (certified_pair (j:=17821) (d:=645) p5082263453 p5082264743 (by decide +kernel))
private theorem p5082834179 : Nat.Prime 5082834179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (83, 1), (337, 1), (2113, 1)]) (.cons p2 (.cons p43 (.cons p83 (.cons p337 (.cons p2113 .nil))))) (by decide +kernel)
private theorem p19854823 : Nat.Prime 19854823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (457, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p457 (.cons p557 .nil))))) (by decide +kernel)
private theorem p5082834689 : Nat.Prime 5082834689 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (19854823, 1)]) (.cons p2 (.cons p19854823 .nil)) (by decide +kernel)
private theorem row17822 : Covered 17822 17823 :=
  one (certified_pair (j:=17822) (d:=255) p5082834179 p5082834689 (by decide +kernel))
private theorem p434479 : Nat.Prime 434479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p227 .nil))))) (by decide +kernel)
private theorem p5083404301 : Nat.Prime 5083404301 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (13, 1), (434479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p434479 .nil))))) (by decide +kernel)
private theorem p9661 : Nat.Prime 9661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p270509 : Nat.Prime 270509 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (9661, 1)]) (.cons p2 (.cons p7 (.cons p9661 .nil))) (by decide +kernel)
private theorem p29214973 : Nat.Prime 29214973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (270509, 1)]) (.cons p2 (.cons p3 (.cons p270509 .nil))) (by decide +kernel)
private theorem p5083405303 : Nat.Prime 5083405303 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (29214973, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p29214973 .nil)))) (by decide +kernel)
private theorem row17823 : Covered 17823 17824 :=
  one (certified_pair (j:=17823) (d:=501) p5083404301 p5083405303 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p78553 : Nat.Prime 78553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p314213 : Nat.Prime 314213 :=
  certified_prime (a:=2) (f:=[(2, 2), (78553, 1)]) (.cons p2 (.cons p78553 .nil)) (by decide +kernel)
private theorem p628427 : Nat.Prime 628427 :=
  certified_prime (a:=2) (f:=[(2, 1), (314213, 1)]) (.cons p2 (.cons p314213 .nil)) (by decide +kernel)
private theorem p5083974431 : Nat.Prime 5083974431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (809, 1), (628427, 1)]) (.cons p2 (.cons p5 (.cons p809 (.cons p628427 .nil)))) (by decide +kernel)
private theorem p79333 : Nat.Prime 79333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p601 .nil)))) (by decide +kernel)
private theorem p5083975973 : Nat.Prime 5083975973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (433, 1), (79333, 1)]) (.cons p2 (.cons p37 (.cons p433 (.cons p79333 .nil)))) (by decide +kernel)
private theorem row17824 : Covered 17824 17825 :=
  one (certified_pair (j:=17824) (d:=771) p5083974431 p5083975973 (by decide +kernel))
private theorem p1271136367 : Nat.Prime 1271136367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (41, 1), (269, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p269 (.cons p337 .nil)))))) (by decide +kernel)
private theorem p5084545469 : Nat.Prime 5084545469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1271136367, 1)]) (.cons p2 (.cons p1271136367 .nil)) (by decide +kernel)
private theorem p32099 : Nat.Prime 32099 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1459, 1)]) (.cons p2 (.cons p11 (.cons p1459 .nil))) (by decide +kernel)
private theorem p79201 : Nat.Prime 79201 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5084545799 : Nat.Prime 5084545799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (32099, 1), (79201, 1)]) (.cons p2 (.cons p32099 (.cons p79201 .nil))) (by decide +kernel)
private theorem row17825 : Covered 17825 17826 :=
  one (certified_pair (j:=17825) (d:=165) p5084545469 p5084545799 (by decide +kernel))
private theorem p196549 : Nat.Prime 196549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p5085115729 : Nat.Prime 5085115729 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 1), (7, 2), (11, 1), (196549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p196549 .nil))))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p38261 : Nat.Prime 38261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1913, 1)]) (.cons p2 (.cons p5 (.cons p1913 .nil))) (by decide +kernel)
private theorem p5085116467 : Nat.Prime 5085116467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (1303, 1), (38261, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1303 (.cons p38261 .nil))))) (by decide +kernel)
private theorem row17826 : Covered 17826 17827 :=
  one (certified_pair (j:=17826) (d:=369) p5085115729 p5085116467 (by decide +kernel))
private theorem p444553 : Nat.Prime 444553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (18523, 1)]) (.cons p2 (.cons p3 (.cons p18523 .nil))) (by decide +kernel)
private theorem p127142159 : Nat.Prime 127142159 :=
  certified_prime (a:=19) (f:=[(2, 1), (11, 1), (13, 1), (444553, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p444553 .nil)))) (by decide +kernel)
private theorem p254284319 : Nat.Prime 254284319 :=
  certified_prime (a:=7) (f:=[(2, 1), (127142159, 1)]) (.cons p2 (.cons p127142159 .nil)) (by decide +kernel)
private theorem p5085686381 : Nat.Prime 5085686381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (254284319, 1)]) (.cons p2 (.cons p5 (.cons p254284319 .nil))) (by decide +kernel)
private theorem p85933 : Nat.Prime 85933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p5085686807 : Nat.Prime 5085686807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (127, 1), (233, 1), (85933, 1)]) (.cons p2 (.cons p127 (.cons p233 (.cons p85933 .nil)))) (by decide +kernel)
private theorem row17827 : Covered 17827 17828 :=
  one (certified_pair (j:=17827) (d:=213) p5085686381 p5085686807 (by decide +kernel))
private theorem p685849 : Nat.Prime 685849 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (17, 1), (41, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p12345283 : Nat.Prime 12345283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (685849, 1)]) (.cons p2 (.cons p3 (.cons p685849 .nil))) (by decide +kernel)
private theorem p5086256597 : Nat.Prime 5086256597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (103, 1), (12345283, 1)]) (.cons p2 (.cons p103 (.cons p12345283 .nil))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p45943 : Nat.Prime 45943 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p2543128823 : Nat.Prime 2543128823 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (2129, 1), (45943, 1)]) (.cons p2 (.cons p13 (.cons p2129 (.cons p45943 .nil)))) (by decide +kernel)
private theorem p5086257647 : Nat.Prime 5086257647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2543128823, 1)]) (.cons p2 (.cons p2543128823 .nil)) (by decide +kernel)
private theorem row17828 : Covered 17828 17829 :=
  one (certified_pair (j:=17828) (d:=525) p5086256597 p5086257647 (by decide +kernel))
private theorem p188401 : Nat.Prime 188401 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5086827001 : Nat.Prime 5086827001 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 3), (3, 3), (5, 3), (188401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p188401 .nil)))) (by decide +kernel)
private theorem p256057 : Nat.Prime 256057 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p227 .nil)))) (by decide +kernel)
private theorem p5086828363 : Nat.Prime 5086828363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (43, 1), (256057, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 (.cons p256057 .nil)))))) (by decide +kernel)
private theorem row17829 : Covered 17829 17830 :=
  one (certified_pair (j:=17829) (d:=681) p5086827001 p5086828363 (by decide +kernel))
private theorem p11443 : Nat.Prime 11443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p222293 : Nat.Prime 222293 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (467, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p467 .nil)))) (by decide +kernel)
private theorem p5087397599 : Nat.Prime 5087397599 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11443, 1), (222293, 1)]) (.cons p2 (.cons p11443 (.cons p222293 .nil))) (by decide +kernel)
private theorem p2783041 : Nat.Prime 2783041 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (5, 1), (13, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p223 .nil))))) (by decide +kernel)
private theorem p5087398949 : Nat.Prime 5087398949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (457, 1), (2783041, 1)]) (.cons p2 (.cons p457 (.cons p2783041 .nil))) (by decide +kernel)
private theorem row17830 : Covered 17830 17831 :=
  one (certified_pair (j:=17830) (d:=675) p5087397599 p5087398949 (by decide +kernel))
private theorem p35671 : Nat.Prime 35671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p5087968757 : Nat.Prime 5087968757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 2), (211, 1), (35671, 1)]) (.cons p2 (.cons p13 (.cons p211 (.cons p35671 .nil)))) (by decide +kernel)
private theorem p14741 : Nat.Prime 14741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p29483 : Nat.Prime 29483 :=
  certified_prime (a:=2) (f:=[(2, 1), (14741, 1)]) (.cons p2 (.cons p14741 .nil)) (by decide +kernel)
private theorem p176899 : Nat.Prime 176899 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29483, 1)]) (.cons p2 (.cons p3 (.cons p29483 .nil))) (by decide +kernel)
private theorem p5087969039 : Nat.Prime 5087969039 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (73, 1), (197, 1), (176899, 1)]) (.cons p2 (.cons p73 (.cons p197 (.cons p176899 .nil)))) (by decide +kernel)
private theorem row17831 : Covered 17831 17832 :=
  one (certified_pair (j:=17831) (d:=141) p5087968757 p5087969039 (by decide +kernel))
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p5088539551 : Nat.Prime 5088539551 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (23, 1), (197, 1), (7487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p197 (.cons p7487 .nil)))))) (by decide +kernel)
private theorem p5088539557 : Nat.Prime 5088539557 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 6), (1321, 2)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem row17832 : Covered 17832 17833 :=
  one (certified_pair (j:=17832) (d:=3) p5088539551 p5088539557 (by decide +kernel))
private theorem p11835139 : Nat.Prime 11835139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (14831, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p14831 .nil))))) (by decide +kernel)
private theorem p5089109771 : Nat.Prime 5089109771 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (43, 1), (11835139, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p11835139 .nil)))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p90876977 : Nat.Prime 90876977 :=
  certified_prime (a:=3) (f:=[(2, 4), (1759, 1), (3229, 1)]) (.cons p2 (.cons p1759 (.cons p3229 .nil))) (by decide +kernel)
private theorem p5089110713 : Nat.Prime 5089110713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (90876977, 1)]) (.cons p2 (.cons p7 (.cons p90876977 .nil))) (by decide +kernel)
private theorem row17833 : Covered 17833 17834 :=
  one (certified_pair (j:=17833) (d:=471) p5089109771 p5089110713 (by decide +kernel))
private theorem p5089680797 : Nat.Prime 5089680797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (41, 1), (347, 1), (5261, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p347 (.cons p5261 .nil))))) (by decide +kernel)
private theorem p217081 : Nat.Prime 217081 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 4), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p5089681127 : Nat.Prime 5089681127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (617, 1), (217081, 1)]) (.cons p2 (.cons p19 (.cons p617 (.cons p217081 .nil)))) (by decide +kernel)
private theorem row17834 : Covered 17834 17835 :=
  one (certified_pair (j:=17834) (d:=165) p5089680797 p5089681127 (by decide +kernel))
private theorem p25111 : Nat.Prime 25111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5090250811 : Nat.Prime 5090250811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (233, 1), (25111, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p233 (.cons p25111 .nil)))))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p100853 : Nat.Prime 100853 :=
  certified_prime (a:=3) (f:=[(2, 2), (19, 1), (1327, 1)]) (.cons p2 (.cons p19 (.cons p1327 .nil))) (by decide +kernel)
private theorem p5090252617 : Nat.Prime 5090252617 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (701, 1), (100853, 1)]) (.cons p2 (.cons p3 (.cons p701 (.cons p100853 .nil)))) (by decide +kernel)
private theorem row17835 : Covered 17835 17836 :=
  one (certified_pair (j:=17835) (d:=903) p5090250811 p5090252617 (by decide +kernel))
private theorem p153089 : Nat.Prime 153089 :=
  certified_prime (a:=3) (f:=[(2, 9), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p5090821607 : Nat.Prime 5090821607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (1279, 1), (153089, 1)]) (.cons p2 (.cons p13 (.cons p1279 (.cons p153089 .nil)))) (by decide +kernel)
private theorem p5090823389 : Nat.Prime 5090823389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (353, 1), (601, 1), (857, 1)]) (.cons p2 (.cons p7 (.cons p353 (.cons p601 (.cons p857 .nil))))) (by decide +kernel)
private theorem row17836 : Covered 17836 17837 :=
  one (certified_pair (j:=17836) (d:=891) p5090821607 p5090823389 (by decide +kernel))
private theorem p15511 : Nat.Prime 15511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p363670907 : Nat.Prime 363670907 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (617, 1), (15511, 1)]) (.cons p2 (.cons p19 (.cons p617 (.cons p15511 .nil)))) (by decide +kernel)
private theorem p5091392699 : Nat.Prime 5091392699 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (363670907, 1)]) (.cons p2 (.cons p7 (.cons p363670907 .nil))) (by decide +kernel)
private theorem p13763 : Nat.Prime 13763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (983, 1)]) (.cons p2 (.cons p7 (.cons p983 .nil))) (by decide +kernel)
private theorem p27527 : Nat.Prime 27527 :=
  certified_prime (a:=5) (f:=[(2, 1), (13763, 1)]) (.cons p2 (.cons p13763 .nil)) (by decide +kernel)
private theorem p636424241 : Nat.Prime 636424241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 2), (27527, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p27527 .nil)))) (by decide +kernel)
private theorem p5091393929 : Nat.Prime 5091393929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (636424241, 1)]) (.cons p2 (.cons p636424241 .nil)) (by decide +kernel)
private theorem row17837 : Covered 17837 17838 :=
  one (certified_pair (j:=17837) (d:=615) p5091392699 p5091393929 (by decide +kernel))
private theorem p188801 : Nat.Prime 188801 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p5091962971 : Nat.Prime 5091962971 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (31, 1), (188801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p31 (.cons p188801 .nil)))))) (by decide +kernel)
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p70721741 : Nat.Prime 70721741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1451, 1), (2437, 1)]) (.cons p2 (.cons p5 (.cons p1451 (.cons p2437 .nil)))) (by decide +kernel)
private theorem p5091965353 : Nat.Prime 5091965353 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (70721741, 1)]) (.cons p2 (.cons p3 (.cons p70721741 .nil))) (by decide +kernel)
private theorem row17838 : Covered 17838 17839 :=
  one (certified_pair (j:=17838) (d:=1191) p5091962971 p5091965353 (by decide +kernel))
private theorem p29569 : Nat.Prime 29569 :=
  certified_prime (a:=17) (f:=[(2, 7), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p118277 : Nat.Prime 118277 :=
  certified_prime (a:=2) (f:=[(2, 2), (29569, 1)]) (.cons p2 (.cons p29569 .nil)) (by decide +kernel)
private theorem p27676819 : Nat.Prime 27676819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (118277, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p118277 .nil)))) (by decide +kernel)
private theorem p5092534697 : Nat.Prime 5092534697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (27676819, 1)]) (.cons p2 (.cons p23 (.cons p27676819 .nil))) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p34499 : Nat.Prime 34499 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (367, 1)]) (.cons p2 (.cons p47 (.cons p367 .nil))) (by decide +kernel)
private theorem p5092535387 : Nat.Prime 5092535387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (3209, 1), (34499, 1)]) (.cons p2 (.cons p23 (.cons p3209 (.cons p34499 .nil)))) (by decide +kernel)
private theorem row17839 : Covered 17839 17840 :=
  one (certified_pair (j:=17839) (d:=345) p5092534697 p5092535387 (by decide +kernel))
private theorem p5093105951 : Nat.Prime 5093105951 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (139, 1), (193, 1), (3797, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p193 (.cons p3797 .nil))))) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p5093105957 : Nat.Prime 5093105957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 2), (2099, 2)]) (.cons p2 (.cons p17 (.cons p2099 .nil))) (by decide +kernel)
private theorem row17840 : Covered 17840 17841 :=
  one (certified_pair (j:=17840) (d:=3) p5093105951 p5093105957 (by decide +kernel))
private theorem p38588461 : Nat.Prime 38588461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (619, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p619 (.cons p1039 .nil))))) (by decide +kernel)
private theorem p848946143 : Nat.Prime 848946143 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (38588461, 1)]) (.cons p2 (.cons p11 (.cons p38588461 .nil))) (by decide +kernel)
private theorem p5093676859 : Nat.Prime 5093676859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (848946143, 1)]) (.cons p2 (.cons p3 (.cons p848946143 .nil))) (by decide +kernel)
private theorem p5093676937 : Nat.Prime 5093676937 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (53, 1), (601, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p601 (.cons p2221 .nil))))) (by decide +kernel)
private theorem row17841 : Covered 17841 17842 :=
  one (certified_pair (j:=17841) (d:=39) p5093676859 p5093676937 (by decide +kernel))
private theorem p13537 : Nat.Prime 13537 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1299553 : Nat.Prime 1299553 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13537, 1)]) (.cons p2 (.cons p3 (.cons p13537 .nil))) (by decide +kernel)
private theorem p51982121 : Nat.Prime 51982121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1299553, 1)]) (.cons p2 (.cons p5 (.cons p1299553 .nil))) (by decide +kernel)
private theorem p5094247859 : Nat.Prime 5094247859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (51982121, 1)]) (.cons p2 (.cons p7 (.cons p51982121 .nil))) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p90529 : Nat.Prime 90529 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p5094247889 : Nat.Prime 5094247889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (3517, 1), (90529, 1)]) (.cons p2 (.cons p3517 (.cons p90529 .nil))) (by decide +kernel)
private theorem row17842 : Covered 17842 17843 :=
  one (certified_pair (j:=17842) (d:=15) p5094247859 p5094247889 (by decide +kernel))
private theorem p34424449 : Nat.Prime 34424449 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (157, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p571 .nil)))) (by decide +kernel)
private theorem p5094818453 : Nat.Prime 5094818453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (34424449, 1)]) (.cons p2 (.cons p37 (.cons p34424449 .nil))) (by decide +kernel)
private theorem p54601 : Nat.Prime 54601 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p5094819311 : Nat.Prime 5094819311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (43, 1), (54601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p43 (.cons p54601 .nil)))))) (by decide +kernel)
private theorem row17843 : Covered 17843 17844 :=
  one (certified_pair (j:=17843) (d:=429) p5094818453 p5094819311 (by decide +kernel))
private theorem p5095389781 : Nat.Prime 5095389781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (13, 1), (61, 1), (73, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p61 (.cons p73 (.cons p163 .nil))))))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p391351 : Nat.Prime 391351 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (2609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2609 .nil)))) (by decide +kernel)
private theorem p121318811 : Nat.Prime 121318811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (391351, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p391351 .nil)))) (by decide +kernel)
private theorem p5095390063 : Nat.Prime 5095390063 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (3, 1), (7, 1), (121318811, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p121318811 .nil)))) (by decide +kernel)
private theorem row17844 : Covered 17844 17845 :=
  one (certified_pair (j:=17844) (d:=141) p5095389781 p5095390063 (by decide +kernel))
private theorem p16033 : Nat.Prime 16033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p5095960787 : Nat.Prime 5095960787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (73, 1), (311, 1), (16033, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p311 (.cons p16033 .nil))))) (by decide +kernel)
private theorem p39937 : Nat.Prime 39937 :=
  certified_prime (a:=5) (f:=[(2, 10), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5095961201 : Nat.Prime 5095961201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (11, 1), (29, 1), (39937, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p39937 .nil))))) (by decide +kernel)
private theorem row17845 : Covered 17845 17846 :=
  one (certified_pair (j:=17845) (d:=207) p5095960787 p5095961201 (by decide +kernel))
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p41113 : Nat.Prime 41113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (571, 1)]) (.cons p2 (.cons p3 (.cons p571 .nil))) (by decide +kernel)
private theorem p5096531933 : Nat.Prime 5096531933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (1823, 1), (41113, 1)]) (.cons p2 (.cons p17 (.cons p1823 (.cons p41113 .nil)))) (by decide +kernel)
private theorem p13411927 : Nat.Prime 13411927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (67, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p337 .nil))))) (by decide +kernel)
private theorem p2548266131 : Nat.Prime 2548266131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (13411927, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p13411927 .nil)))) (by decide +kernel)
private theorem p5096532263 : Nat.Prime 5096532263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2548266131, 1)]) (.cons p2 (.cons p2548266131 .nil)) (by decide +kernel)
private theorem row17846 : Covered 17846 17847 :=
  one (certified_pair (j:=17846) (d:=165) p5096531933 p5096532263 (by decide +kernel))
private theorem p73589 : Nat.Prime 73589 :=
  certified_prime (a:=2) (f:=[(2, 2), (18397, 1)]) (.cons p2 (.cons p18397 .nil)) (by decide +kernel)
private theorem p147179 : Nat.Prime 147179 :=
  certified_prime (a:=2) (f:=[(2, 1), (73589, 1)]) (.cons p2 (.cons p73589 .nil)) (by decide +kernel)
private theorem p5097103129 : Nat.Prime 5097103129 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (13, 1), (37, 1), (147179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p147179 .nil))))) (by decide +kernel)
private theorem p9689 : Nat.Prime 9689 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p19379 : Nat.Prime 19379 :=
  certified_prime (a:=2) (f:=[(2, 1), (9689, 1)]) (.cons p2 (.cons p9689 .nil)) (by decide +kernel)
private theorem p5097103339 : Nat.Prime 5097103339 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (743, 1), (19379, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p743 (.cons p19379 .nil))))) (by decide +kernel)
private theorem row17847 : Covered 17847 17848 :=
  one (certified_pair (j:=17847) (d:=105) p5097103129 p5097103339 (by decide +kernel))
private theorem p5097673583 : Nat.Prime 5097673583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41, 1), (83, 1), (631, 1), (1187, 1)]) (.cons p2 (.cons p41 (.cons p83 (.cons p631 (.cons p1187 .nil))))) (by decide +kernel)
private theorem p5097675221 : Nat.Prime 5097675221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (4481, 1), (5171, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4481 (.cons p5171 .nil))))) (by decide +kernel)
private theorem row17848 : Covered 17848 17849 :=
  one (certified_pair (j:=17848) (d:=819) p5097673583 p5097675221 (by decide +kernel))
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p12829 : Nat.Prime 12829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p1069 .nil))) (by decide +kernel)
private theorem p101964893 : Nat.Prime 101964893 :=
  certified_prime (a:=2) (f:=[(2, 2), (1987, 1), (12829, 1)]) (.cons p2 (.cons p1987 (.cons p12829 .nil))) (by decide +kernel)
private theorem p5098244651 : Nat.Prime 5098244651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (101964893, 1)]) (.cons p2 (.cons p5 (.cons p101964893 .nil))) (by decide +kernel)
private theorem p127507 : Nat.Prime 127507 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (79, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p269 .nil)))) (by decide +kernel)
private theorem p765043 : Nat.Prime 765043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (127507, 1)]) (.cons p2 (.cons p3 (.cons p127507 .nil))) (by decide +kernel)
private theorem p5098246553 : Nat.Prime 5098246553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (17, 1), (765043, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p765043 .nil)))) (by decide +kernel)
private theorem row17849 : Covered 17849 17850 :=
  one (certified_pair (j:=17849) (d:=951) p5098244651 p5098246553 (by decide +kernel))
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p5098816501 : Nat.Prime 5098816501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (929, 1), (3659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p929 (.cons p3659 .nil))))) (by decide +kernel)
private theorem p1573709 : Nat.Prime 1573709 :=
  certified_prime (a:=2) (f:=[(2, 2), (397, 1), (991, 1)]) (.cons p2 (.cons p397 (.cons p991 .nil))) (by decide +kernel)
private theorem p849802861 : Nat.Prime 849802861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (1573709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1573709 .nil)))) (by decide +kernel)
private theorem p5098817167 : Nat.Prime 5098817167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (849802861, 1)]) (.cons p2 (.cons p3 (.cons p849802861 .nil))) (by decide +kernel)
private theorem row17850 : Covered 17850 17851 :=
  one (certified_pair (j:=17850) (d:=333) p5098816501 p5098817167 (by decide +kernel))
private theorem p5099387639 : Nat.Prime 5099387639 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (23, 1), (139, 1), (601, 1), (1327, 1)]) (.cons p2 (.cons p23 (.cons p139 (.cons p601 (.cons p1327 .nil))))) (by decide +kernel)
private theorem p123007 : Nat.Prime 123007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p83 .nil))))) (by decide +kernel)
private theorem p492029 : Nat.Prime 492029 :=
  certified_prime (a:=2) (f:=[(2, 2), (123007, 1)]) (.cons p2 (.cons p123007 .nil)) (by decide +kernel)
private theorem p5099388557 : Nat.Prime 5099388557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2591, 1), (492029, 1)]) (.cons p2 (.cons p2591 (.cons p492029 .nil))) (by decide +kernel)
private theorem row17851 : Covered 17851 17852 :=
  one (certified_pair (j:=17851) (d:=459) p5099387639 p5099388557 (by decide +kernel))
private theorem p407801 : Nat.Prime 407801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (2039, 1)]) (.cons p2 (.cons p5 (.cons p2039 .nil))) (by decide +kernel)
private theorem p5099959307 : Nat.Prime 5099959307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 2), (37, 1), (407801, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p407801 .nil)))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p21787 : Nat.Prime 21787 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (3631, 1)]) (.cons p2 (.cons p3 (.cons p3631 .nil))) (by decide +kernel)
private theorem p87149 : Nat.Prime 87149 :=
  certified_prime (a:=2) (f:=[(2, 2), (21787, 1)]) (.cons p2 (.cons p21787 .nil)) (by decide +kernel)
private theorem p5099959481 : Nat.Prime 5099959481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (19, 1), (87149, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p87149 .nil)))))) (by decide +kernel)
private theorem row17852 : Covered 17852 17853 :=
  one (certified_pair (j:=17852) (d:=87) p5099959307 p5099959481 (by decide +kernel))
private theorem p96821 : Nat.Prime 96821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p103 .nil)))) (by decide +kernel)
private theorem p85008839 : Nat.Prime 85008839 :=
  certified_prime (a:=11) (f:=[(2, 1), (439, 1), (96821, 1)]) (.cons p2 (.cons p439 (.cons p96821 .nil))) (by decide +kernel)
private theorem p5100530341 : Nat.Prime 5100530341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (85008839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p85008839 .nil)))) (by decide +kernel)
private theorem p12880129 : Nat.Prime 12880129 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 1), (31, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p541 .nil)))) (by decide +kernel)
private theorem p283362839 : Nat.Prime 283362839 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (12880129, 1)]) (.cons p2 (.cons p11 (.cons p12880129 .nil))) (by decide +kernel)
private theorem p5100531103 : Nat.Prime 5100531103 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (283362839, 1)]) (.cons p2 (.cons p3 (.cons p283362839 .nil))) (by decide +kernel)
private theorem row17853 : Covered 17853 17854 :=
  one (certified_pair (j:=17853) (d:=381) p5100530341 p5100531103 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p5101102073 : Nat.Prime 5101102073 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (11, 1), (157, 1), (421, 1), (877, 1)]) (.cons p2 (.cons p11 (.cons p157 (.cons p421 (.cons p877 .nil))))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5101 : Nat.Prime 5101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p72872887 : Nat.Prime 72872887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2381, 1), (5101, 1)]) (.cons p2 (.cons p3 (.cons p2381 (.cons p5101 .nil)))) (by decide +kernel)
private theorem p5101102091 : Nat.Prime 5101102091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (72872887, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p72872887 .nil)))) (by decide +kernel)
private theorem row17854 : Covered 17854 17855 :=
  one (certified_pair (j:=17854) (d:=9) p5101102073 p5101102091 (by decide +kernel))
private theorem p981091 : Nat.Prime 981091 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p991 .nil))))) (by decide +kernel)
private theorem p51016733 : Nat.Prime 51016733 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (981091, 1)]) (.cons p2 (.cons p13 (.cons p981091 .nil))) (by decide +kernel)
private theorem p102033467 : Nat.Prime 102033467 :=
  certified_prime (a:=2) (f:=[(2, 1), (51016733, 1)]) (.cons p2 (.cons p51016733 .nil)) (by decide +kernel)
private theorem p5101673351 : Nat.Prime 5101673351 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (102033467, 1)]) (.cons p2 (.cons p5 (.cons p102033467 .nil))) (by decide +kernel)
private theorem p16217 : Nat.Prime 16217 :=
  certified_prime (a:=3) (f:=[(2, 3), (2027, 1)]) (.cons p2 (.cons p2027 .nil)) (by decide +kernel)
private theorem p5101673597 : Nat.Prime 5101673597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (43, 1), (59, 1), (16217, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p59 (.cons p16217 .nil))))) (by decide +kernel)
private theorem row17855 : Covered 17855 17856 :=
  one (certified_pair (j:=17855) (d:=123) p5101673351 p5101673597 (by decide +kernel))
private theorem p33601 : Nat.Prime 33601 :=
  certified_prime (a:=29) (f:=[(2, 6), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p5102244649 : Nat.Prime 5102244649 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 3), (19, 1), (37, 1), (33601, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p33601 .nil))))) (by decide +kernel)
private theorem p41911 : Nat.Prime 41911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p127 .nil))))) (by decide +kernel)
private theorem p850374191 : Nat.Prime 850374191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2029, 1), (41911, 1)]) (.cons p2 (.cons p5 (.cons p2029 (.cons p41911 .nil)))) (by decide +kernel)
private theorem p5102245147 : Nat.Prime 5102245147 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (850374191, 1)]) (.cons p2 (.cons p3 (.cons p850374191 .nil))) (by decide +kernel)
private theorem row17856 : Covered 17856 17857 :=
  one (certified_pair (j:=17856) (d:=249) p5102244649 p5102245147 (by decide +kernel))
private theorem p318926011 : Nat.Prime 318926011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (229, 1), (3571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p229 (.cons p3571 .nil)))))) (by decide +kernel)
private theorem p5102816177 : Nat.Prime 5102816177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (318926011, 1)]) (.cons p2 (.cons p318926011 .nil)) (by decide +kernel)
private theorem p1195039 : Nat.Prime 1195039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (5107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5107 .nil)))) (by decide +kernel)
private theorem p5102816531 : Nat.Prime 5102816531 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (61, 1), (1195039, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 (.cons p1195039 .nil))))) (by decide +kernel)
private theorem row17857 : Covered 17857 17858 :=
  one (certified_pair (j:=17857) (d:=177) p5102816177 p5102816531 (by decide +kernel))
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p2112329 : Nat.Prime 2112329 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (3617, 1)]) (.cons p2 (.cons p73 (.cons p3617 .nil))) (by decide +kernel)
private theorem p16898633 : Nat.Prime 16898633 :=
  certified_prime (a:=3) (f:=[(2, 3), (2112329, 1)]) (.cons p2 (.cons p2112329 .nil)) (by decide +kernel)
private theorem p5103387167 : Nat.Prime 5103387167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (151, 1), (16898633, 1)]) (.cons p2 (.cons p151 (.cons p16898633 .nil))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p5103388517 : Nat.Prime 5103388517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (89, 1), (163, 1), (2837, 1)]) (.cons p2 (.cons p31 (.cons p89 (.cons p163 (.cons p2837 .nil))))) (by decide +kernel)
private theorem row17858 : Covered 17858 17859 :=
  one (certified_pair (j:=17858) (d:=675) p5103387167 p5103388517 (by decide +kernel))
private theorem p864491 : Nat.Prime 864491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (29, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p271 .nil))))) (by decide +kernel)
private theorem p1728983 : Nat.Prime 1728983 :=
  certified_prime (a:=5) (f:=[(2, 1), (864491, 1)]) (.cons p2 (.cons p864491 .nil)) (by decide +kernel)
private theorem p3457967 : Nat.Prime 3457967 :=
  certified_prime (a:=5) (f:=[(2, 1), (1728983, 1)]) (.cons p2 (.cons p1728983 .nil)) (by decide +kernel)
private theorem p5103959293 : Nat.Prime 5103959293 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (41, 1), (3457967, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3457967 .nil)))) (by decide +kernel)
private theorem p97777 : Nat.Prime 97777 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (7, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p170131981 : Nat.Prime 170131981 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (97777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p97777 .nil))))) (by decide +kernel)
private theorem p5103959431 : Nat.Prime 5103959431 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (170131981, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p170131981 .nil)))) (by decide +kernel)
private theorem row17859 : Covered 17859 17860 :=
  one (certified_pair (j:=17859) (d:=69) p5103959293 p5103959431 (by decide +kernel))
private theorem p24749 : Nat.Prime 24749 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (269, 1)]) (.cons p2 (.cons p23 (.cons p269 .nil))) (by decide +kernel)
private theorem p51563 : Nat.Prime 51563 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p127 .nil)))) (by decide +kernel)
private theorem p5104530749 : Nat.Prime 5104530749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (24749, 1), (51563, 1)]) (.cons p2 (.cons p24749 (.cons p51563 .nil))) (by decide +kernel)
private theorem p5104531079 : Nat.Prime 5104531079 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (41, 1), (313, 1), (11699, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p313 (.cons p11699 .nil))))) (by decide +kernel)
private theorem row17860 : Covered 17860 17861 :=
  one (certified_pair (j:=17860) (d:=165) p5104530749 p5104531079 (by decide +kernel))
private theorem p2552551121 : Nat.Prime 2552551121 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 4), (97, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 (.cons p137 .nil))))) (by decide +kernel)
private theorem p5105102243 : Nat.Prime 5105102243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2552551121, 1)]) (.cons p2 (.cons p2552551121 .nil)) (by decide +kernel)
private theorem p168463 : Nat.Prime 168463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p191 .nil)))) (by decide +kernel)
private theorem p5105102753 : Nat.Prime 5105102753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (947, 1), (168463, 1)]) (.cons p2 (.cons p947 (.cons p168463 .nil))) (by decide +kernel)
private theorem row17861 : Covered 17861 17862 :=
  one (certified_pair (j:=17861) (d:=255) p5105102243 p5105102753 (by decide +kernel))
private theorem p31193 : Nat.Prime 31193 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (557, 1)]) (.cons p2 (.cons p7 (.cons p557 .nil))) (by decide +kernel)
private theorem p1372493 : Nat.Prime 1372493 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31193, 1)]) (.cons p2 (.cons p11 (.cons p31193 .nil))) (by decide +kernel)
private theorem p5105673961 : Nat.Prime 5105673961 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (31, 1), (1372493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1372493 .nil))))) (by decide +kernel)
private theorem p20773 : Nat.Prime 20773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p1578749 : Nat.Prime 1578749 :=
  certified_prime (a:=3) (f:=[(2, 2), (19, 1), (20773, 1)]) (.cons p2 (.cons p19 (.cons p20773 .nil))) (by decide +kernel)
private theorem p5105674267 : Nat.Prime 5105674267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (1578749, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1578749 .nil))))) (by decide +kernel)
private theorem row17862 : Covered 17862 17863 :=
  one (certified_pair (j:=17862) (d:=153) p5105673961 p5105674267 (by decide +kernel))
private theorem p15583 : Nat.Prime 15583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p623321 : Nat.Prime 623321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (15583, 1)]) (.cons p2 (.cons p5 (.cons p15583 .nil))) (by decide +kernel)
private theorem p5106245633 : Nat.Prime 5106245633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 13), (623321, 1)]) (.cons p2 (.cons p623321 .nil)) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p5106245891 : Nat.Prime 5106245891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (101, 1), (823, 1), (6143, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p823 (.cons p6143 .nil))))) (by decide +kernel)
private theorem row17863 : Covered 17863 17864 :=
  one (certified_pair (j:=17863) (d:=129) p5106245633 p5106245891 (by decide +kernel))
private theorem p31357 : Nat.Prime 31357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p313571 : Nat.Prime 313571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31357, 1)]) (.cons p2 (.cons p5 (.cons p31357 .nil))) (by decide +kernel)
private theorem p5106817307 : Nat.Prime 5106817307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (479, 1), (313571, 1)]) (.cons p2 (.cons p17 (.cons p479 (.cons p313571 .nil)))) (by decide +kernel)
private theorem p391387 : Nat.Prime 391387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 (.cons p43 .nil))))) (by decide +kernel)
private theorem p5106817577 : Nat.Prime 5106817577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (233, 1), (391387, 1)]) (.cons p2 (.cons p7 (.cons p233 (.cons p391387 .nil)))) (by decide +kernel)
private theorem row17864 : Covered 17864 17865 :=
  one (certified_pair (j:=17864) (d:=135) p5106817307 p5106817577 (by decide +kernel))
private theorem p32739673 : Nat.Prime 32739673 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (23, 1), (37, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p37 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p5107388989 : Nat.Prime 5107388989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (32739673, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p32739673 .nil)))) (by decide +kernel)
private theorem p11903 : Nat.Prime 11903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p541 .nil))) (by decide +kernel)
private theorem p2071123 : Nat.Prime 2071123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (11903, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p11903 .nil)))) (by decide +kernel)
private theorem p5107389319 : Nat.Prime 5107389319 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (137, 1), (2071123, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p2071123 .nil)))) (by decide +kernel)
private theorem row17865 : Covered 17865 17866 :=
  one (certified_pair (j:=17865) (d:=165) p5107388989 p5107389319 (by decide +kernel))
private theorem p2553980321 : Nat.Prime 2553980321 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (1231, 1), (12967, 1)]) (.cons p2 (.cons p5 (.cons p1231 (.cons p12967 .nil)))) (by decide +kernel)
private theorem p5107960643 : Nat.Prime 5107960643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2553980321, 1)]) (.cons p2 (.cons p2553980321 .nil)) (by decide +kernel)
private theorem p11401699 : Nat.Prime 11401699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (23, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p29 (.cons p37 .nil))))))) (by decide +kernel)
private theorem p5107961153 : Nat.Prime 5107961153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (11401699, 1)]) (.cons p2 (.cons p7 (.cons p11401699 .nil))) (by decide +kernel)
private theorem row17866 : Covered 17866 17867 :=
  one (certified_pair (j:=17866) (d:=255) p5107960643 p5107961153 (by decide +kernel))
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p1200313 : Nat.Prime 1200313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (5557, 1)]) (.cons p2 (.cons p3 (.cons p5557 .nil))) (by decide +kernel)
private theorem p134435057 : Nat.Prime 134435057 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1200313, 1)]) (.cons p2 (.cons p7 (.cons p1200313 .nil))) (by decide +kernel)
private theorem p5108532167 : Nat.Prime 5108532167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (134435057, 1)]) (.cons p2 (.cons p19 (.cons p134435057 .nil))) (by decide +kernel)
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p236069 : Nat.Prime 236069 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (8431, 1)]) (.cons p2 (.cons p7 (.cons p8431 .nil))) (by decide +kernel)
private theorem p255426659 : Nat.Prime 255426659 :=
  certified_prime (a:=2) (f:=[(2, 1), (541, 1), (236069, 1)]) (.cons p2 (.cons p541 (.cons p236069 .nil))) (by decide +kernel)
private theorem p5108533181 : Nat.Prime 5108533181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (255426659, 1)]) (.cons p2 (.cons p5 (.cons p255426659 .nil))) (by decide +kernel)
private theorem row17867 : Covered 17867 17868 :=
  one (certified_pair (j:=17867) (d:=507) p5108532167 p5108533181 (by decide +kernel))
private theorem p1013711 : Nat.Prime 1013711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (17, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p67 (.cons p89 .nil))))) (by decide +kernel)
private theorem p6082267 : Nat.Prime 6082267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1013711, 1)]) (.cons p2 (.cons p3 (.cons p1013711 .nil))) (by decide +kernel)
private theorem p5109104281 : Nat.Prime 5109104281 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (6082267, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6082267 .nil))))) (by decide +kernel)
private theorem p25803559 : Nat.Prime 25803559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (19, 4)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5109104683 : Nat.Prime 5109104683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (25803559, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p25803559 .nil)))) (by decide +kernel)
private theorem row17868 : Covered 17868 17869 :=
  one (certified_pair (j:=17868) (d:=201) p5109104281 p5109104683 (by decide +kernel))
private theorem p1629361 : Nat.Prime 1629361 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p73 .nil))))) (by decide +kernel)
private theorem p26069777 : Nat.Prime 26069777 :=
  certified_prime (a:=3) (f:=[(2, 4), (1629361, 1)]) (.cons p2 (.cons p1629361 .nil)) (by decide +kernel)
private theorem p364976879 : Nat.Prime 364976879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (26069777, 1)]) (.cons p2 (.cons p7 (.cons p26069777 .nil))) (by decide +kernel)
private theorem p5109676307 : Nat.Prime 5109676307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (364976879, 1)]) (.cons p2 (.cons p7 (.cons p364976879 .nil))) (by decide +kernel)
private theorem p1764391 : Nat.Prime 1764391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (103, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p571 .nil))))) (by decide +kernel)
private theorem p5109676337 : Nat.Prime 5109676337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (181, 1), (1764391, 1)]) (.cons p2 (.cons p181 (.cons p1764391 .nil))) (by decide +kernel)
private theorem row17869 : Covered 17869 17870 :=
  one (certified_pair (j:=17869) (d:=15) p5109676307 p5109676337 (by decide +kernel))
private theorem p7309 : Nat.Prime 7309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5110248149 : Nat.Prime 5110248149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (47, 1), (3719, 1), (7309, 1)]) (.cons p2 (.cons p47 (.cons p3719 (.cons p7309 .nil)))) (by decide +kernel)
private theorem p111092353 : Nat.Prime 111092353 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (7, 1), (37, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p1117 .nil))))) (by decide +kernel)
private theorem p5110248239 : Nat.Prime 5110248239 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (23, 1), (111092353, 1)]) (.cons p2 (.cons p23 (.cons p111092353 .nil))) (by decide +kernel)
private theorem row17870 : Covered 17870 17871 :=
  one (certified_pair (j:=17870) (d:=45) p5110248149 p5110248239 (by decide +kernel))
private theorem p12906107 : Nat.Prime 12906107 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (43, 1), (47, 1), (103, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p47 (.cons p103 .nil))))) (by decide +kernel)
private theorem p5110818373 : Nat.Prime 5110818373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (12906107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p12906107 .nil)))) (by decide +kernel)
private theorem p66103 : Nat.Prime 66103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p479 .nil)))) (by decide +kernel)
private theorem p2247503 : Nat.Prime 2247503 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (66103, 1)]) (.cons p2 (.cons p17 (.cons p66103 .nil))) (by decide +kernel)
private theorem p5110821823 : Nat.Prime 5110821823 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (379, 1), (2247503, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p2247503 .nil)))) (by decide +kernel)
private theorem row17871 : Covered 17871 17872 :=
  one (certified_pair (j:=17871) (d:=1725) p5110818373 p5110821823 (by decide +kernel))
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p5111391869 : Nat.Prime 5111391869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (29, 1), (53, 1), (6871, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p53 (.cons p6871 .nil))))) (by decide +kernel)
private theorem p284377 : Nat.Prime 284377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p5111392199 : Nat.Prime 5111392199 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (19, 1), (43, 1), (284377, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p43 (.cons p284377 .nil))))) (by decide +kernel)
private theorem row17872 : Covered 17872 17873 :=
  one (certified_pair (j:=17872) (d:=165) p5111391869 p5111392199 (by decide +kernel))
private theorem p70901 : Nat.Prime 70901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (709, 1)]) (.cons p2 (.cons p5 (.cons p709 .nil))) (by decide +kernel)
private theorem p3545051 : Nat.Prime 3545051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (70901, 1)]) (.cons p2 (.cons p5 (.cons p70901 .nil))) (by decide +kernel)
private theorem p5111963543 : Nat.Prime 5111963543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (103, 1), (3545051, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p3545051 .nil)))) (by decide +kernel)
private theorem p13523 : Nat.Prime 13523 :=
  certified_prime (a:=2) (f:=[(2, 1), (6761, 1)]) (.cons p2 (.cons p6761 .nil)) (by decide +kernel)
private theorem p5111964461 : Nat.Prime 5111964461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (461, 1), (13523, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p461 (.cons p13523 .nil))))) (by decide +kernel)
private theorem row17873 : Covered 17873 17874 :=
  one (certified_pair (j:=17873) (d:=459) p5111963543 p5111964461 (by decide +kernel))
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p38731331 : Nat.Prime 38731331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (79, 1), (4457, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79 (.cons p4457 .nil))))) (by decide +kernel)
private theorem p5112535693 : Nat.Prime 5112535693 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (38731331, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p38731331 .nil)))) (by decide +kernel)
private theorem p477361 : Nat.Prime 477361 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 3), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p5112536311 : Nat.Prime 5112536311 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (17, 1), (477361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p477361 .nil)))))) (by decide +kernel)
private theorem row17874 : Covered 17874 17875 :=
  one (certified_pair (j:=17874) (d:=309) p5112535693 p5112536311 (by decide +kernel))
private theorem p8941 : Nat.Prime 8941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p319569223 : Nat.Prime 319569223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (37, 1), (8941, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p37 (.cons p8941 .nil)))))) (by decide +kernel)
private theorem p5113107569 : Nat.Prime 5113107569 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (319569223, 1)]) (.cons p2 (.cons p319569223 .nil)) (by decide +kernel)
private theorem p33749 : Nat.Prime 33749 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p2556554249 : Nat.Prime 2556554249 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (557, 1), (33749, 1)]) (.cons p2 (.cons p17 (.cons p557 (.cons p33749 .nil)))) (by decide +kernel)
private theorem p5113108499 : Nat.Prime 5113108499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2556554249, 1)]) (.cons p2 (.cons p2556554249 .nil)) (by decide +kernel)
private theorem row17875 : Covered 17875 17876 :=
  one (certified_pair (j:=17875) (d:=465) p5113107569 p5113108499 (by decide +kernel))
private theorem p6146249 : Nat.Prime 6146249 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1), (1051, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p639209897 : Nat.Prime 639209897 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (6146249, 1)]) (.cons p2 (.cons p13 (.cons p6146249 .nil))) (by decide +kernel)
private theorem p5113679177 : Nat.Prime 5113679177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (639209897, 1)]) (.cons p2 (.cons p639209897 .nil)) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p5594837 : Nat.Prime 5594837 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (17, 1), (6329, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p6329 .nil)))) (by decide +kernel)
private theorem p5113681019 : Nat.Prime 5113681019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (457, 1), (5594837, 1)]) (.cons p2 (.cons p457 (.cons p5594837 .nil))) (by decide +kernel)
private theorem row17876 : Covered 17876 17877 :=
  one (certified_pair (j:=17876) (d:=921) p5113679177 p5113681019 (by decide +kernel))
private theorem p4177 : Nat.Prime 4177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p5114251969 : Nat.Prime 5114251969 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 6), (3, 1), (7, 1), (911, 1), (4177, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p911 (.cons p4177 .nil))))) (by decide +kernel)
private theorem p25667 : Nat.Prime 25667 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (313, 1)]) (.cons p2 (.cons p41 (.cons p313 .nil))) (by decide +kernel)
private theorem p5114252419 : Nat.Prime 5114252419 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (3019, 1), (25667, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3019 (.cons p25667 .nil))))) (by decide +kernel)
private theorem row17877 : Covered 17877 17878 :=
  one (certified_pair (j:=17877) (d:=225) p5114251969 p5114252419 (by decide +kernel))
private theorem p20962393 : Nat.Prime 20962393 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (11, 1), (271, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p271 (.cons p293 .nil))))) (by decide +kernel)
private theorem p5114823893 : Nat.Prime 5114823893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (20962393, 1)]) (.cons p2 (.cons p61 (.cons p20962393 .nil))) (by decide +kernel)
private theorem p2922757 : Nat.Prime 2922757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (151, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p5114824751 : Nat.Prime 5114824751 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 3), (7, 1), (2922757, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2922757 .nil)))) (by decide +kernel)
private theorem row17878 : Covered 17878 17879 :=
  one (certified_pair (j:=17878) (d:=429) p5114823893 p5114824751 (by decide +kernel))
private theorem p5560213 : Nat.Prime 5560213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (37, 1), (1789, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p1789 .nil))))) (by decide +kernel)
private theorem p22240853 : Nat.Prime 22240853 :=
  certified_prime (a:=2) (f:=[(2, 2), (5560213, 1)]) (.cons p2 (.cons p5560213 .nil)) (by decide +kernel)
private theorem p5115396191 : Nat.Prime 5115396191 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (22240853, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p22240853 .nil)))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p752707 : Nat.Prime 752707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (53, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p263 .nil)))) (by decide +kernel)
private theorem p5115396773 : Nat.Prime 5115396773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1699, 1), (752707, 1)]) (.cons p2 (.cons p1699 (.cons p752707 .nil))) (by decide +kernel)
private theorem row17879 : Covered 17879 17880 :=
  one (certified_pair (j:=17879) (d:=291) p5115396191 p5115396773 (by decide +kernel))
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p426330623 : Nat.Prime 426330623 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 2), (53, 1), (7603, 1)]) (.cons p2 (.cons p23 (.cons p53 (.cons p7603 .nil)))) (by decide +kernel)
private theorem p5115967477 : Nat.Prime 5115967477 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (426330623, 1)]) (.cons p2 (.cons p3 (.cons p426330623 .nil))) (by decide +kernel)
private theorem p8389 : Nat.Prime 8389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p234893 : Nat.Prime 234893 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (8389, 1)]) (.cons p2 (.cons p7 (.cons p8389 .nil))) (by decide +kernel)
private theorem p15502939 : Nat.Prime 15502939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (234893, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p234893 .nil)))) (by decide +kernel)
private theorem p5115969871 : Nat.Prime 5115969871 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (15502939, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p15502939 .nil))))) (by decide +kernel)
private theorem row17880 : Covered 17880 17881 :=
  one (certified_pair (j:=17880) (d:=1197) p5115967477 p5115969871 (by decide +kernel))
private theorem p304411 : Nat.Prime 304411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (73, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p139 .nil))))) (by decide +kernel)
private theorem p6697043 : Nat.Prime 6697043 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (304411, 1)]) (.cons p2 (.cons p11 (.cons p304411 .nil))) (by decide +kernel)
private theorem p5116540853 : Nat.Prime 5116540853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (191, 1), (6697043, 1)]) (.cons p2 (.cons p191 (.cons p6697043 .nil))) (by decide +kernel)
private theorem p15881 : Nat.Prime 15881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p397 .nil))) (by decide +kernel)
private theorem p14134091 : Nat.Prime 14134091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (89, 1), (15881, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p15881 .nil)))) (by decide +kernel)
private theorem p5116540943 : Nat.Prime 5116540943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (181, 1), (14134091, 1)]) (.cons p2 (.cons p181 (.cons p14134091 .nil))) (by decide +kernel)
private theorem row17881 : Covered 17881 17882 :=
  one (certified_pair (j:=17881) (d:=45) p5116540853 p5116540943 (by decide +kernel))
private theorem p12791 : Nat.Prime 12791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1279, 1)]) (.cons p2 (.cons p5 (.cons p1279 .nil))) (by decide +kernel)
private theorem p25583 : Nat.Prime 25583 :=
  certified_prime (a:=5) (f:=[(2, 1), (12791, 1)]) (.cons p2 (.cons p12791 .nil)) (by decide +kernel)
private theorem p3735119 : Nat.Prime 3735119 :=
  certified_prime (a:=11) (f:=[(2, 1), (73, 1), (25583, 1)]) (.cons p2 (.cons p73 (.cons p25583 .nil))) (by decide +kernel)
private theorem p5117113031 : Nat.Prime 5117113031 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (137, 1), (3735119, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p3735119 .nil)))) (by decide +kernel)
private theorem p16417 : Nat.Prime 16417 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p116298029 : Nat.Prime 116298029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (23, 1), (16417, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p16417 .nil))))) (by decide +kernel)
private theorem p5117113277 : Nat.Prime 5117113277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (116298029, 1)]) (.cons p2 (.cons p11 (.cons p116298029 .nil))) (by decide +kernel)
private theorem row17882 : Covered 17882 17883 :=
  one (certified_pair (j:=17882) (d:=123) p5117113031 p5117113277 (by decide +kernel))
private theorem p243421 : Nat.Prime 243421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (4057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4057 .nil)))) (by decide +kernel)
private theorem p2921053 : Nat.Prime 2921053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (243421, 1)]) (.cons p2 (.cons p3 (.cons p243421 .nil))) (by decide +kernel)
private theorem p5117684857 : Nat.Prime 5117684857 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (73, 1), (2921053, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p2921053 .nil)))) (by decide +kernel)
private theorem p27514441 : Nat.Prime 27514441 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 2), (5, 1), (23, 1), (3323, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p3323 .nil))))) (by decide +kernel)
private theorem p5117686027 : Nat.Prime 5117686027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (27514441, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p27514441 .nil)))) (by decide +kernel)
private theorem row17883 : Covered 17883 17884 :=
  one (certified_pair (j:=17883) (d:=585) p5117684857 p5117686027 (by decide +kernel))
private theorem p63978221 : Nat.Prime 63978221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (881, 1), (3631, 1)]) (.cons p2 (.cons p5 (.cons p881 (.cons p3631 .nil)))) (by decide +kernel)
private theorem p5118257681 : Nat.Prime 5118257681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (63978221, 1)]) (.cons p2 (.cons p5 (.cons p63978221 .nil))) (by decide +kernel)
private theorem p6427 : Nat.Prime 6427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7249657 : Nat.Prime 7249657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (6427, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p6427 .nil)))) (by decide +kernel)
private theorem p5118257843 : Nat.Prime 5118257843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (353, 1), (7249657, 1)]) (.cons p2 (.cons p353 (.cons p7249657 .nil))) (by decide +kernel)
private theorem row17884 : Covered 17884 17885 :=
  one (certified_pair (j:=17884) (d:=81) p5118257681 p5118257843 (by decide +kernel))
private theorem p5118829811 : Nat.Prime 5118829811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (277, 1), (1223, 1), (1511, 1)]) (.cons p2 (.cons p5 (.cons p277 (.cons p1223 (.cons p1511 .nil))))) (by decide +kernel)
private theorem p8951 : Nat.Prime 8951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p1235239 : Nat.Prime 1235239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (8951, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p8951 .nil)))) (by decide +kernel)
private theorem p5118830417 : Nat.Prime 5118830417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (37, 1), (1235239, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p1235239 .nil)))) (by decide +kernel)
private theorem row17885 : Covered 17885 17886 :=
  one (certified_pair (j:=17885) (d:=303) p5118829811 p5118830417 (by decide +kernel))
private theorem p9433 : Nat.Prime 9433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p22613 : Nat.Prime 22613 :=
  certified_prime (a:=2) (f:=[(2, 2), (5653, 1)]) (.cons p2 (.cons p5653 .nil)) (by decide +kernel)
private theorem p5119402297 : Nat.Prime 5119402297 :=
  certified_prime_with_fuel (fuel:=33) (a:=41) (f:=[(2, 3), (3, 1), (9433, 1), (22613, 1)]) (.cons p2 (.cons p3 (.cons p9433 (.cons p22613 .nil)))) (by decide +kernel)
private theorem p19597 : Nat.Prime 19597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p71 .nil)))) (by decide +kernel)
private theorem p5119402699 : Nat.Prime 5119402699 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 2), (23, 1), (631, 1), (19597, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p631 (.cons p19597 .nil))))) (by decide +kernel)
private theorem row17886 : Covered 17886 17887 :=
  one (certified_pair (j:=17886) (d:=201) p5119402297 p5119402699 (by decide +kernel))
private theorem p639677 : Nat.Prime 639677 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (23, 1), (409, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p409 .nil)))) (by decide +kernel)
private theorem p88275427 : Nat.Prime 88275427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (639677, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p639677 .nil)))) (by decide +kernel)
private theorem p5119974767 : Nat.Prime 5119974767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (88275427, 1)]) (.cons p2 (.cons p29 (.cons p88275427 .nil))) (by decide +kernel)
private theorem p195121 : Nat.Prime 195121 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 .nil)))) (by decide +kernel)
private theorem p255998753 : Nat.Prime 255998753 :=
  certified_prime (a:=3) (f:=[(2, 5), (41, 1), (195121, 1)]) (.cons p2 (.cons p41 (.cons p195121 .nil))) (by decide +kernel)
private theorem p5119975061 : Nat.Prime 5119975061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (255998753, 1)]) (.cons p2 (.cons p5 (.cons p255998753 .nil))) (by decide +kernel)
private theorem row17887 : Covered 17887 17888 :=
  one (certified_pair (j:=17887) (d:=147) p5119974767 p5119975061 (by decide +kernel))
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p6883 : Nat.Prime 6883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p619471 : Nat.Prime 619471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (6883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6883 .nil)))) (by decide +kernel)
private theorem p5120547287 : Nat.Prime 5120547287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4133, 1), (619471, 1)]) (.cons p2 (.cons p4133 (.cons p619471 .nil))) (by decide +kernel)
private theorem p30449 : Nat.Prime 30449 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (173, 1)]) (.cons p2 (.cons p11 (.cons p173 .nil))) (by decide +kernel)
private theorem p1280136859 : Nat.Prime 1280136859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (13, 1), (30449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p30449 .nil)))))) (by decide +kernel)
private theorem p5120547437 : Nat.Prime 5120547437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1280136859, 1)]) (.cons p2 (.cons p1280136859 .nil)) (by decide +kernel)
private theorem row17888 : Covered 17888 17889 :=
  one (certified_pair (j:=17888) (d:=75) p5120547287 p5120547437 (by decide +kernel))
private theorem p853519921 : Nat.Prime 853519921 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (271, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p271 (.cons p1193 .nil)))))) (by decide +kernel)
private theorem p5121119527 : Nat.Prime 5121119527 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (853519921, 1)]) (.cons p2 (.cons p3 (.cons p853519921 .nil))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p70237 : Nat.Prime 70237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1951, 1)]) (.cons p2 (.cons p3 (.cons p1951 .nil))) (by decide +kernel)
private theorem p426760013 : Nat.Prime 426760013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (31, 1), (70237, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p70237 .nil)))) (by decide +kernel)
private theorem p5121120157 : Nat.Prime 5121120157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (426760013, 1)]) (.cons p2 (.cons p3 (.cons p426760013 .nil))) (by decide +kernel)
private theorem row17889 : Covered 17889 17890 :=
  one (certified_pair (j:=17889) (d:=315) p5121119527 p5121120157 (by decide +kernel))
private theorem p53591 : Nat.Prime 53591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p233 .nil)))) (by decide +kernel)
private theorem p5121691871 : Nat.Prime 5121691871 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (503, 1), (53591, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p503 (.cons p53591 .nil))))) (by decide +kernel)
private theorem p2095619 : Nat.Prime 2095619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (181, 1), (827, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p827 .nil)))) (by decide +kernel)
private theorem p5121692837 : Nat.Prime 5121692837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (47, 1), (2095619, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p2095619 .nil)))) (by decide +kernel)
private theorem row17890 : Covered 17890 17891 :=
  one (certified_pair (j:=17890) (d:=483) p5121691871 p5121692837 (by decide +kernel))
private theorem p5122264727 : Nat.Prime 5122264727 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (23, 1), (31, 1), (41, 1), (79, 1), (1109, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p41 (.cons p79 (.cons p1109 .nil)))))) (by decide +kernel)
private theorem p13711 : Nat.Prime 13711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 .nil)))) (by decide +kernel)
private theorem p5122265069 : Nat.Prime 5122265069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (1583, 1), (13711, 1)]) (.cons p2 (.cons p59 (.cons p1583 (.cons p13711 .nil)))) (by decide +kernel)
private theorem row17891 : Covered 17891 17892 :=
  one (certified_pair (j:=17891) (d:=171) p5122264727 p5122265069 (by decide +kernel))
private theorem p408911 : Nat.Prime 408911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (103, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p397 .nil)))) (by decide +kernel)
private theorem p5122837009 : Nat.Prime 5122837009 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 3), (29, 1), (408911, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p408911 .nil)))) (by decide +kernel)
private theorem p496399 : Nat.Prime 496399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p223 .nil))))) (by decide +kernel)
private theorem p19855961 : Nat.Prime 19855961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (496399, 1)]) (.cons p2 (.cons p5 (.cons p496399 .nil))) (by decide +kernel)
private theorem p5122837939 : Nat.Prime 5122837939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (19855961, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p19855961 .nil)))) (by decide +kernel)
private theorem row17892 : Covered 17892 17893 :=
  one (certified_pair (j:=17892) (d:=465) p5122837009 p5122837939 (by decide +kernel))
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p138493 : Nat.Prime 138493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (3847, 1)]) (.cons p2 (.cons p3 (.cons p3847 .nil))) (by decide +kernel)
private theorem p5123410043 : Nat.Prime 5123410043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (53, 1), (349, 1), (138493, 1)]) (.cons p2 (.cons p53 (.cons p349 (.cons p138493 .nil)))) (by decide +kernel)
private theorem p128085253 : Nat.Prime 128085253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (389, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p389 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p5123410121 : Nat.Prime 5123410121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (128085253, 1)]) (.cons p2 (.cons p5 (.cons p128085253 .nil))) (by decide +kernel)
private theorem row17893 : Covered 17893 17894 :=
  one (certified_pair (j:=17893) (d:=39) p5123410043 p5123410121 (by decide +kernel))
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p57107 : Nat.Prime 57107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4079, 1)]) (.cons p2 (.cons p7 (.cons p4079 .nil))) (by decide +kernel)
private theorem p5123982683 : Nat.Prime 5123982683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (17, 1), (29, 1), (57107, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p29 (.cons p57107 .nil)))))) (by decide +kernel)
private theorem p5123982761 : Nat.Prime 5123982761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (53, 1), (89, 1), (2089, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 (.cons p89 (.cons p2089 .nil)))))) (by decide +kernel)
private theorem row17894 : Covered 17894 17895 :=
  one (certified_pair (j:=17894) (d:=39) p5123982683 p5123982761 (by decide +kernel))
private theorem p21727 : Nat.Prime 21727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p217271 : Nat.Prime 217271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (21727, 1)]) (.cons p2 (.cons p5 (.cons p21727 .nil))) (by decide +kernel)
private theorem p5124553807 : Nat.Prime 5124553807 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (3931, 1), (217271, 1)]) (.cons p2 (.cons p3 (.cons p3931 (.cons p217271 .nil)))) (by decide +kernel)
private theorem p769453 : Nat.Prime 769453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1733 .nil)))) (by decide +kernel)
private theorem p5124556981 : Nat.Prime 5124556981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (37, 1), (769453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p769453 .nil))))) (by decide +kernel)
private theorem row17895 : Covered 17895 17896 :=
  one (certified_pair (j:=17895) (d:=1587) p5124553807 p5124556981 (by decide +kernel))
private theorem p17903 : Nat.Prime 17903 :=
  certified_prime (a:=5) (f:=[(2, 1), (8951, 1)]) (.cons p2 (.cons p8951 .nil)) (by decide +kernel)
private theorem p45760069 : Nat.Prime 45760069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1), (17903, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p17903 .nil)))) (by decide +kernel)
private theorem p5125127729 : Nat.Prime 5125127729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (45760069, 1)]) (.cons p2 (.cons p7 (.cons p45760069 .nil))) (by decide +kernel)
private theorem p319681 : Nat.Prime 319681 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1918087 : Nat.Prime 1918087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (319681, 1)]) (.cons p2 (.cons p3 (.cons p319681 .nil))) (by decide +kernel)
private theorem p2562564233 : Nat.Prime 2562564233 :=
  certified_prime (a:=3) (f:=[(2, 3), (167, 1), (1918087, 1)]) (.cons p2 (.cons p167 (.cons p1918087 .nil))) (by decide +kernel)
private theorem p5125128467 : Nat.Prime 5125128467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2562564233, 1)]) (.cons p2 (.cons p2562564233 .nil)) (by decide +kernel)
private theorem row17896 : Covered 17896 17897 :=
  one (certified_pair (j:=17896) (d:=369) p5125127729 p5125128467 (by decide +kernel))
private theorem p78031 : Nat.Prime 78031 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10768279 : Nat.Prime 10768279 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (78031, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p78031 .nil)))) (by decide +kernel)
private theorem p366121487 : Nat.Prime 366121487 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (10768279, 1)]) (.cons p2 (.cons p17 (.cons p10768279 .nil))) (by decide +kernel)
private theorem p5125700819 : Nat.Prime 5125700819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (366121487, 1)]) (.cons p2 (.cons p7 (.cons p366121487 .nil))) (by decide +kernel)
private theorem p320356303 : Nat.Prime 320356303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (157, 1), (2557, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p157 (.cons p2557 .nil)))))) (by decide +kernel)
private theorem p5125700849 : Nat.Prime 5125700849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (320356303, 1)]) (.cons p2 (.cons p320356303 .nil)) (by decide +kernel)
private theorem row17897 : Covered 17897 17898 :=
  one (certified_pair (j:=17897) (d:=15) p5125700819 p5125700849 (by decide +kernel))
private theorem p227531 : Nat.Prime 227531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p373 .nil)))) (by decide +kernel)
private theorem p5126273431 : Nat.Prime 5126273431 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (751, 1), (227531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p751 (.cons p227531 .nil))))) (by decide +kernel)
private theorem p130201 : Nat.Prime 130201 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p5126273773 : Nat.Prime 5126273773 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (193, 1), (130201, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p193 (.cons p130201 .nil))))) (by decide +kernel)
private theorem row17898 : Covered 17898 17899 :=
  one (certified_pair (j:=17898) (d:=171) p5126273431 p5126273773 (by decide +kernel))
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p5126846381 : Nat.Prime 5126846381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (3557, 1), (3793, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p3557 (.cons p3793 .nil))))) (by decide +kernel)
private theorem p15551 : Nat.Prime 15551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p93307 : Nat.Prime 93307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (15551, 1)]) (.cons p2 (.cons p3 (.cons p15551 .nil))) (by decide +kernel)
private theorem p5126846423 : Nat.Prime 5126846423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (331, 1), (93307, 1)]) (.cons p2 (.cons p83 (.cons p331 (.cons p93307 .nil)))) (by decide +kernel)
private theorem row17899 : Covered 17899 17900 :=
  one (certified_pair (j:=17899) (d:=21) p5126846381 p5126846423 (by decide +kernel))
private theorem p1923263 : Nat.Prime 1923263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (87421, 1)]) (.cons p2 (.cons p11 (.cons p87421 .nil))) (by decide +kernel)
private theorem p5127419159 : Nat.Prime 5127419159 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (31, 1), (43, 1), (1923263, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p1923263 .nil)))) (by decide +kernel)
private theorem p1975123 : Nat.Prime 1975123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p557 .nil)))) (by decide +kernel)
private theorem p5127419309 : Nat.Prime 5127419309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (59, 1), (1975123, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p1975123 .nil)))) (by decide +kernel)
private theorem row17900 : Covered 17900 17901 :=
  one (certified_pair (j:=17900) (d:=75) p5127419159 p5127419309 (by decide +kernel))
private theorem p79187 : Nat.Prime 79187 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 2), (137, 1)]) (.cons p2 (.cons p17 (.cons p137 .nil))) (by decide +kernel)
private theorem p5127991747 : Nat.Prime 5127991747 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (251, 1), (79187, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p251 (.cons p79187 .nil))))) (by decide +kernel)
private theorem p5127992449 : Nat.Prime 5127992449 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 7), (3, 1), (139, 1), (191, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p191 (.cons p503 .nil))))) (by decide +kernel)
private theorem row17901 : Covered 17901 17902 :=
  one (certified_pair (j:=17901) (d:=351) p5127991747 p5127992449 (by decide +kernel))
private theorem p62543473 : Nat.Prime 62543473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (223, 1), (5843, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p5843 .nil)))) (by decide +kernel)
private theorem p5128564787 : Nat.Prime 5128564787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (62543473, 1)]) (.cons p2 (.cons p41 (.cons p62543473 .nil))) (by decide +kernel)
private theorem p52981 : Nat.Prime 52981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p883 .nil)))) (by decide +kernel)
private theorem p1165583 : Nat.Prime 1165583 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (52981, 1)]) (.cons p2 (.cons p11 (.cons p52981 .nil))) (by decide +kernel)
private theorem p5128565201 : Nat.Prime 5128565201 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 2), (11, 1), (1165583, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1165583 .nil)))) (by decide +kernel)
private theorem row17902 : Covered 17902 17903 :=
  one (certified_pair (j:=17902) (d:=207) p5128564787 p5128565201 (by decide +kernel))
private theorem p4032341 : Nat.Prime 4032341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 2), (1193, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p1282284439 : Nat.Prime 1282284439 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (53, 1), (4032341, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p4032341 .nil)))) (by decide +kernel)
private theorem p5129137757 : Nat.Prime 5129137757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1282284439, 1)]) (.cons p2 (.cons p1282284439 .nil)) (by decide +kernel)
private theorem p2306267 : Nat.Prime 2306267 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (5171, 1)]) (.cons p2 (.cons p223 (.cons p5171 .nil))) (by decide +kernel)
private theorem p18450137 : Nat.Prime 18450137 :=
  certified_prime (a:=3) (f:=[(2, 3), (2306267, 1)]) (.cons p2 (.cons p2306267 .nil)) (by decide +kernel)
private theorem p5129138087 : Nat.Prime 5129138087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (139, 1), (18450137, 1)]) (.cons p2 (.cons p139 (.cons p18450137 .nil))) (by decide +kernel)
private theorem row17903 : Covered 17903 17904 :=
  one (certified_pair (j:=17903) (d:=165) p5129137757 p5129138087 (by decide +kernel))
private theorem p42747589 : Nat.Prime 42747589 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 5), (13, 1), (17, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p199 .nil))))) (by decide +kernel)
private theorem p427475891 : Nat.Prime 427475891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (42747589, 1)]) (.cons p2 (.cons p5 (.cons p42747589 .nil))) (by decide +kernel)
private theorem p5129710693 : Nat.Prime 5129710693 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (427475891, 1)]) (.cons p2 (.cons p3 (.cons p427475891 .nil))) (by decide +kernel)
private theorem p5129711071 : Nat.Prime 5129711071 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (829, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p829 (.cons p1103 .nil))))))) (by decide +kernel)
private theorem row17904 : Covered 17904 17905 :=
  one (certified_pair (j:=17904) (d:=189) p5129710693 p5129711071 (by decide +kernel))
private theorem p2010299 : Nat.Prime 2010299 :=
  certified_prime (a:=2) (f:=[(2, 1), (199, 1), (5051, 1)]) (.cons p2 (.cons p199 (.cons p5051 .nil))) (by decide +kernel)
private theorem p5130283049 : Nat.Prime 5130283049 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (11, 1), (29, 1), (2010299, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p2010299 .nil)))) (by decide +kernel)
private theorem p5130284699 : Nat.Prime 5130284699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (101, 1), (193, 1), (1709, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p101 (.cons p193 (.cons p1709 .nil)))))) (by decide +kernel)
private theorem row17905 : Covered 17905 17906 :=
  one (certified_pair (j:=17905) (d:=825) p5130283049 p5130284699 (by decide +kernel))
private theorem p11608273 : Nat.Prime 11608273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (13, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p5130856667 : Nat.Prime 5130856667 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (11608273, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p11608273 .nil)))) (by decide +kernel)
private theorem p33029 : Nat.Prime 33029 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (359, 1)]) (.cons p2 (.cons p23 (.cons p359 .nil))) (by decide +kernel)
private theorem p33755639 : Nat.Prime 33755639 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (73, 1), (33029, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p33029 .nil)))) (by decide +kernel)
private theorem p5130857129 : Nat.Prime 5130857129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (33755639, 1)]) (.cons p2 (.cons p19 (.cons p33755639 .nil))) (by decide +kernel)
private theorem row17906 : Covered 17906 17907 :=
  one (certified_pair (j:=17906) (d:=231) p5130856667 p5130857129 (by decide +kernel))
private theorem p64381 : Nat.Prime 64381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p772573 : Nat.Prime 772573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (64381, 1)]) (.cons p2 (.cons p3 (.cons p64381 .nil))) (by decide +kernel)
private theorem p5131429867 : Nat.Prime 5131429867 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (41, 1), (772573, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p772573 .nil)))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p5131430041 : Nat.Prime 5131430041 :=
  certified_prime_with_fuel (fuel:=33) (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (709, 1), (5483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p709 (.cons p5483 .nil)))))) (by decide +kernel)
private theorem row17907 : Covered 17907 17908 :=
  one (certified_pair (j:=17907) (d:=87) p5131429867 p5131430041 (by decide +kernel))
private theorem p50591 : Nat.Prime 50591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (5059, 1)]) (.cons p2 (.cons p5 (.cons p5059 .nil))) (by decide +kernel)
private theorem p101183 : Nat.Prime 101183 :=
  certified_prime (a:=5) (f:=[(2, 1), (50591, 1)]) (.cons p2 (.cons p50591 .nil)) (by decide +kernel)
private theorem p5132001761 : Nat.Prime 5132001761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (317, 1), (101183, 1)]) (.cons p2 (.cons p5 (.cons p317 (.cons p101183 .nil)))) (by decide +kernel)
private theorem p101503 : Nat.Prime 101503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (5639, 1)]) (.cons p2 (.cons p3 (.cons p5639 .nil))) (by decide +kernel)
private theorem p406013 : Nat.Prime 406013 :=
  certified_prime (a:=2) (f:=[(2, 2), (101503, 1)]) (.cons p2 (.cons p101503 .nil)) (by decide +kernel)
private theorem p2566002161 : Nat.Prime 2566002161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (79, 1), (406013, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p406013 .nil)))) (by decide +kernel)
private theorem p5132004323 : Nat.Prime 5132004323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2566002161, 1)]) (.cons p2 (.cons p2566002161 .nil)) (by decide +kernel)
private theorem row17908 : Covered 17908 17909 :=
  one (certified_pair (j:=17908) (d:=1281) p5132001761 p5132004323 (by decide +kernel))
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5132575781 : Nat.Prime 5132575781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (1723, 1), (3169, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1723 (.cons p3169 .nil))))) (by decide +kernel)
private theorem p386431 : Nat.Prime 386431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1171 .nil))))) (by decide +kernel)
private theorem p5132576543 : Nat.Prime 5132576543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (229, 1), (386431, 1)]) (.cons p2 (.cons p29 (.cons p229 (.cons p386431 .nil)))) (by decide +kernel)
private theorem row17909 : Covered 17909 17910 :=
  one (certified_pair (j:=17909) (d:=381) p5132575781 p5132576543 (by decide +kernel))
private theorem p18959 : Nat.Prime 18959 :=
  certified_prime (a:=13) (f:=[(2, 1), (9479, 1)]) (.cons p2 (.cons p9479 .nil)) (by decide +kernel)
private theorem p5133149251 : Nat.Prime 5133149251 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (19, 2), (18959, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p18959 .nil))))) (by decide +kernel)
private theorem p16493 : Nat.Prime 16493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5133149377 : Nat.Prime 5133149377 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 1), (1621, 1), (16493, 1)]) (.cons p2 (.cons p3 (.cons p1621 (.cons p16493 .nil)))) (by decide +kernel)
private theorem row17910 : Covered 17910 17911 :=
  one (certified_pair (j:=17910) (d:=63) p5133149251 p5133149377 (by decide +kernel))
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p220369 : Nat.Prime 220369 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (4591, 1)]) (.cons p2 (.cons p3 (.cons p4591 .nil))) (by decide +kernel)
private theorem p881477 : Nat.Prime 881477 :=
  certified_prime (a:=2) (f:=[(2, 2), (220369, 1)]) (.cons p2 (.cons p220369 .nil)) (by decide +kernel)
private theorem p641715257 : Nat.Prime 641715257 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (881477, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p881477 .nil)))) (by decide +kernel)
private theorem p5133722057 : Nat.Prime 5133722057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (641715257, 1)]) (.cons p2 (.cons p641715257 .nil)) (by decide +kernel)
private theorem p10867 : Nat.Prime 10867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p1811 .nil))) (by decide +kernel)
private theorem p236207 : Nat.Prime 236207 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (1327, 1)]) (.cons p2 (.cons p89 (.cons p1327 .nil))) (by decide +kernel)
private theorem p5133722939 : Nat.Prime 5133722939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (10867, 1), (236207, 1)]) (.cons p2 (.cons p10867 (.cons p236207 .nil))) (by decide +kernel)
private theorem row17911 : Covered 17911 17912 :=
  one (certified_pair (j:=17911) (d:=441) p5133722057 p5133722939 (by decide +kernel))
private theorem p342469 : Nat.Prime 342469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p5134295249 : Nat.Prime 5134295249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (937, 1), (342469, 1)]) (.cons p2 (.cons p937 (.cons p342469 .nil))) (by decide +kernel)
private theorem p38896183 : Nat.Prime 38896183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (113, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p113 (.cons p1471 .nil))))) (by decide +kernel)
private theorem p233377099 : Nat.Prime 233377099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (38896183, 1)]) (.cons p2 (.cons p3 (.cons p38896183 .nil))) (by decide +kernel)
private theorem p5134296179 : Nat.Prime 5134296179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (233377099, 1)]) (.cons p2 (.cons p11 (.cons p233377099 .nil))) (by decide +kernel)
private theorem row17912 : Covered 17912 17913 :=
  one (certified_pair (j:=17912) (d:=465) p5134295249 p5134296179 (by decide +kernel))
private theorem p578251 : Nat.Prime 578251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 3), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p257 .nil)))) (by decide +kernel)
private theorem p5134868881 : Nat.Prime 5134868881 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (37, 1), (578251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p578251 .nil))))) (by decide +kernel)
private theorem p11159 : Nat.Prime 11159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (797, 1)]) (.cons p2 (.cons p7 (.cons p797 .nil))) (by decide +kernel)
private theorem p156227 : Nat.Prime 156227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11159, 1)]) (.cons p2 (.cons p7 (.cons p11159 .nil))) (by decide +kernel)
private theorem p855811507 : Nat.Prime 855811507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (83, 1), (156227, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p156227 .nil))))) (by decide +kernel)
private theorem p5134869043 : Nat.Prime 5134869043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (855811507, 1)]) (.cons p2 (.cons p3 (.cons p855811507 .nil))) (by decide +kernel)
private theorem row17913 : Covered 17913 17914 :=
  one (certified_pair (j:=17913) (d:=81) p5134868881 p5134869043 (by decide +kernel))
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p84229 : Nat.Prime 84229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7019, 1)]) (.cons p2 (.cons p3 (.cons p7019 .nil))) (by decide +kernel)
private theorem p5135442131 : Nat.Prime 5135442131 :=
  certified_prime_with_fuel (fuel:=33) (a:=18) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (67, 1), (84229, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p67 (.cons p84229 .nil)))))) (by decide +kernel)
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p5135442353 : Nat.Prime 5135442353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (151, 1), (433, 1), (4909, 1)]) (.cons p2 (.cons p151 (.cons p433 (.cons p4909 .nil)))) (by decide +kernel)
private theorem row17914 : Covered 17914 17915 :=
  one (certified_pair (j:=17914) (d:=111) p5135442131 p5135442353 (by decide +kernel))
private theorem p28081 : Nat.Prime 28081 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8705111 : Nat.Prime 8705111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (28081, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p28081 .nil)))) (by decide +kernel)
private theorem p5136015491 : Nat.Prime 5136015491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (8705111, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p8705111 .nil)))) (by decide +kernel)
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p426863 : Nat.Prime 426863 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (4027, 1)]) (.cons p2 (.cons p53 (.cons p4027 .nil))) (by decide +kernel)
private theorem p5136015617 : Nat.Prime 5136015617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (47, 1), (426863, 1)]) (.cons p2 (.cons p47 (.cons p426863 .nil))) (by decide +kernel)
private theorem row17915 : Covered 17915 17916 :=
  one (certified_pair (j:=17915) (d:=63) p5136015491 p5136015617 (by decide +kernel))
private theorem p323789 : Nat.Prime 323789 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (1327, 1)]) (.cons p2 (.cons p61 (.cons p1327 .nil))) (by decide +kernel)
private theorem p5136588697 : Nat.Prime 5136588697 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (661, 1), (323789, 1)]) (.cons p2 (.cons p3 (.cons p661 (.cons p323789 .nil)))) (by decide +kernel)
private theorem p9840209 : Nat.Prime 9840209 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (103, 1), (853, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p853 .nil)))) (by decide +kernel)
private theorem p5136589099 : Nat.Prime 5136589099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (29, 1), (9840209, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p9840209 .nil)))) (by decide +kernel)
private theorem row17916 : Covered 17916 17917 :=
  one (certified_pair (j:=17916) (d:=201) p5136588697 p5136589099 (by decide +kernel))
private theorem p11779 : Nat.Prime 11779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p151 .nil)))) (by decide +kernel)
private theorem p494719 : Nat.Prime 494719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (11779, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11779 .nil)))) (by decide +kernel)
private theorem p5137162097 : Nat.Prime 5137162097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (59, 1), (494719, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p494719 .nil)))) (by decide +kernel)
private theorem p5137162451 : Nat.Prime 5137162451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (7, 3), (59, 1), (5077, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p5077 .nil))))) (by decide +kernel)
private theorem row17917 : Covered 17917 17918 :=
  one (certified_pair (j:=17917) (d:=177) p5137162097 p5137162451 (by decide +kernel))
private theorem p40847 : Nat.Prime 40847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1571, 1)]) (.cons p2 (.cons p13 (.cons p1571 .nil))) (by decide +kernel)
private theorem p5137735661 : Nat.Prime 5137735661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (331, 1), (40847, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p331 (.cons p40847 .nil))))) (by decide +kernel)
private theorem p233533441 : Nat.Prime 233533441 :=
  certified_prime (a:=13) (f:=[(2, 12), (3, 2), (5, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p181 .nil))))) (by decide +kernel)
private theorem p5137735703 : Nat.Prime 5137735703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (233533441, 1)]) (.cons p2 (.cons p11 (.cons p233533441 .nil))) (by decide +kernel)
private theorem row17918 : Covered 17918 17919 :=
  one (certified_pair (j:=17918) (d:=21) p5137735661 p5137735703 (by decide +kernel))
private theorem p12373 : Nat.Prime 12373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p1031 .nil))) (by decide +kernel)
private theorem p34607 : Nat.Prime 34607 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 3), (13, 1)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p5138308933 : Nat.Prime 5138308933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (12373, 1), (34607, 1)]) (.cons p2 (.cons p3 (.cons p12373 (.cons p34607 .nil)))) (by decide +kernel)
private theorem p5138309311 : Nat.Prime 5138309311 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (79, 1), (163, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p79 (.cons p163 (.cons p283 .nil))))))) (by decide +kernel)
private theorem row17919 : Covered 17919 17920 :=
  one (certified_pair (j:=17919) (d:=189) p5138308933 p5138309311 (by decide +kernel))

theorem block17408 : Covered 17408 17920 :=
  (join (join (join (join (join (join (join (join (join row17408 row17409) (join row17410 row17411)) (join (join row17412 row17413) (join row17414 row17415))) (join (join (join row17416 row17417) (join row17418 row17419)) (join (join row17420 row17421) (join row17422 row17423)))) (join (join (join (join row17424 row17425) (join row17426 row17427)) (join (join row17428 row17429) (join row17430 row17431))) (join (join (join row17432 row17433) (join row17434 row17435)) (join (join row17436 row17437) (join row17438 row17439))))) (join (join (join (join (join row17440 row17441) (join row17442 row17443)) (join (join row17444 row17445) (join row17446 row17447))) (join (join (join row17448 row17449) (join row17450 row17451)) (join (join row17452 row17453) (join row17454 row17455)))) (join (join (join (join row17456 row17457) (join row17458 row17459)) (join (join row17460 row17461) (join row17462 row17463))) (join (join (join row17464 row17465) (join row17466 row17467)) (join (join row17468 row17469) (join row17470 row17471)))))) (join (join (join (join (join (join row17472 row17473) (join row17474 row17475)) (join (join row17476 row17477) (join row17478 row17479))) (join (join (join row17480 row17481) (join row17482 row17483)) (join (join row17484 row17485) (join row17486 row17487)))) (join (join (join (join row17488 row17489) (join row17490 row17491)) (join (join row17492 row17493) (join row17494 row17495))) (join (join (join row17496 row17497) (join row17498 row17499)) (join (join row17500 row17501) (join row17502 row17503))))) (join (join (join (join (join row17504 row17505) (join row17506 row17507)) (join (join row17508 row17509) (join row17510 row17511))) (join (join (join row17512 row17513) (join row17514 row17515)) (join (join row17516 row17517) (join row17518 row17519)))) (join (join (join (join row17520 row17521) (join row17522 row17523)) (join (join row17524 row17525) (join row17526 row17527))) (join (join (join row17528 row17529) (join row17530 row17531)) (join (join row17532 row17533) (join row17534 row17535))))))) (join (join (join (join (join (join (join row17536 row17537) (join row17538 row17539)) (join (join row17540 row17541) (join row17542 row17543))) (join (join (join row17544 row17545) (join row17546 row17547)) (join (join row17548 row17549) (join row17550 row17551)))) (join (join (join (join row17552 row17553) (join row17554 row17555)) (join (join row17556 row17557) (join row17558 row17559))) (join (join (join row17560 row17561) (join row17562 row17563)) (join (join row17564 row17565) (join row17566 row17567))))) (join (join (join (join (join row17568 row17569) (join row17570 row17571)) (join (join row17572 row17573) (join row17574 row17575))) (join (join (join row17576 row17577) (join row17578 row17579)) (join (join row17580 row17581) (join row17582 row17583)))) (join (join (join (join row17584 row17585) (join row17586 row17587)) (join (join row17588 row17589) (join row17590 row17591))) (join (join (join row17592 row17593) (join row17594 row17595)) (join (join row17596 row17597) (join row17598 row17599)))))) (join (join (join (join (join (join row17600 row17601) (join row17602 row17603)) (join (join row17604 row17605) (join row17606 row17607))) (join (join (join row17608 row17609) (join row17610 row17611)) (join (join row17612 row17613) (join row17614 row17615)))) (join (join (join (join row17616 row17617) (join row17618 row17619)) (join (join row17620 row17621) (join row17622 row17623))) (join (join (join row17624 row17625) (join row17626 row17627)) (join (join row17628 row17629) (join row17630 row17631))))) (join (join (join (join (join row17632 row17633) (join row17634 row17635)) (join (join row17636 row17637) (join row17638 row17639))) (join (join (join row17640 row17641) (join row17642 row17643)) (join (join row17644 row17645) (join row17646 row17647)))) (join (join (join (join row17648 row17649) (join row17650 row17651)) (join (join row17652 row17653) (join row17654 row17655))) (join (join (join row17656 row17657) (join row17658 row17659)) (join (join row17660 row17661) (join row17662 row17663)))))))) (join (join (join (join (join (join (join (join row17664 row17665) (join row17666 row17667)) (join (join row17668 row17669) (join row17670 row17671))) (join (join (join row17672 row17673) (join row17674 row17675)) (join (join row17676 row17677) (join row17678 row17679)))) (join (join (join (join row17680 row17681) (join row17682 row17683)) (join (join row17684 row17685) (join row17686 row17687))) (join (join (join row17688 row17689) (join row17690 row17691)) (join (join row17692 row17693) (join row17694 row17695))))) (join (join (join (join (join row17696 row17697) (join row17698 row17699)) (join (join row17700 row17701) (join row17702 row17703))) (join (join (join row17704 row17705) (join row17706 row17707)) (join (join row17708 row17709) (join row17710 row17711)))) (join (join (join (join row17712 row17713) (join row17714 row17715)) (join (join row17716 row17717) (join row17718 row17719))) (join (join (join row17720 row17721) (join row17722 row17723)) (join (join row17724 row17725) (join row17726 row17727)))))) (join (join (join (join (join (join row17728 row17729) (join row17730 row17731)) (join (join row17732 row17733) (join row17734 row17735))) (join (join (join row17736 row17737) (join row17738 row17739)) (join (join row17740 row17741) (join row17742 row17743)))) (join (join (join (join row17744 row17745) (join row17746 row17747)) (join (join row17748 row17749) (join row17750 row17751))) (join (join (join row17752 row17753) (join row17754 row17755)) (join (join row17756 row17757) (join row17758 row17759))))) (join (join (join (join (join row17760 row17761) (join row17762 row17763)) (join (join row17764 row17765) (join row17766 row17767))) (join (join (join row17768 row17769) (join row17770 row17771)) (join (join row17772 row17773) (join row17774 row17775)))) (join (join (join (join row17776 row17777) (join row17778 row17779)) (join (join row17780 row17781) (join row17782 row17783))) (join (join (join row17784 row17785) (join row17786 row17787)) (join (join row17788 row17789) (join row17790 row17791))))))) (join (join (join (join (join (join (join row17792 row17793) (join row17794 row17795)) (join (join row17796 row17797) (join row17798 row17799))) (join (join (join row17800 row17801) (join row17802 row17803)) (join (join row17804 row17805) (join row17806 row17807)))) (join (join (join (join row17808 row17809) (join row17810 row17811)) (join (join row17812 row17813) (join row17814 row17815))) (join (join (join row17816 row17817) (join row17818 row17819)) (join (join row17820 row17821) (join row17822 row17823))))) (join (join (join (join (join row17824 row17825) (join row17826 row17827)) (join (join row17828 row17829) (join row17830 row17831))) (join (join (join row17832 row17833) (join row17834 row17835)) (join (join row17836 row17837) (join row17838 row17839)))) (join (join (join (join row17840 row17841) (join row17842 row17843)) (join (join row17844 row17845) (join row17846 row17847))) (join (join (join row17848 row17849) (join row17850 row17851)) (join (join row17852 row17853) (join row17854 row17855)))))) (join (join (join (join (join (join row17856 row17857) (join row17858 row17859)) (join (join row17860 row17861) (join row17862 row17863))) (join (join (join row17864 row17865) (join row17866 row17867)) (join (join row17868 row17869) (join row17870 row17871)))) (join (join (join (join row17872 row17873) (join row17874 row17875)) (join (join row17876 row17877) (join row17878 row17879))) (join (join (join row17880 row17881) (join row17882 row17883)) (join (join row17884 row17885) (join row17886 row17887))))) (join (join (join (join (join row17888 row17889) (join row17890 row17891)) (join (join row17892 row17893) (join row17894 row17895))) (join (join (join row17896 row17897) (join row17898 row17899)) (join (join row17900 row17901) (join row17902 row17903)))) (join (join (join (join row17904 row17905) (join row17906 row17907)) (join (join row17908 row17909) (join row17910 row17911))) (join (join (join row17912 row17913) (join row17914 row17915)) (join (join row17916 row17917) (join row17918 row17919)))))))))

end Erdos470PrimePairs.Finite
