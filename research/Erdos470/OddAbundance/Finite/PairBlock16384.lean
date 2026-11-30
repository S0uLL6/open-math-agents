module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p9181 : Nat.Prime 9181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4295753177 : Nat.Prime 4295753177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (409, 1), (9181, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p409 (.cons p9181 .nil))))) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p4347929 : Nat.Prime 4347929 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (97, 1), (431, 1)]) (.cons p2 (.cons p13 (.cons p97 (.cons p431 .nil)))) (by decide +kernel)
private theorem p8695859 : Nat.Prime 8695859 :=
  certified_prime (a:=2) (f:=[(2, 1), (4347929, 1)]) (.cons p2 (.cons p4347929 .nil)) (by decide +kernel)
private theorem p4295754347 : Nat.Prime 4295754347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (8695859, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p8695859 .nil)))) (by decide +kernel)
private theorem row16384 : Covered 16384 16385 :=
  one (certified_pair (j:=16384) (d:=585) p4295753177 p4295754347 (by decide +kernel))
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p4296278057 : Nat.Prime 4296278057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 3), (421, 1), (3719, 1)]) (.cons p2 (.cons p7 (.cons p421 (.cons p3719 .nil)))) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p429627817 : Nat.Prime 429627817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (71, 1), (229, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p229 (.cons p367 .nil))))) (by decide +kernel)
private theorem p4296278171 : Nat.Prime 4296278171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (429627817, 1)]) (.cons p2 (.cons p5 (.cons p429627817 .nil))) (by decide +kernel)
private theorem row16385 : Covered 16385 16386 :=
  one (certified_pair (j:=16385) (d:=57) p4296278057 p4296278171 (by decide +kernel))
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4296802357 : Nat.Prime 4296802357 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 3), (7, 2), (11, 1), (223, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p223 (.cons p331 .nil)))))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p290993 : Nat.Prime 290993 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (1399, 1)]) (.cons p2 (.cons p13 (.cons p1399 .nil))) (by decide +kernel)
private theorem p4296802639 : Nat.Prime 4296802639 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (107, 1), (290993, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p107 (.cons p290993 .nil))))) (by decide +kernel)
private theorem row16386 : Covered 16386 16387 :=
  one (certified_pair (j:=16386) (d:=141) p4296802357 p4296802639 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p4297326851 : Nat.Prime 4297326851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (41, 1), (419, 1), (5003, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p419 (.cons p5003 .nil))))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p22367 : Nat.Prime 22367 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (211, 1)]) (.cons p2 (.cons p53 (.cons p211 .nil))) (by decide +kernel)
private theorem p4297326977 : Nat.Prime 4297326977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (19, 1), (79, 1), (22367, 1)]) (.cons p2 (.cons p19 (.cons p79 (.cons p22367 .nil)))) (by decide +kernel)
private theorem row16387 : Covered 16387 16388 :=
  one (certified_pair (j:=16387) (d:=63) p4297326851 p4297326977 (by decide +kernel))
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p2127649 : Nat.Prime 2127649 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (37, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p599 .nil)))) (by decide +kernel)
private theorem p4297850981 : Nat.Prime 4297850981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (101, 1), (2127649, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p2127649 .nil)))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p600091 : Nat.Prime 600091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (83, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p241 .nil))))) (by decide +kernel)
private theorem p4297851743 : Nat.Prime 4297851743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3581, 1), (600091, 1)]) (.cons p2 (.cons p3581 (.cons p600091 .nil))) (by decide +kernel)
private theorem row16388 : Covered 16388 16389 :=
  one (certified_pair (j:=16388) (d:=381) p4297850981 p4297851743 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p6029 : Nat.Prime 6029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p4298375551 : Nat.Prime 4298375551 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (5, 2), (7, 2), (97, 1), (6029, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p97 (.cons p6029 .nil)))))) (by decide +kernel)
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p136769 : Nat.Prime 136769 :=
  certified_prime (a:=3) (f:=[(2, 6), (2137, 1)]) (.cons p2 (.cons p2137 .nil)) (by decide +kernel)
private theorem p4298376133 : Nat.Prime 4298376133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (97, 1), (136769, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p136769 .nil)))) (by decide +kernel)
private theorem row16389 : Covered 16389 16390 :=
  one (certified_pair (j:=16389) (d:=291) p4298375551 p4298376133 (by decide +kernel))
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p49727 : Nat.Prime 49727 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 2), (47, 1)]) (.cons p2 (.cons p23 (.cons p47 .nil))) (by decide +kernel)
private theorem p4298899151 : Nat.Prime 4298899151 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 2), (7, 1), (13, 1), (19, 1), (49727, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19 (.cons p49727 .nil)))))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p17618449 : Nat.Prime 17618449 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (283, 1), (1297, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p1297 .nil)))) (by decide +kernel)
private theorem p4298901557 : Nat.Prime 4298901557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (17618449, 1)]) (.cons p2 (.cons p61 (.cons p17618449 .nil))) (by decide +kernel)
private theorem row16390 : Covered 16390 16391 :=
  one (certified_pair (j:=16390) (d:=1203) p4298899151 p4298901557 (by decide +kernel))
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p4299424739 : Nat.Prime 4299424739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 3), (41, 1), (71, 1), (2153, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p71 (.cons p2153 .nil))))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p19597 : Nat.Prime 19597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p71 .nil)))) (by decide +kernel)
private theorem p134357033 : Nat.Prime 134357033 :=
  certified_prime (a:=3) (f:=[(2, 3), (857, 1), (19597, 1)]) (.cons p2 (.cons p857 (.cons p19597 .nil))) (by decide +kernel)
private theorem p4299425057 : Nat.Prime 4299425057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (134357033, 1)]) (.cons p2 (.cons p134357033 .nil)) (by decide +kernel)
private theorem row16391 : Covered 16391 16392 :=
  one (certified_pair (j:=16391) (d:=159) p4299424739 p4299425057 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2462743 : Nat.Prime 2462743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p379 .nil)))) (by decide +kernel)
private theorem p4299949279 : Nat.Prime 4299949279 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (97, 1), (2462743, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p2462743 .nil)))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4299949669 : Nat.Prime 4299949669 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 1), (7, 1), (181, 1), (277, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 (.cons p277 (.cons p1021 .nil)))))) (by decide +kernel)
private theorem row16392 : Covered 16392 16393 :=
  one (certified_pair (j:=16392) (d:=195) p4299949279 p4299949669 (by decide +kernel))
private theorem p5381 : Nat.Prime 5381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p199799 : Nat.Prime 199799 :=
  certified_prime (a:=13) (f:=[(2, 1), (283, 1), (353, 1)]) (.cons p2 (.cons p283 (.cons p353 .nil))) (by decide +kernel)
private theorem p4300473677 : Nat.Prime 4300473677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5381, 1), (199799, 1)]) (.cons p2 (.cons p5381 (.cons p199799 .nil))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p103811 : Nat.Prime 103811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (1483, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1483 .nil)))) (by decide +kernel)
private theorem p4300474487 : Nat.Prime 4300474487 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (7, 1), (11, 1), (269, 1), (103811, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p269 (.cons p103811 .nil))))) (by decide +kernel)
private theorem row16393 : Covered 16393 16394 :=
  one (certified_pair (j:=16393) (d:=405) p4300473677 p4300474487 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p59736091 : Nat.Prime 59736091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (479, 1), (4157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p479 (.cons p4157 .nil))))) (by decide +kernel)
private theorem p1075249639 : Nat.Prime 1075249639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59736091, 1)]) (.cons p2 (.cons p3 (.cons p59736091 .nil))) (by decide +kernel)
private theorem p4300998557 : Nat.Prime 4300998557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1075249639, 1)]) (.cons p2 (.cons p1075249639 .nil)) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p16253 : Nat.Prime 16253 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (239, 1)]) (.cons p2 (.cons p17 (.cons p239 .nil))) (by decide +kernel)
private theorem p2150499443 : Nat.Prime 2150499443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (727, 1), (16253, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p727 (.cons p16253 .nil))))) (by decide +kernel)
private theorem p4300998887 : Nat.Prime 4300998887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2150499443, 1)]) (.cons p2 (.cons p2150499443 .nil)) (by decide +kernel)
private theorem row16394 : Covered 16394 16395 :=
  one (certified_pair (j:=16394) (d:=165) p4300998557 p4300998887 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p77977 : Nat.Prime 77977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (19, 2)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p4301523229 : Nat.Prime 4301523229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (4597, 1), (77977, 1)]) (.cons p2 (.cons p3 (.cons p4597 (.cons p77977 .nil)))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p238973531 : Nat.Prime 238973531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (113, 1), (2897, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p113 (.cons p2897 .nil))))) (by decide +kernel)
private theorem p4301523559 : Nat.Prime 4301523559 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 2), (238973531, 1)]) (.cons p2 (.cons p3 (.cons p238973531 .nil))) (by decide +kernel)
private theorem row16395 : Covered 16395 16396 :=
  one (certified_pair (j:=16395) (d:=165) p4301523229 p4301523559 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p136973 : Nat.Prime 136973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (283, 1)]) (.cons p2 (.cons p11 (.cons p283 .nil))) (by decide +kernel)
private theorem p2151023993 : Nat.Prime 2151023993 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (151, 1), (136973, 1)]) (.cons p2 (.cons p13 (.cons p151 (.cons p136973 .nil)))) (by decide +kernel)
private theorem p4302047987 : Nat.Prime 4302047987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2151023993, 1)]) (.cons p2 (.cons p2151023993 .nil)) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p13397 : Nat.Prime 13397 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (197, 1)]) (.cons p2 (.cons p17 (.cons p197 .nil))) (by decide +kernel)
private theorem p1205731 : Nat.Prime 1205731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13397 .nil)))) (by decide +kernel)
private theorem p4302048209 : Nat.Prime 4302048209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (223, 1), (1205731, 1)]) (.cons p2 (.cons p223 (.cons p1205731 .nil))) (by decide +kernel)
private theorem row16396 : Covered 16396 16397 :=
  one (certified_pair (j:=16396) (d:=111) p4302047987 p4302048209 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p24391 : Nat.Prime 24391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 .nil)))) (by decide +kernel)
private theorem p430257241 : Nat.Prime 430257241 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (7, 2), (24391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p24391 .nil))))) (by decide +kernel)
private theorem p4302572411 : Nat.Prime 4302572411 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (430257241, 1)]) (.cons p2 (.cons p5 (.cons p430257241 .nil))) (by decide +kernel)
private theorem p341041 : Nat.Prime 341041 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p4302573257 : Nat.Prime 4302573257 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (19, 1), (83, 1), (341041, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p341041 .nil)))) (by decide +kernel)
private theorem row16397 : Covered 16397 16398 :=
  one (certified_pair (j:=16397) (d:=423) p4302572411 p4302573257 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p179295733 : Nat.Prime 179295733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (71, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p71 (.cons p911 .nil)))))) (by decide +kernel)
private theorem p4303097593 : Nat.Prime 4303097593 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (179295733, 1)]) (.cons p2 (.cons p3 (.cons p179295733 .nil))) (by decide +kernel)
private theorem p259379 : Nat.Prime 259379 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (97, 1), (191, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p191 .nil)))) (by decide +kernel)
private theorem p4303097611 : Nat.Prime 4303097611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (79, 1), (259379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 (.cons p259379 .nil)))))) (by decide +kernel)
private theorem row16398 : Covered 16398 16399 :=
  one (certified_pair (j:=16398) (d:=9) p4303097593 p4303097611 (by decide +kernel))
private theorem p59357 : Nat.Prime 59357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2136853 : Nat.Prime 2136853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (59357, 1)]) (.cons p2 (.cons p3 (.cons p59357 .nil))) (by decide +kernel)
private theorem p4303621943 : Nat.Prime 4303621943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (53, 1), (2136853, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p2136853 .nil)))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p82889 : Nat.Prime 82889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (797, 1)]) (.cons p2 (.cons p13 (.cons p797 .nil))) (by decide +kernel)
private theorem p165779 : Nat.Prime 165779 :=
  certified_prime (a:=2) (f:=[(2, 1), (82889, 1)]) (.cons p2 (.cons p82889 .nil)) (by decide +kernel)
private theorem p215181143 : Nat.Prime 215181143 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (59, 1), (165779, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p165779 .nil)))) (by decide +kernel)
private theorem p4303622861 : Nat.Prime 4303622861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (215181143, 1)]) (.cons p2 (.cons p5 (.cons p215181143 .nil))) (by decide +kernel)
private theorem row16399 : Covered 16399 16400 :=
  one (certified_pair (j:=16399) (d:=459) p4303621943 p4303622861 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p18311 : Nat.Prime 18311 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1831, 1)]) (.cons p2 (.cons p5 (.cons p1831 .nil))) (by decide +kernel)
private theorem p117529 : Nat.Prime 117529 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (59, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p83 .nil)))) (by decide +kernel)
private theorem p4304147039 : Nat.Prime 4304147039 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (18311, 1), (117529, 1)]) (.cons p2 (.cons p18311 (.cons p117529 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p153719551 : Nat.Prime 153719551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (113, 1), (3023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p3023 .nil))))) (by decide +kernel)
private theorem p4304147429 : Nat.Prime 4304147429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (153719551, 1)]) (.cons p2 (.cons p7 (.cons p153719551 .nil))) (by decide +kernel)
private theorem row16400 : Covered 16400 16401 :=
  one (certified_pair (j:=16400) (d:=195) p4304147039 p4304147429 (by decide +kernel))
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p4304670817 : Nat.Prime 4304670817 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 5), (3, 1), (79, 1), (113, 1), (5023, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p113 (.cons p5023 .nil))))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p9209 : Nat.Prime 9209 :=
  certified_prime (a:=3) (f:=[(2, 3), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p25969 : Nat.Prime 25969 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p4304673379 : Nat.Prime 4304673379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (9209, 1), (25969, 1)]) (.cons p2 (.cons p3 (.cons p9209 (.cons p25969 .nil)))) (by decide +kernel)
private theorem row16401 : Covered 16401 16402 :=
  one (certified_pair (j:=16401) (d:=1281) p4304670817 p4304673379 (by decide +kernel))
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p206623 : Nat.Prime 206623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p883 .nil)))) (by decide +kernel)
private theorem p4305196829 : Nat.Prime 4305196829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5209, 1), (206623, 1)]) (.cons p2 (.cons p5209 (.cons p206623 .nil))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p152267 : Nat.Prime 152267 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (4007, 1)]) (.cons p2 (.cons p19 (.cons p4007 .nil))) (by decide +kernel)
private theorem p4305197159 : Nat.Prime 4305197159 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (67, 1), (211, 1), (152267, 1)]) (.cons p2 (.cons p67 (.cons p211 (.cons p152267 .nil)))) (by decide +kernel)
private theorem row16402 : Covered 16402 16403 :=
  one (certified_pair (j:=16402) (d:=165) p4305196829 p4305197159 (by decide +kernel))
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p181141 : Nat.Prime 181141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (3019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3019 .nil)))) (by decide +kernel)
private theorem p4305721571 : Nat.Prime 4305721571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (2377, 1), (181141, 1)]) (.cons p2 (.cons p5 (.cons p2377 (.cons p181141 .nil)))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4305722273 : Nat.Prime 4305722273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (251, 1), (661, 1), (811, 1)]) (.cons p2 (.cons p251 (.cons p661 (.cons p811 .nil)))) (by decide +kernel)
private theorem row16403 : Covered 16403 16404 :=
  one (certified_pair (j:=16403) (d:=351) p4305721571 p4305722273 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p59119 : Nat.Prime 59119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p167 .nil)))) (by decide +kernel)
private theorem p236477 : Nat.Prime 236477 :=
  certified_prime (a:=2) (f:=[(2, 2), (59119, 1)]) (.cons p2 (.cons p59119 .nil)) (by decide +kernel)
private theorem p4306246171 : Nat.Prime 4306246171 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (607, 1), (236477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p607 (.cons p236477 .nil))))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p20233 : Nat.Prime 20233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p242797 : Nat.Prime 242797 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (20233, 1)]) (.cons p2 (.cons p3 (.cons p20233 .nil))) (by decide +kernel)
private theorem p4306247593 : Nat.Prime 4306247593 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (739, 1), (242797, 1)]) (.cons p2 (.cons p3 (.cons p739 (.cons p242797 .nil)))) (by decide +kernel)
private theorem row16404 : Covered 16404 16405 :=
  one (certified_pair (j:=16404) (d:=711) p4306246171 p4306247593 (by decide +kernel))
private theorem p33703 : Nat.Prime 33703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p137 .nil)))) (by decide +kernel)
private theorem p4306771559 : Nat.Prime 4306771559 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (181, 1), (353, 1), (33703, 1)]) (.cons p2 (.cons p181 (.cons p353 (.cons p33703 .nil)))) (by decide +kernel)
private theorem p351401 : Nat.Prime 351401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p251 .nil)))) (by decide +kernel)
private theorem p2811209 : Nat.Prime 2811209 :=
  certified_prime (a:=3) (f:=[(2, 3), (351401, 1)]) (.cons p2 (.cons p351401 .nil)) (by decide +kernel)
private theorem p4306772189 : Nat.Prime 4306772189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (383, 1), (2811209, 1)]) (.cons p2 (.cons p383 (.cons p2811209 .nil))) (by decide +kernel)
private theorem row16405 : Covered 16405 16406 :=
  one (certified_pair (j:=16405) (d:=315) p4306771559 p4306772189 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p14783 : Nat.Prime 14783 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (389, 1)]) (.cons p2 (.cons p19 (.cons p389 .nil))) (by decide +kernel)
private theorem p1271339 : Nat.Prime 1271339 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (14783, 1)]) (.cons p2 (.cons p43 (.cons p14783 .nil))) (by decide +kernel)
private theorem p307664039 : Nat.Prime 307664039 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 2), (1271339, 1)]) (.cons p2 (.cons p11 (.cons p1271339 .nil))) (by decide +kernel)
private theorem p4307296547 : Nat.Prime 4307296547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (307664039, 1)]) (.cons p2 (.cons p7 (.cons p307664039 .nil))) (by decide +kernel)
private theorem p6971 : Nat.Prime 6971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p19309 : Nat.Prime 19309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p1609 .nil))) (by decide +kernel)
private theorem p4307297249 : Nat.Prime 4307297249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (6971, 1), (19309, 1)]) (.cons p2 (.cons p6971 (.cons p19309 .nil))) (by decide +kernel)
private theorem row16406 : Covered 16406 16407 :=
  one (certified_pair (j:=16406) (d:=351) p4307296547 p4307297249 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p4307821897 : Nat.Prime 4307821897 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (907, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p907 (.cons p1663 .nil)))))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7793 : Nat.Prime 7793 :=
  certified_prime (a:=3) (f:=[(2, 4), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p576683 : Nat.Prime 576683 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (7793, 1)]) (.cons p2 (.cons p37 (.cons p7793 .nil))) (by decide +kernel)
private theorem p4307822011 : Nat.Prime 4307822011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (83, 1), (576683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p576683 .nil))))) (by decide +kernel)
private theorem row16407 : Covered 16407 16408 :=
  one (certified_pair (j:=16407) (d:=57) p4307821897 p4307822011 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p54193 : Nat.Prime 54193 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p1129 .nil))) (by decide +kernel)
private theorem p1625791 : Nat.Prime 1625791 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (54193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p54193 .nil)))) (by decide +kernel)
private theorem p4308346151 : Nat.Prime 4308346151 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (53, 1), (1625791, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1625791 .nil)))) (by decide +kernel)
private theorem p594091 : Nat.Prime 594091 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p4308347933 : Nat.Prime 4308347933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (37, 1), (594091, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p594091 .nil)))) (by decide +kernel)
private theorem row16408 : Covered 16408 16409 :=
  one (certified_pair (j:=16408) (d:=891) p4308346151 p4308347933 (by decide +kernel))
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4343621 : Nat.Prime 4343621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (7489, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p7489 .nil)))) (by decide +kernel)
private theorem p4308872033 : Nat.Prime 4308872033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (31, 1), (4343621, 1)]) (.cons p2 (.cons p31 (.cons p4343621 .nil))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p430887229 : Nat.Prime 430887229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (257, 1), (4507, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p257 (.cons p4507 .nil))))) (by decide +kernel)
private theorem p4308872291 : Nat.Prime 4308872291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (430887229, 1)]) (.cons p2 (.cons p5 (.cons p430887229 .nil))) (by decide +kernel)
private theorem row16409 : Covered 16409 16410 :=
  one (certified_pair (j:=16409) (d:=129) p4308872033 p4308872291 (by decide +kernel))
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p4309396501 : Nat.Prime 4309396501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (607, 1), (4733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p607 (.cons p4733 .nil))))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p10247 : Nat.Prime 10247 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (109, 1)]) (.cons p2 (.cons p47 (.cons p109 .nil))) (by decide +kernel)
private theorem p2418293 : Nat.Prime 2418293 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (10247, 1)]) (.cons p2 (.cons p59 (.cons p10247 .nil))) (by decide +kernel)
private theorem p4309398127 : Nat.Prime 4309398127 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 4), (11, 1), (2418293, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2418293 .nil)))) (by decide +kernel)
private theorem row16410 : Covered 16410 16411 :=
  one (certified_pair (j:=16410) (d:=813) p4309396501 p4309398127 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p11108047 : Nat.Prime 11108047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (139, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p139 (.cons p701 .nil))))) (by decide +kernel)
private theorem p4309922237 : Nat.Prime 4309922237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (97, 1), (11108047, 1)]) (.cons p2 (.cons p97 (.cons p11108047 .nil))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p21107 : Nat.Prime 21107 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (173, 1)]) (.cons p2 (.cons p61 (.cons p173 .nil))) (by decide +kernel)
private theorem p4309922759 : Nat.Prime 4309922759 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (23, 2), (193, 1), (21107, 1)]) (.cons p2 (.cons p23 (.cons p193 (.cons p21107 .nil)))) (by decide +kernel)
private theorem row16411 : Covered 16411 16412 :=
  one (certified_pair (j:=16411) (d:=261) p4309922237 p4309922759 (by decide +kernel))
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p1914053 : Nat.Prime 1914053 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (197, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p197 (.cons p347 .nil)))) (by decide +kernel)
private theorem p4310447357 : Nat.Prime 4310447357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (563, 1), (1914053, 1)]) (.cons p2 (.cons p563 (.cons p1914053 .nil))) (by decide +kernel)
private theorem p10273 : Nat.Prime 10273 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p41959 : Nat.Prime 41959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4310448071 : Nat.Prime 4310448071 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (10273, 1), (41959, 1)]) (.cons p2 (.cons p5 (.cons p10273 (.cons p41959 .nil)))) (by decide +kernel)
private theorem row16412 : Covered 16412 16413 :=
  one (certified_pair (j:=16412) (d:=357) p4310447357 p4310448071 (by decide +kernel))
private theorem p21661 : Nat.Prime 21661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4310972221 : Nat.Prime 4310972221 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (107, 1), (21661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p107 (.cons p21661 .nil)))))) (by decide +kernel)
private theorem p83653 : Nat.Prime 83653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (6971, 1)]) (.cons p2 (.cons p3 (.cons p6971 .nil))) (by decide +kernel)
private theorem p4310973703 : Nat.Prime 4310973703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (409, 1), (83653, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p409 (.cons p83653 .nil))))) (by decide +kernel)
private theorem row16413 : Covered 16413 16414 :=
  one (certified_pair (j:=16413) (d:=741) p4310972221 p4310973703 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p1344821 : Nat.Prime 1344821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (3539, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p3539 .nil)))) (by decide +kernel)
private theorem p4311496127 : Nat.Prime 4311496127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (229, 1), (1344821, 1)]) (.cons p2 (.cons p7 (.cons p229 (.cons p1344821 .nil)))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p35461 : Nat.Prime 35461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p425533 : Nat.Prime 425533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (35461, 1)]) (.cons p2 (.cons p3 (.cons p35461 .nil))) (by decide +kernel)
private theorem p4311500357 : Nat.Prime 4311500357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (149, 1), (425533, 1)]) (.cons p2 (.cons p17 (.cons p149 (.cons p425533 .nil)))) (by decide +kernel)
private theorem row16414 : Covered 16414 16415 :=
  one (certified_pair (j:=16414) (d:=2115) p4311496127 p4311500357 (by decide +kernel))
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p3460693 : Nat.Prime 3460693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (173, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p1667 .nil)))) (by decide +kernel)
private theorem p4312023479 : Nat.Prime 4312023479 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (7, 1), (89, 1), (3460693, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p3460693 .nil)))) (by decide +kernel)
private theorem p125803 : Nat.Prime 125803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p241 .nil)))) (by decide +kernel)
private theorem p4312023629 : Nat.Prime 4312023629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (41, 1), (125803, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p41 (.cons p125803 .nil))))) (by decide +kernel)
private theorem row16415 : Covered 16415 16416 :=
  one (certified_pair (j:=16415) (d:=75) p4312023479 p4312023629 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p340321 : Nat.Prime 340321 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p709 .nil)))) (by decide +kernel)
private theorem p4083853 : Nat.Prime 4083853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (340321, 1)]) (.cons p2 (.cons p3 (.cons p340321 .nil))) (by decide +kernel)
private theorem p89844767 : Nat.Prime 89844767 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4083853, 1)]) (.cons p2 (.cons p11 (.cons p4083853 .nil))) (by decide +kernel)
private theorem p4312548817 : Nat.Prime 4312548817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (89844767, 1)]) (.cons p2 (.cons p3 (.cons p89844767 .nil))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p23251 : Nat.Prime 23251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4312548979 : Nat.Prime 4312548979 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (1627, 1), (23251, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1627 (.cons p23251 .nil))))) (by decide +kernel)
private theorem row16416 : Covered 16416 16417 :=
  one (certified_pair (j:=16416) (d:=81) p4312548817 p4312548979 (by decide +kernel))
private theorem p26399 : Nat.Prime 26399 :=
  certified_prime (a:=7) (f:=[(2, 1), (67, 1), (197, 1)]) (.cons p2 (.cons p67 (.cons p197 .nil))) (by decide +kernel)
private theorem p791971 : Nat.Prime 791971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (26399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p26399 .nil)))) (by decide +kernel)
private theorem p4313074067 : Nat.Prime 4313074067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (389, 1), (791971, 1)]) (.cons p2 (.cons p7 (.cons p389 (.cons p791971 .nil)))) (by decide +kernel)
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p19843 : Nat.Prime 19843 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (3307, 1)]) (.cons p2 (.cons p3 (.cons p3307 .nil))) (by decide +kernel)
private theorem p4313074481 : Nat.Prime 4313074481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (13, 1), (19, 1), (19843, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p19 (.cons p19843 .nil)))))) (by decide +kernel)
private theorem row16417 : Covered 16417 16418 :=
  one (certified_pair (j:=16417) (d:=207) p4313074067 p4313074481 (by decide +kernel))
private theorem p4313599313 : Nat.Prime 4313599313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (17, 1), (89, 1), (97, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p89 (.cons p97 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p187141 : Nat.Prime 187141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (3119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3119 .nil)))) (by decide +kernel)
private theorem p4313600051 : Nat.Prime 4313600051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (461, 1), (187141, 1)]) (.cons p2 (.cons p5 (.cons p461 (.cons p187141 .nil)))) (by decide +kernel)
private theorem row16418 : Covered 16418 16419 :=
  one (certified_pair (j:=16418) (d:=369) p4313599313 p4313600051 (by decide +kernel))
private theorem p22469401 : Nat.Prime 22469401 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (5, 2), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p73 .nil))))) (by decide +kernel)
private theorem p4314124993 : Nat.Prime 4314124993 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 6), (3, 1), (22469401, 1)]) (.cons p2 (.cons p3 (.cons p22469401 .nil))) (by decide +kernel)
private theorem p7639 : Nat.Prime 7639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4314125251 : Nat.Prime 4314125251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 3), (251, 1), (7639, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 (.cons p7639 .nil))))) (by decide +kernel)
private theorem row16419 : Covered 16419 16420 :=
  one (certified_pair (j:=16419) (d:=129) p4314124993 p4314125251 (by decide +kernel))
private theorem p38201 : Nat.Prime 38201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p56473 : Nat.Prime 56473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p181 .nil)))) (by decide +kernel)
private theorem p4314650147 : Nat.Prime 4314650147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (38201, 1), (56473, 1)]) (.cons p2 (.cons p38201 (.cons p56473 .nil))) (by decide +kernel)
private theorem p3852367 : Nat.Prime 3852367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (37, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p67 .nil))))) (by decide +kernel)
private theorem p4314651041 : Nat.Prime 4314651041 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (3852367, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3852367 .nil)))) (by decide +kernel)
private theorem row16420 : Covered 16420 16421 :=
  one (certified_pair (j:=16420) (d:=447) p4314650147 p4314651041 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p269429 : Nat.Prime 269429 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1), (349, 1)]) (.cons p2 (.cons p193 (.cons p349 .nil))) (by decide +kernel)
private theorem p11854877 : Nat.Prime 11854877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (269429, 1)]) (.cons p2 (.cons p11 (.cons p269429 .nil))) (by decide +kernel)
private theorem p308226803 : Nat.Prime 308226803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (11854877, 1)]) (.cons p2 (.cons p13 (.cons p11854877 .nil))) (by decide +kernel)
private theorem p4315175243 : Nat.Prime 4315175243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (308226803, 1)]) (.cons p2 (.cons p7 (.cons p308226803 .nil))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p539397119 : Nat.Prime 539397119 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (19, 1), (887, 1), (1231, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p887 (.cons p1231 .nil))))) (by decide +kernel)
private theorem p4315176953 : Nat.Prime 4315176953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (539397119, 1)]) (.cons p2 (.cons p539397119 .nil)) (by decide +kernel)
private theorem row16421 : Covered 16421 16422 :=
  one (certified_pair (j:=16421) (d:=855) p4315175243 p4315176953 (by decide +kernel))
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p4315701589 : Nat.Prime 4315701589 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (4813, 1), (6793, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4813 (.cons p6793 .nil))))) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p8663 : Nat.Prime 8663 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (71, 1)]) (.cons p2 (.cons p61 (.cons p71 .nil))) (by decide +kernel)
private theorem p17327 : Nat.Prime 17327 :=
  certified_prime (a:=5) (f:=[(2, 1), (8663, 1)]) (.cons p2 (.cons p8663 .nil)) (by decide +kernel)
private theorem p138617 : Nat.Prime 138617 :=
  certified_prime (a:=3) (f:=[(2, 3), (17327, 1)]) (.cons p2 (.cons p17327 .nil)) (by decide +kernel)
private theorem p4315701679 : Nat.Prime 4315701679 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5189, 1), (138617, 1)]) (.cons p2 (.cons p3 (.cons p5189 (.cons p138617 .nil)))) (by decide +kernel)
private theorem row16422 : Covered 16422 16423 :=
  one (certified_pair (j:=16422) (d:=45) p4315701589 p4315701679 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p22248593 : Nat.Prime 22248593 :=
  certified_prime (a:=3) (f:=[(2, 4), (479, 1), (2903, 1)]) (.cons p2 (.cons p479 (.cons p2903 .nil))) (by decide +kernel)
private theorem p4316227043 : Nat.Prime 4316227043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (97, 1), (22248593, 1)]) (.cons p2 (.cons p97 (.cons p22248593 .nil))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p4316227361 : Nat.Prime 4316227361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (103, 1), (181, 1), (1447, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p181 (.cons p1447 .nil))))) (by decide +kernel)
private theorem row16423 : Covered 16423 16424 :=
  one (certified_pair (j:=16423) (d:=159) p4316227043 p4316227361 (by decide +kernel))
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p154169737 : Nat.Prime 154169737 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (23, 1), (2347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p23 (.cons p2347 .nil)))))) (by decide +kernel)
private theorem p4316752637 : Nat.Prime 4316752637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (154169737, 1)]) (.cons p2 (.cons p7 (.cons p154169737 .nil))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p46327 : Nat.Prime 46327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p1389811 : Nat.Prime 1389811 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (46327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p46327 .nil)))) (by decide +kernel)
private theorem p4316752967 : Nat.Prime 4316752967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1553, 1), (1389811, 1)]) (.cons p2 (.cons p1553 (.cons p1389811 .nil))) (by decide +kernel)
private theorem row16424 : Covered 16424 16425 :=
  one (certified_pair (j:=16424) (d:=165) p4316752637 p4316752967 (by decide +kernel))
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6197 : Nat.Prime 6197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1549, 1)]) (.cons p2 (.cons p1549 .nil)) (by decide +kernel)
private theorem p2193739 : Nat.Prime 2193739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (6197, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p6197 .nil)))) (by decide +kernel)
private theorem p719546393 : Nat.Prime 719546393 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (2193739, 1)]) (.cons p2 (.cons p41 (.cons p2193739 .nil))) (by decide +kernel)
private theorem p4317278359 : Nat.Prime 4317278359 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (719546393, 1)]) (.cons p2 (.cons p3 (.cons p719546393 .nil))) (by decide +kernel)
private theorem p12547 : Nat.Prime 12547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p677539 : Nat.Prime 677539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (12547, 1)]) (.cons p2 (.cons p3 (.cons p12547 .nil))) (by decide +kernel)
private theorem p4317278509 : Nat.Prime 4317278509 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 3), (59, 1), (677539, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p677539 .nil)))) (by decide +kernel)
private theorem row16425 : Covered 16425 16426 :=
  one (certified_pair (j:=16425) (d:=75) p4317278359 p4317278509 (by decide +kernel))
private theorem p14827 : Nat.Prime 14827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 .nil)))) (by decide +kernel)
private theorem p1393739 : Nat.Prime 1393739 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (14827, 1)]) (.cons p2 (.cons p47 (.cons p14827 .nil))) (by decide +kernel)
private theorem p4317803423 : Nat.Prime 4317803423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1549, 1), (1393739, 1)]) (.cons p2 (.cons p1549 (.cons p1393739 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p7937141 : Nat.Prime 7937141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (229, 1), (1733, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p1733 .nil)))) (by decide +kernel)
private theorem p63497129 : Nat.Prime 63497129 :=
  certified_prime (a:=3) (f:=[(2, 3), (7937141, 1)]) (.cons p2 (.cons p7937141 .nil)) (by decide +kernel)
private theorem p4317804773 : Nat.Prime 4317804773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (63497129, 1)]) (.cons p2 (.cons p17 (.cons p63497129 .nil))) (by decide +kernel)
private theorem row16426 : Covered 16426 16427 :=
  one (certified_pair (j:=16426) (d:=675) p4317803423 p4317804773 (by decide +kernel))
private theorem p7907 : Nat.Prime 7907 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p59 (.cons p67 .nil))) (by decide +kernel)
private theorem p4318328981 : Nat.Prime 4318328981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (47, 1), (83, 1), (7907, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p83 (.cons p7907 .nil)))))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p169639 : Nat.Prime 169639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (577, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p577 .nil)))) (by decide +kernel)
private theorem p29177909 : Nat.Prime 29177909 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (169639, 1)]) (.cons p2 (.cons p43 (.cons p169639 .nil))) (by decide +kernel)
private theorem p58355819 : Nat.Prime 58355819 :=
  certified_prime (a:=2) (f:=[(2, 1), (29177909, 1)]) (.cons p2 (.cons p29177909 .nil)) (by decide +kernel)
private theorem p4318330607 : Nat.Prime 4318330607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (58355819, 1)]) (.cons p2 (.cons p37 (.cons p58355819 .nil))) (by decide +kernel)
private theorem row16427 : Covered 16427 16428 :=
  one (certified_pair (j:=16427) (d:=813) p4318328981 p4318330607 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p4318854577 : Nat.Prime 4318854577 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (113, 1), (503, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p503 (.cons p1583 .nil))))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p801569 : Nat.Prime 801569 :=
  certified_prime (a:=3) (f:=[(2, 5), (37, 1), (677, 1)]) (.cons p2 (.cons p37 (.cons p677 .nil))) (by decide +kernel)
private theorem p1603139 : Nat.Prime 1603139 :=
  certified_prime (a:=2) (f:=[(2, 1), (801569, 1)]) (.cons p2 (.cons p801569 .nil)) (by decide +kernel)
private theorem p4318856467 : Nat.Prime 4318856467 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (449, 1), (1603139, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p1603139 .nil)))) (by decide +kernel)
private theorem row16428 : Covered 16428 16429 :=
  one (certified_pair (j:=16428) (d:=945) p4318854577 p4318856467 (by decide +kernel))
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p4319380661 : Nat.Prime 4319380661 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (31, 1), (223, 1), (4463, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p223 (.cons p4463 .nil)))))) (by decide +kernel)
private theorem p13807 : Nat.Prime 13807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p196335541 : Nat.Prime 196335541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (79, 1), (13807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p13807 .nil))))) (by decide +kernel)
private theorem p4319381903 : Nat.Prime 4319381903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (196335541, 1)]) (.cons p2 (.cons p11 (.cons p196335541 .nil))) (by decide +kernel)
private theorem row16429 : Covered 16429 16430 :=
  one (certified_pair (j:=16429) (d:=621) p4319380661 p4319381903 (by decide +kernel))
private theorem p88237 : Nat.Prime 88237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4319907047 : Nat.Prime 4319907047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (269, 1), (88237, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p269 (.cons p88237 .nil))))) (by decide +kernel)
private theorem p31123 : Nat.Prime 31123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p124493 : Nat.Prime 124493 :=
  certified_prime (a:=2) (f:=[(2, 2), (31123, 1)]) (.cons p2 (.cons p31123 .nil)) (by decide +kernel)
private theorem p4319907101 : Nat.Prime 4319907101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (347, 1), (124493, 1)]) (.cons p2 (.cons p5 (.cons p347 (.cons p124493 .nil)))) (by decide +kernel)
private theorem row16430 : Covered 16430 16431 :=
  one (certified_pair (j:=16430) (d:=27) p4319907047 p4319907101 (by decide +kernel))
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p98911 : Nat.Prime 98911 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p157 .nil))))) (by decide +kernel)
private theorem p12858431 : Nat.Prime 12858431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (98911, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p98911 .nil)))) (by decide +kernel)
private theorem p102867449 : Nat.Prime 102867449 :=
  certified_prime (a:=3) (f:=[(2, 3), (12858431, 1)]) (.cons p2 (.cons p12858431 .nil)) (by decide +kernel)
private theorem p4320432859 : Nat.Prime 4320432859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (102867449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p102867449 .nil)))) (by decide +kernel)
private theorem p171937 : Nat.Prime 171937 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p4320432937 : Nat.Prime 4320432937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (349, 1), (171937, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p171937 .nil)))) (by decide +kernel)
private theorem row16431 : Covered 16431 16432 :=
  one (certified_pair (j:=16431) (d:=39) p4320432859 p4320432937 (by decide +kernel))
private theorem p5479 : Nat.Prime 5479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p432095857 : Nat.Prime 432095857 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (31, 1), (53, 1), (5479, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 (.cons p5479 .nil))))) (by decide +kernel)
private theorem p4320958571 : Nat.Prime 4320958571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (432095857, 1)]) (.cons p2 (.cons p5 (.cons p432095857 .nil))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p4320958937 : Nat.Prime 4320958937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (1063, 1), (2503, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1063 (.cons p2503 .nil))))) (by decide +kernel)
private theorem row16432 : Covered 16432 16433 :=
  one (certified_pair (j:=16432) (d:=183) p4320958571 p4320958937 (by decide +kernel))
private theorem p4321484591 : Nat.Prime 4321484591 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (29, 1), (67, 1), (197, 1), (1129, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p67 (.cons p197 (.cons p1129 .nil)))))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p115783 : Nat.Prime 115783 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (23, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p839 .nil)))) (by decide +kernel)
private theorem p4321484693 : Nat.Prime 4321484693 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (31, 1), (43, 1), (115783, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p43 (.cons p115783 .nil))))) (by decide +kernel)
private theorem row16433 : Covered 16433 16434 :=
  one (certified_pair (j:=16433) (d:=51) p4321484591 p4321484693 (by decide +kernel))
private theorem p133519 : Nat.Prime 133519 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p4322010031 : Nat.Prime 4322010031 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (83, 1), (133519, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p83 (.cons p133519 .nil)))))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p4322011093 : Nat.Prime 4322011093 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (19, 1), (283, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p283 (.cons p1367 .nil)))))) (by decide +kernel)
private theorem row16434 : Covered 16434 16435 :=
  one (certified_pair (j:=16434) (d:=531) p4322010031 p4322011093 (by decide +kernel))
private theorem p536561 : Nat.Prime 536561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (19, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p353 .nil)))) (by decide +kernel)
private theorem p20389319 : Nat.Prime 20389319 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (536561, 1)]) (.cons p2 (.cons p19 (.cons p536561 .nil))) (by decide +kernel)
private theorem p4322535629 : Nat.Prime 4322535629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (53, 1), (20389319, 1)]) (.cons p2 (.cons p53 (.cons p20389319 .nil))) (by decide +kernel)
private theorem p7057 : Nat.Prime 7057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p28229 : Nat.Prime 28229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7057, 1)]) (.cons p2 (.cons p7057 .nil)) (by decide +kernel)
private theorem p38281 : Nat.Prime 38281 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p2161268699 : Nat.Prime 2161268699 :=
  certified_prime (a:=2) (f:=[(2, 1), (28229, 1), (38281, 1)]) (.cons p2 (.cons p28229 (.cons p38281 .nil))) (by decide +kernel)
private theorem p4322537399 : Nat.Prime 4322537399 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (2161268699, 1)]) (.cons p2 (.cons p2161268699 .nil)) (by decide +kernel)
private theorem row16435 : Covered 16435 16436 :=
  one (certified_pair (j:=16435) (d:=885) p4322535629 p4322537399 (by decide +kernel))
private theorem p56882401 : Nat.Prime 56882401 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (5, 2), (137, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p173 .nil))))) (by decide +kernel)
private theorem p4323062477 : Nat.Prime 4323062477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (56882401, 1)]) (.cons p2 (.cons p19 (.cons p56882401 .nil))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2142251 : Nat.Prime 2142251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (11, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p41 .nil))))) (by decide +kernel)
private theorem p4323062519 : Nat.Prime 4323062519 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (1009, 1), (2142251, 1)]) (.cons p2 (.cons p1009 (.cons p2142251 .nil))) (by decide +kernel)
private theorem row16436 : Covered 16436 16437 :=
  one (certified_pair (j:=16436) (d:=21) p4323062477 p4323062519 (by decide +kernel))
private theorem p4323588481 : Nat.Prime 4323588481 :=
  certified_prime_with_fuel (fuel:=33) (a:=34) (f:=[(2, 7), (3, 2), (5, 1), (137, 1), (5479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p5479 .nil))))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p2493419 : Nat.Prime 2493419 :=
  certified_prime (a:=2) (f:=[(2, 1), (401, 1), (3109, 1)]) (.cons p2 (.cons p401 (.cons p3109 .nil))) (by decide +kernel)
private theorem p4323588547 : Nat.Prime 4323588547 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (2493419, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2493419 .nil)))) (by decide +kernel)
private theorem row16437 : Covered 16437 16438 :=
  one (certified_pair (j:=16437) (d:=33) p4323588481 p4323588547 (by decide +kernel))
private theorem p16699 : Nat.Prime 16699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p567767 : Nat.Prime 567767 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (16699, 1)]) (.cons p2 (.cons p17 (.cons p16699 .nil))) (by decide +kernel)
private theorem p4324113473 : Nat.Prime 4324113473 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (17, 1), (567767, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p567767 .nil)))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p86482313 : Nat.Prime 86482313 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (31, 2), (1607, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p1607 .nil)))) (by decide +kernel)
private theorem p4324115651 : Nat.Prime 4324115651 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 2), (86482313, 1)]) (.cons p2 (.cons p5 (.cons p86482313 .nil))) (by decide +kernel)
private theorem row16438 : Covered 16438 16439 :=
  one (certified_pair (j:=16438) (d:=1089) p4324113473 p4324115651 (by decide +kernel))
private theorem p78017 : Nat.Prime 78017 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p2028443 : Nat.Prime 2028443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (78017, 1)]) (.cons p2 (.cons p13 (.cons p78017 .nil))) (by decide +kernel)
private theorem p4324640477 : Nat.Prime 4324640477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (41, 1), (2028443, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p2028443 .nil)))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p2646659 : Nat.Prime 2646659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (79, 1), (2393, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p2393 .nil)))) (by decide +kernel)
private theorem p4324640807 : Nat.Prime 4324640807 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (19, 1), (43, 1), (2646659, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p2646659 .nil)))) (by decide +kernel)
private theorem row16439 : Covered 16439 16440 :=
  one (certified_pair (j:=16439) (d:=165) p4324640477 p4324640807 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p240287 : Nat.Prime 240287 :=
  certified_prime (a:=5) (f:=[(2, 1), (317, 1), (379, 1)]) (.cons p2 (.cons p317 (.cons p379 .nil))) (by decide +kernel)
private theorem p7208611 : Nat.Prime 7208611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (240287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p240287 .nil)))) (by decide +kernel)
private theorem p72086111 : Nat.Prime 72086111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7208611, 1)]) (.cons p2 (.cons p5 (.cons p7208611 .nil))) (by decide +kernel)
private theorem p4325166661 : Nat.Prime 4325166661 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (72086111, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p72086111 .nil)))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p6317 : Nat.Prime 6317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1)]) (.cons p2 (.cons p1579 .nil)) (by decide +kernel)
private theorem p240047 : Nat.Prime 240047 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (6317, 1)]) (.cons p2 (.cons p19 (.cons p6317 .nil))) (by decide +kernel)
private theorem p4325166847 : Nat.Prime 4325166847 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (13, 1), (240047, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p240047 .nil)))))) (by decide +kernel)
private theorem row16440 : Covered 16440 16441 :=
  one (certified_pair (j:=16440) (d:=93) p4325166661 p4325166847 (by decide +kernel))
private theorem p4513 : Nat.Prime 4513 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p98311193 : Nat.Prime 98311193 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (389, 1), (4513, 1)]) (.cons p2 (.cons p7 (.cons p389 (.cons p4513 .nil)))) (by decide +kernel)
private theorem p4325692493 : Nat.Prime 4325692493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (98311193, 1)]) (.cons p2 (.cons p11 (.cons p98311193 .nil))) (by decide +kernel)
private theorem p8221 : Nat.Prime 8221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p10654417 : Nat.Prime 10654417 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 4), (8221, 1)]) (.cons p2 (.cons p3 (.cons p8221 .nil))) (by decide +kernel)
private theorem p4325693303 : Nat.Prime 4325693303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (10654417, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p10654417 .nil)))) (by decide +kernel)
private theorem row16441 : Covered 16441 16442 :=
  one (certified_pair (j:=16441) (d:=405) p4325692493 p4325693303 (by decide +kernel))
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p4337 : Nat.Prime 4337 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1)]) (.cons p2 (.cons p271 .nil)) (by decide +kernel)
private theorem p4326218219 : Nat.Prime 4326218219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (1657, 1), (4337, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p1657 (.cons p4337 .nil))))) (by decide +kernel)
private theorem p20399 : Nat.Prime 20399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p540777491 : Nat.Prime 540777491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (241, 1), (20399, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p241 (.cons p20399 .nil))))) (by decide +kernel)
private theorem p4326219929 : Nat.Prime 4326219929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (540777491, 1)]) (.cons p2 (.cons p540777491 .nil)) (by decide +kernel)
private theorem row16442 : Covered 16442 16443 :=
  one (certified_pair (j:=16442) (d:=855) p4326218219 p4326219929 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p4326744913 : Nat.Prime 4326744913 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (23, 1), (677, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p677 (.cons p827 .nil)))))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p4326745651 : Nat.Prime 4326745651 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (293, 1), (5791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p293 (.cons p5791 .nil)))))) (by decide +kernel)
private theorem row16443 : Covered 16443 16444 :=
  one (certified_pair (j:=16443) (d:=369) p4326744913 p4326745651 (by decide +kernel))
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p33073 : Nat.Prime 33073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4327271321 : Nat.Prime 4327271321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (3271, 1), (33073, 1)]) (.cons p2 (.cons p5 (.cons p3271 (.cons p33073 .nil)))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p957361 : Nat.Prime 957361 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (3989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3989 .nil)))) (by decide +kernel)
private theorem p2163635861 : Nat.Prime 2163635861 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (113, 1), (957361, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p957361 .nil)))) (by decide +kernel)
private theorem p4327271723 : Nat.Prime 4327271723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2163635861, 1)]) (.cons p2 (.cons p2163635861 .nil)) (by decide +kernel)
private theorem row16444 : Covered 16444 16445 :=
  one (certified_pair (j:=16444) (d:=201) p4327271321 p4327271723 (by decide +kernel))
private theorem p270487361 : Nat.Prime 270487361 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (11, 1), (13, 1), (23, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p23 (.cons p257 .nil)))))) (by decide +kernel)
private theorem p2163898889 : Nat.Prime 2163898889 :=
  certified_prime (a:=3) (f:=[(2, 3), (270487361, 1)]) (.cons p2 (.cons p270487361 .nil)) (by decide +kernel)
private theorem p4327797779 : Nat.Prime 4327797779 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2163898889, 1)]) (.cons p2 (.cons p2163898889 .nil)) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p16477 : Nat.Prime 16477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p1373 .nil))) (by decide +kernel)
private theorem p296587 : Nat.Prime 296587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (16477, 1)]) (.cons p2 (.cons p3 (.cons p16477 .nil))) (by decide +kernel)
private theorem p14236177 : Nat.Prime 14236177 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (296587, 1)]) (.cons p2 (.cons p3 (.cons p296587 .nil))) (by decide +kernel)
private theorem p4327797809 : Nat.Prime 4327797809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (14236177, 1)]) (.cons p2 (.cons p19 (.cons p14236177 .nil))) (by decide +kernel)
private theorem row16445 : Covered 16445 16446 :=
  one (certified_pair (j:=16445) (d:=15) p4327797779 p4327797809 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p240462419 : Nat.Prime 240462419 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (97, 1), (113, 1), (1567, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p113 (.cons p1567 .nil))))) (by decide +kernel)
private theorem p4328323543 : Nat.Prime 4328323543 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (240462419, 1)]) (.cons p2 (.cons p3 (.cons p240462419 .nil))) (by decide +kernel)
private theorem p13183 : Nat.Prime 13183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 3)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p52733 : Nat.Prime 52733 :=
  certified_prime (a:=2) (f:=[(2, 2), (13183, 1)]) (.cons p2 (.cons p13183 .nil)) (by decide +kernel)
private theorem p360693721 : Nat.Prime 360693721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (19, 1), (52733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p52733 .nil))))) (by decide +kernel)
private theorem p4328324653 : Nat.Prime 4328324653 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (360693721, 1)]) (.cons p2 (.cons p3 (.cons p360693721 .nil))) (by decide +kernel)
private theorem row16446 : Covered 16446 16447 :=
  one (certified_pair (j:=16446) (d:=555) p4328323543 p4328324653 (by decide +kernel))
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4328850371 : Nat.Prime 4328850371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (811, 1), (2161, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p811 (.cons p2161 .nil)))))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p67638289 : Nat.Prime 67638289 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (257, 1), (5483, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p5483 .nil)))) (by decide +kernel)
private theorem p4328850497 : Nat.Prime 4328850497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (67638289, 1)]) (.cons p2 (.cons p67638289 .nil)) (by decide +kernel)
private theorem row16447 : Covered 16447 16448 :=
  one (certified_pair (j:=16447) (d:=63) p4328850371 p4328850497 (by decide +kernel))
private theorem p163991 : Nat.Prime 163991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p327983 : Nat.Prime 327983 :=
  certified_prime (a:=5) (f:=[(2, 1), (163991, 1)]) (.cons p2 (.cons p163991 .nil)) (by decide +kernel)
private theorem p7871593 : Nat.Prime 7871593 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (327983, 1)]) (.cons p2 (.cons p3 (.cons p327983 .nil))) (by decide +kernel)
private theorem p4329376151 : Nat.Prime 4329376151 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (7871593, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7871593 .nil)))) (by decide +kernel)
private theorem p455149 : Nat.Prime 455149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p269 .nil)))) (by decide +kernel)
private theorem p26398643 : Nat.Prime 26398643 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (455149, 1)]) (.cons p2 (.cons p29 (.cons p455149 .nil))) (by decide +kernel)
private theorem p4329377453 : Nat.Prime 4329377453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (26398643, 1)]) (.cons p2 (.cons p41 (.cons p26398643 .nil))) (by decide +kernel)
private theorem row16448 : Covered 16448 16449 :=
  one (certified_pair (j:=16448) (d:=651) p4329376151 p4329377453 (by decide +kernel))
private theorem p3137611 : Nat.Prime 3137611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (67, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 (.cons p223 .nil)))))) (by decide +kernel)
private theorem p4329903181 : Nat.Prime 4329903181 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (3137611, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p3137611 .nil))))) (by decide +kernel)
private theorem p900937 : Nat.Prime 900937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (43, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p97 .nil)))) (by decide +kernel)
private theorem p4329903223 : Nat.Prime 4329903223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 3), (89, 1), (900937, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p900937 .nil)))) (by decide +kernel)
private theorem row16449 : Covered 16449 16450 :=
  one (certified_pair (j:=16449) (d:=21) p4329903181 p4329903223 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p27065179 : Nat.Prime 27065179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (29, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p823 .nil))))) (by decide +kernel)
private theorem p270651791 : Nat.Prime 270651791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (27065179, 1)]) (.cons p2 (.cons p5 (.cons p27065179 .nil))) (by decide +kernel)
private theorem p2165214329 : Nat.Prime 2165214329 :=
  certified_prime (a:=3) (f:=[(2, 3), (270651791, 1)]) (.cons p2 (.cons p270651791 .nil)) (by decide +kernel)
private theorem p4330428659 : Nat.Prime 4330428659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2165214329, 1)]) (.cons p2 (.cons p2165214329 .nil)) (by decide +kernel)
private theorem p52391 : Nat.Prime 52391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p38664559 : Nat.Prime 38664559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (52391, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p52391 .nil)))) (by decide +kernel)
private theorem p4330430609 : Nat.Prime 4330430609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (38664559, 1)]) (.cons p2 (.cons p7 (.cons p38664559 .nil))) (by decide +kernel)
private theorem row16450 : Covered 16450 16451 :=
  one (certified_pair (j:=16450) (d:=975) p4330428659 p4330430609 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4330956089 : Nat.Prime 4330956089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (229, 1), (1223, 1), (1933, 1)]) (.cons p2 (.cons p229 (.cons p1223 (.cons p1933 .nil)))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8719 : Nat.Prime 8719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p1453 .nil))) (by decide +kernel)
private theorem p34877 : Nat.Prime 34877 :=
  certified_prime (a:=2) (f:=[(2, 2), (8719, 1)]) (.cons p2 (.cons p8719 .nil)) (by decide +kernel)
private theorem p4330956107 : Nat.Prime 4330956107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (2141, 1), (34877, 1)]) (.cons p2 (.cons p29 (.cons p2141 (.cons p34877 .nil)))) (by decide +kernel)
private theorem row16451 : Covered 16451 16452 :=
  one (certified_pair (j:=16451) (d:=9) p4330956089 p4330956107 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p115877 : Nat.Prime 115877 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (491, 1)]) (.cons p2 (.cons p59 (.cons p491 .nil))) (by decide +kernel)
private theorem p4331482261 : Nat.Prime 4331482261 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (89, 1), (115877, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 (.cons p115877 .nil)))))) (by decide +kernel)
private theorem p103723 : Nat.Prime 103723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p293 .nil)))) (by decide +kernel)
private theorem p414893 : Nat.Prime 414893 :=
  certified_prime (a:=2) (f:=[(2, 2), (103723, 1)]) (.cons p2 (.cons p103723 .nil)) (by decide +kernel)
private theorem p721913821 : Nat.Prime 721913821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (414893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p414893 .nil))))) (by decide +kernel)
private theorem p4331482927 : Nat.Prime 4331482927 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (721913821, 1)]) (.cons p2 (.cons p3 (.cons p721913821 .nil))) (by decide +kernel)
private theorem row16452 : Covered 16452 16453 :=
  one (certified_pair (j:=16452) (d:=333) p4331482261 p4331482927 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p6353 : Nat.Prime 6353 :=
  certified_prime (a:=3) (f:=[(2, 4), (397, 1)]) (.cons p2 (.cons p397 .nil)) (by decide +kernel)
private theorem p4332009053 : Nat.Prime 4332009053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 4), (71, 1), (6353, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p6353 .nil)))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p81937 : Nat.Prime 81937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p4332009191 : Nat.Prime 4332009191 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 1), (5, 1), (17, 1), (311, 1), (81937, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p311 (.cons p81937 .nil))))) (by decide +kernel)
private theorem row16453 : Covered 16453 16454 :=
  one (certified_pair (j:=16453) (d:=69) p4332009053 p4332009191 (by decide +kernel))
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p264179 : Nat.Prime 264179 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (5743, 1)]) (.cons p2 (.cons p23 (.cons p5743 .nil))) (by decide +kernel)
private theorem p4332535601 : Nat.Prime 4332535601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (41, 1), (264179, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p264179 .nil)))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p6791 : Nat.Prime 6791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p4332535763 : Nat.Prime 4332535763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (103, 1), (163, 1), (6791, 1)]) (.cons p2 (.cons p19 (.cons p103 (.cons p163 (.cons p6791 .nil))))) (by decide +kernel)
private theorem row16454 : Covered 16454 16455 :=
  one (certified_pair (j:=16454) (d:=81) p4332535601 p4332535763 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p36108851 : Nat.Prime 36108851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (17, 1), (23, 1), (1847, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p1847 .nil))))) (by decide +kernel)
private theorem p4333062121 : Nat.Prime 4333062121 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (36108851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p36108851 .nil)))) (by decide +kernel)
private theorem p669923 : Nat.Prime 669923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (823, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p823 .nil)))) (by decide +kernel)
private theorem p9378923 : Nat.Prime 9378923 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (669923, 1)]) (.cons p2 (.cons p7 (.cons p669923 .nil))) (by decide +kernel)
private theorem p4333062427 : Nat.Prime 4333062427 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (9378923, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p9378923 .nil))))) (by decide +kernel)
private theorem row16455 : Covered 16455 16456 :=
  one (certified_pair (j:=16455) (d:=153) p4333062121 p4333062427 (by decide +kernel))
private theorem p89611 : Nat.Prime 89611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p103 .nil))))) (by decide +kernel)
private theorem p6989659 : Nat.Prime 6989659 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (89611, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p89611 .nil)))) (by decide +kernel)
private theorem p2166794291 : Nat.Prime 2166794291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (6989659, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p6989659 .nil)))) (by decide +kernel)
private theorem p4333588583 : Nat.Prime 4333588583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2166794291, 1)]) (.cons p2 (.cons p2166794291 .nil)) (by decide +kernel)
private theorem p48413 : Nat.Prime 48413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p96827 : Nat.Prime 96827 :=
  certified_prime (a:=2) (f:=[(2, 1), (48413, 1)]) (.cons p2 (.cons p48413 .nil)) (by decide +kernel)
private theorem p4333589213 : Nat.Prime 4333589213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (167, 1), (96827, 1)]) (.cons p2 (.cons p67 (.cons p167 (.cons p96827 .nil)))) (by decide +kernel)
private theorem row16456 : Covered 16456 16457 :=
  one (certified_pair (j:=16456) (d:=315) p4333588583 p4333589213 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4334115521 : Nat.Prime 4334115521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (823, 1), (2351, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p823 (.cons p2351 .nil))))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p736093 : Nat.Prime 736093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p127 .nil))))) (by decide +kernel)
private theorem p2167057793 : Nat.Prime 2167057793 :=
  certified_prime (a:=3) (f:=[(2, 7), (23, 1), (736093, 1)]) (.cons p2 (.cons p23 (.cons p736093 .nil))) (by decide +kernel)
private theorem p4334115587 : Nat.Prime 4334115587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2167057793, 1)]) (.cons p2 (.cons p2167057793 .nil)) (by decide +kernel)
private theorem row16457 : Covered 16457 16458 :=
  one (certified_pair (j:=16457) (d:=33) p4334115521 p4334115587 (by decide +kernel))
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p19525411 : Nat.Prime 19525411 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (29, 1), (7481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p7481 .nil))))) (by decide +kernel)
private theorem p4334641243 : Nat.Prime 4334641243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (19525411, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p19525411 .nil)))) (by decide +kernel)
private theorem p976271 : Nat.Prime 976271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (233, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p233 (.cons p419 .nil)))) (by decide +kernel)
private theorem p4334643241 : Nat.Prime 4334643241 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (37, 1), (976271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p976271 .nil))))) (by decide +kernel)
private theorem row16458 : Covered 16458 16459 :=
  one (certified_pair (j:=16458) (d:=999) p4334641243 p4334643241 (by decide +kernel))
private theorem p11801 : Nat.Prime 11801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p94242787 : Nat.Prime 94242787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 3), (11801, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p11801 .nil)))) (by decide +kernel)
private theorem p4335168203 : Nat.Prime 4335168203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (94242787, 1)]) (.cons p2 (.cons p23 (.cons p94242787 .nil))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p4335169721 : Nat.Prime 4335169721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (23, 1), (607, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p607 (.cons p1109 .nil)))))) (by decide +kernel)
private theorem row16459 : Covered 16459 16460 :=
  one (certified_pair (j:=16459) (d:=759) p4335168203 p4335169721 (by decide +kernel))
private theorem p4335695387 : Nat.Prime 4335695387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (47, 1), (199, 1), (1109, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p47 (.cons p199 (.cons p1109 .nil)))))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p4335696041 : Nat.Prime 4335696041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (29, 1), (241, 1), (1193, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p241 (.cons p1193 .nil)))))) (by decide +kernel)
private theorem row16460 : Covered 16460 16461 :=
  one (certified_pair (j:=16460) (d:=327) p4335695387 p4335696041 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4336222243 : Nat.Prime 4336222243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1), (461, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p461 (.cons p2689 .nil)))))) (by decide +kernel)
private theorem p327311 : Nat.Prime 327311 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (71, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p461 .nil)))) (by decide +kernel)
private theorem p654623 : Nat.Prime 654623 :=
  certified_prime (a:=5) (f:=[(2, 1), (327311, 1)]) (.cons p2 (.cons p327311 .nil)) (by decide +kernel)
private theorem p4336222753 : Nat.Prime 4336222753 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (23, 1), (654623, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p654623 .nil)))) (by decide +kernel)
private theorem row16461 : Covered 16461 16462 :=
  one (certified_pair (j:=16461) (d:=255) p4336222243 p4336222753 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p8369 : Nat.Prime 8369 :=
  certified_prime (a:=3) (f:=[(2, 4), (523, 1)]) (.cons p2 (.cons p523 .nil)) (by decide +kernel)
private theorem p4336748849 : Nat.Prime 4336748849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (139, 1), (233, 1), (8369, 1)]) (.cons p2 (.cons p139 (.cons p233 (.cons p8369 .nil)))) (by decide +kernel)
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p4336749779 : Nat.Prime 4336749779 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (5821, 1), (8663, 1)]) (.cons p2 (.cons p43 (.cons p5821 (.cons p8663 .nil)))) (by decide +kernel)
private theorem row16462 : Covered 16462 16463 :=
  one (certified_pair (j:=16462) (d:=465) p4336748849 p4336749779 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p122869 : Nat.Prime 122869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (3413, 1)]) (.cons p2 (.cons p3 (.cons p3413 .nil))) (by decide +kernel)
private theorem p2168637851 : Nat.Prime 2168637851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (353, 1), (122869, 1)]) (.cons p2 (.cons p5 (.cons p353 (.cons p122869 .nil)))) (by decide +kernel)
private theorem p4337275703 : Nat.Prime 4337275703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2168637851, 1)]) (.cons p2 (.cons p2168637851 .nil)) (by decide +kernel)
private theorem p21686383 : Nat.Prime 21686383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 2), (239, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p239 .nil)))) (by decide +kernel)
private theorem p216863831 : Nat.Prime 216863831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (21686383, 1)]) (.cons p2 (.cons p5 (.cons p21686383 .nil))) (by decide +kernel)
private theorem p4337276621 : Nat.Prime 4337276621 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (216863831, 1)]) (.cons p2 (.cons p5 (.cons p216863831 .nil))) (by decide +kernel)
private theorem row16463 : Covered 16463 16464 :=
  one (certified_pair (j:=16463) (d:=459) p4337275703 p4337276621 (by decide +kernel))
private theorem p3825223 : Nat.Prime 3825223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (53, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 (.cons p523 .nil))))) (by decide +kernel)
private theorem p4337802883 : Nat.Prime 4337802883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (3825223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3825223 .nil)))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p903709 : Nat.Prime 903709 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (13, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1931 .nil)))) (by decide +kernel)
private theorem p4337803201 : Nat.Prime 4337803201 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 6), (3, 1), (5, 2), (903709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p903709 .nil)))) (by decide +kernel)
private theorem row16464 : Covered 16464 16465 :=
  one (certified_pair (j:=16464) (d:=159) p4337802883 p4337803201 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p28871 : Nat.Prime 28871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2887, 1)]) (.cons p2 (.cons p5 (.cons p2887 .nil))) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p75133 : Nat.Prime 75133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2087, 1)]) (.cons p2 (.cons p3 (.cons p2087 .nil))) (by decide +kernel)
private theorem p4338329687 : Nat.Prime 4338329687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (28871, 1), (75133, 1)]) (.cons p2 (.cons p28871 (.cons p75133 .nil))) (by decide +kernel)
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p7883 : Nat.Prime 7883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p563 .nil))) (by decide +kernel)
private theorem p4338330221 : Nat.Prime 4338330221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (3931, 1), (7883, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3931 (.cons p7883 .nil))))) (by decide +kernel)
private theorem row16465 : Covered 16465 16466 :=
  one (certified_pair (j:=16465) (d:=267) p4338329687 p4338330221 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p8005271 : Nat.Prime 8005271 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (19, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19 (.cons p463 .nil)))))) (by decide +kernel)
private theorem p4338856883 : Nat.Prime 4338856883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (271, 1), (8005271, 1)]) (.cons p2 (.cons p271 (.cons p8005271 .nil))) (by decide +kernel)
private theorem p20859889 : Nat.Prime 20859889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 4), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p4338856913 : Nat.Prime 4338856913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (20859889, 1)]) (.cons p2 (.cons p13 (.cons p20859889 .nil))) (by decide +kernel)
private theorem row16466 : Covered 16466 16467 :=
  one (certified_pair (j:=16466) (d:=15) p4338856883 p4338856913 (by decide +kernel))
private theorem p227431 : Nat.Prime 227431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p723230581 : Nat.Prime 723230581 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (53, 1), (227431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p227431 .nil))))) (by decide +kernel)
private theorem p4339383487 : Nat.Prime 4339383487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (723230581, 1)]) (.cons p2 (.cons p3 (.cons p723230581 .nil))) (by decide +kernel)
private theorem p4339384261 : Nat.Prime 4339384261 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (73, 1), (127, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p73 (.cons p127 (.cons p269 .nil))))))) (by decide +kernel)
private theorem row16467 : Covered 16467 16468 :=
  one (certified_pair (j:=16467) (d:=387) p4339383487 p4339384261 (by decide +kernel))
private theorem p8179 : Nat.Prime 8179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p32717 : Nat.Prime 32717 :=
  certified_prime (a:=2) (f:=[(2, 2), (8179, 1)]) (.cons p2 (.cons p8179 .nil)) (by decide +kernel)
private theorem p4339910051 : Nat.Prime 4339910051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (379, 1), (32717, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p379 (.cons p32717 .nil))))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p4339911713 : Nat.Prime 4339911713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (29, 1), (31, 1), (257, 1), (587, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p257 (.cons p587 .nil))))) (by decide +kernel)
private theorem row16468 : Covered 16468 16469 :=
  one (certified_pair (j:=16468) (d:=831) p4339910051 p4339911713 (by decide +kernel))
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4340437883 : Nat.Prime 4340437883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (167, 1), (389, 1), (3037, 1)]) (.cons p2 (.cons p11 (.cons p167 (.cons p389 (.cons p3037 .nil))))) (by decide +kernel)
private theorem p32401 : Nat.Prime 32401 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4340437961 : Nat.Prime 4340437961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (197, 1), (32401, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p197 (.cons p32401 .nil))))) (by decide +kernel)
private theorem row16469 : Covered 16469 16470 :=
  one (certified_pair (j:=16469) (d:=39) p4340437883 p4340437961 (by decide +kernel))
private theorem p190093 : Nat.Prime 190093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p73 .nil))))) (by decide +kernel)
private theorem p4182047 : Nat.Prime 4182047 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (190093, 1)]) (.cons p2 (.cons p11 (.cons p190093 .nil))) (by decide +kernel)
private theorem p4340964787 : Nat.Prime 4340964787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (173, 1), (4182047, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p4182047 .nil)))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p4340965201 : Nat.Prime 4340965201 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (13, 1), (41, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p41 (.cons p617 .nil))))))) (by decide +kernel)
private theorem row16470 : Covered 16470 16471 :=
  one (certified_pair (j:=16470) (d:=207) p4340964787 p4340965201 (by decide +kernel))
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p519193 : Nat.Prime 519193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7211, 1)]) (.cons p2 (.cons p3 (.cons p7211 .nil))) (by decide +kernel)
private theorem p4341491867 : Nat.Prime 4341491867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (113, 1), (519193, 1)]) (.cons p2 (.cons p37 (.cons p113 (.cons p519193 .nil)))) (by decide +kernel)
private theorem p406811 : Nat.Prime 406811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (2393, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2393 .nil)))) (by decide +kernel)
private theorem p813623 : Nat.Prime 813623 :=
  certified_prime (a:=5) (f:=[(2, 1), (406811, 1)]) (.cons p2 (.cons p406811 .nil)) (by decide +kernel)
private theorem p4341492329 : Nat.Prime 4341492329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (29, 1), (813623, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p813623 .nil)))) (by decide +kernel)
private theorem row16471 : Covered 16471 16472 :=
  one (certified_pair (j:=16471) (d:=231) p4341491867 p4341492329 (by decide +kernel))
private theorem p1121389 : Nat.Prime 1121389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (23, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p239 .nil))))) (by decide +kernel)
private theorem p4485557 : Nat.Prime 4485557 :=
  certified_prime (a:=2) (f:=[(2, 2), (1121389, 1)]) (.cons p2 (.cons p1121389 .nil)) (by decide +kernel)
private theorem p4342019177 : Nat.Prime 4342019177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 2), (4485557, 1)]) (.cons p2 (.cons p11 (.cons p4485557 .nil))) (by decide +kernel)
private theorem p614147 : Nat.Prime 614147 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (23, 1), (79, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4342019291 : Nat.Prime 4342019291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (101, 1), (614147, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p614147 .nil))))) (by decide +kernel)
private theorem row16472 : Covered 16472 16473 :=
  one (certified_pair (j:=16472) (d:=57) p4342019177 p4342019291 (by decide +kernel))
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p4342545667 : Nat.Prime 4342545667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (29, 1), (2383, 1), (3491, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2383 (.cons p3491 .nil))))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p37633 : Nat.Prime 37633 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4342547137 : Nat.Prime 4342547137 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 6), (3, 1), (601, 1), (37633, 1)]) (.cons p2 (.cons p3 (.cons p601 (.cons p37633 .nil)))) (by decide +kernel)
private theorem row16473 : Covered 16473 16474 :=
  one (certified_pair (j:=16473) (d:=735) p4342545667 p4342547137 (by decide +kernel))
private theorem p27983 : Nat.Prime 27983 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (823, 1)]) (.cons p2 (.cons p17 (.cons p823 .nil))) (by decide +kernel)
private theorem p4343073533 : Nat.Prime 4343073533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (241, 1), (27983, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p241 (.cons p27983 .nil))))) (by decide +kernel)
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1452533 : Nat.Prime 1452533 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (5953, 1)]) (.cons p2 (.cons p61 (.cons p5953 .nil))) (by decide +kernel)
private theorem p4343073671 : Nat.Prime 4343073671 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (1452533, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p1452533 .nil))))) (by decide +kernel)
private theorem row16474 : Covered 16474 16475 :=
  one (certified_pair (j:=16474) (d:=69) p4343073533 p4343073671 (by decide +kernel))
private theorem p628051 : Nat.Prime 628051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (53, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p79 .nil))))) (by decide +kernel)
private theorem p4343600717 : Nat.Prime 4343600717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1), (628051, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p628051 .nil))))) (by decide +kernel)
private theorem p4343600951 : Nat.Prime 4343600951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (13, 1), (101, 1), (109, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p101 (.cons p109 (.cons p607 .nil)))))) (by decide +kernel)
private theorem row16475 : Covered 16475 16476 :=
  one (certified_pair (j:=16475) (d:=117) p4343600717 p4343600951 (by decide +kernel))
private theorem p29917 : Nat.Prime 29917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p4344127903 : Nat.Prime 4344127903 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (2689, 1), (29917, 1)]) (.cons p2 (.cons p3 (.cons p2689 (.cons p29917 .nil)))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4344128293 : Nat.Prime 4344128293 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (109, 1), (541, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p541 (.cons p877 .nil)))))) (by decide +kernel)
private theorem row16476 : Covered 16476 16477 :=
  one (certified_pair (j:=16476) (d:=195) p4344127903 p4344128293 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p14633 : Nat.Prime 14633 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p2172327383 : Nat.Prime 2172327383 :=
  certified_prime (a:=5) (f:=[(2, 1), (199, 1), (373, 1), (14633, 1)]) (.cons p2 (.cons p199 (.cons p373 (.cons p14633 .nil)))) (by decide +kernel)
private theorem p4344654767 : Nat.Prime 4344654767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2172327383, 1)]) (.cons p2 (.cons p2172327383 .nil)) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p5298361 : Nat.Prime 5298361 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (67, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p659 .nil))))) (by decide +kernel)
private theorem p4344656021 : Nat.Prime 4344656021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (5298361, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p5298361 .nil)))) (by decide +kernel)
private theorem row16477 : Covered 16477 16478 :=
  one (certified_pair (j:=16477) (d:=627) p4344654767 p4344656021 (by decide +kernel))
private theorem p9629 : Nat.Prime 9629 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (83, 1)]) (.cons p2 (.cons p29 (.cons p83 .nil))) (by decide +kernel)
private theorem p94460491 : Nat.Prime 94460491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (109, 1), (9629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p9629 .nil))))) (by decide +kernel)
private theorem p4345182587 : Nat.Prime 4345182587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (94460491, 1)]) (.cons p2 (.cons p23 (.cons p94460491 .nil))) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p77592551 : Nat.Prime 77592551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (83, 1), (2671, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 (.cons p2671 .nil))))) (by decide +kernel)
private theorem p4345182857 : Nat.Prime 4345182857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (77592551, 1)]) (.cons p2 (.cons p7 (.cons p77592551 .nil))) (by decide +kernel)
private theorem row16478 : Covered 16478 16479 :=
  one (certified_pair (j:=16478) (d:=135) p4345182587 p4345182857 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p174737 : Nat.Prime 174737 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (163, 1)]) (.cons p2 (.cons p67 (.cons p163 .nil))) (by decide +kernel)
private theorem p4345709191 : Nat.Prime 4345709191 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (829, 1), (174737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p829 (.cons p174737 .nil))))) (by decide +kernel)
private theorem p7673 : Nat.Prime 7673 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p137 .nil))) (by decide +kernel)
private theorem p4345710973 : Nat.Prime 4345710973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (109, 1), (433, 1), (7673, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p433 (.cons p7673 .nil))))) (by decide +kernel)
private theorem row16479 : Covered 16479 16480 :=
  one (certified_pair (j:=16479) (d:=891) p4345709191 p4345710973 (by decide +kernel))
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p4346237309 : Nat.Prime 4346237309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (29, 1), (41, 1), (6871, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p41 (.cons p6871 .nil)))))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7963 : Nat.Prime 7963 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p11259683 : Nat.Prime 11259683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (101, 1), (7963, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p7963 .nil)))) (by decide +kernel)
private theorem p4346237639 : Nat.Prime 4346237639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (193, 1), (11259683, 1)]) (.cons p2 (.cons p193 (.cons p11259683 .nil))) (by decide +kernel)
private theorem row16480 : Covered 16480 16481 :=
  one (certified_pair (j:=16480) (d:=165) p4346237309 p4346237639 (by decide +kernel))
private theorem p14886181 : Nat.Prime 14886181 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 6), (5, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p4346764853 : Nat.Prime 4346764853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (73, 1), (14886181, 1)]) (.cons p2 (.cons p73 (.cons p14886181 .nil))) (by decide +kernel)
private theorem p16481 : Nat.Prime 16481 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p83591633 : Nat.Prime 83591633 :=
  certified_prime (a:=3) (f:=[(2, 4), (317, 1), (16481, 1)]) (.cons p2 (.cons p317 (.cons p16481 .nil))) (by decide +kernel)
private theorem p167183267 : Nat.Prime 167183267 :=
  certified_prime (a:=2) (f:=[(2, 1), (83591633, 1)]) (.cons p2 (.cons p83591633 .nil)) (by decide +kernel)
private theorem p4346764943 : Nat.Prime 4346764943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (167183267, 1)]) (.cons p2 (.cons p13 (.cons p167183267 .nil))) (by decide +kernel)
private theorem row16481 : Covered 16481 16482 :=
  one (certified_pair (j:=16481) (d:=45) p4346764853 p4346764943 (by decide +kernel))
private theorem p10987 : Nat.Prime 10987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p1831 .nil))) (by decide +kernel)
private theorem p724548703 : Nat.Prime 724548703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (379, 1), (10987, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p379 (.cons p10987 .nil))))) (by decide +kernel)
private theorem p4347292219 : Nat.Prime 4347292219 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (724548703, 1)]) (.cons p2 (.cons p3 (.cons p724548703 .nil))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p4347292489 : Nat.Prime 4347292489 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (593, 1), (3967, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p593 (.cons p3967 .nil)))))) (by decide +kernel)
private theorem row16482 : Covered 16482 16483 :=
  one (certified_pair (j:=16482) (d:=135) p4347292219 p4347292489 (by decide +kernel))
private theorem p62501 : Nat.Prime 62501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 6)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p197628163 : Nat.Prime 197628163 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (31, 1), (62501, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p62501 .nil))))) (by decide +kernel)
private theorem p4347819587 : Nat.Prime 4347819587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (197628163, 1)]) (.cons p2 (.cons p11 (.cons p197628163 .nil))) (by decide +kernel)
private theorem p88919 : Nat.Prime 88919 :=
  certified_prime (a:=23) (f:=[(2, 1), (23, 1), (1933, 1)]) (.cons p2 (.cons p23 (.cons p1933 .nil))) (by decide +kernel)
private theorem p177839 : Nat.Prime 177839 :=
  certified_prime (a:=7) (f:=[(2, 1), (88919, 1)]) (.cons p2 (.cons p88919 .nil)) (by decide +kernel)
private theorem p355679 : Nat.Prime 355679 :=
  certified_prime (a:=7) (f:=[(2, 1), (177839, 1)]) (.cons p2 (.cons p177839 .nil)) (by decide +kernel)
private theorem p4347820097 : Nat.Prime 4347820097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (191, 1), (355679, 1)]) (.cons p2 (.cons p191 (.cons p355679 .nil))) (by decide +kernel)
private theorem row16483 : Covered 16483 16484 :=
  one (certified_pair (j:=16483) (d:=255) p4347819587 p4347820097 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p1225577 : Nat.Prime 1225577 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (19, 1), (733, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p733 .nil)))) (by decide +kernel)
private theorem p4348347197 : Nat.Prime 4348347197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (887, 1), (1225577, 1)]) (.cons p2 (.cons p887 (.cons p1225577 .nil))) (by decide +kernel)
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p323441 : Nat.Prime 323441 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (13, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p311 .nil)))) (by decide +kernel)
private theorem p646883 : Nat.Prime 646883 :=
  certified_prime (a:=2) (f:=[(2, 1), (323441, 1)]) (.cons p2 (.cons p323441 .nil)) (by decide +kernel)
private theorem p4348347527 : Nat.Prime 4348347527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3361, 1), (646883, 1)]) (.cons p2 (.cons p3361 (.cons p646883 .nil))) (by decide +kernel)
private theorem row16484 : Covered 16484 16485 :=
  one (certified_pair (j:=16484) (d:=165) p4348347197 p4348347527 (by decide +kernel))
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p73369 : Nat.Prime 73369 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (1019, 1)]) (.cons p2 (.cons p3 (.cons p1019 .nil))) (by decide +kernel)
private theorem p4348874107 : Nat.Prime 4348874107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (89, 1), (73369, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p89 (.cons p73369 .nil))))) (by decide +kernel)
private theorem p70921 : Nat.Prime 70921 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p4348875721 : Nat.Prime 4348875721 :=
  certified_prime_with_fuel (fuel:=33) (a:=37) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (73, 1), (70921, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p73 (.cons p70921 .nil)))))) (by decide +kernel)
private theorem row16485 : Covered 16485 16486 :=
  one (certified_pair (j:=16485) (d:=807) p4348874107 p4348875721 (by decide +kernel))
private theorem p166631 : Nat.Prime 166631 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (19, 1), (877, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p877 .nil)))) (by decide +kernel)
private theorem p4349402363 : Nat.Prime 4349402363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (421, 1), (166631, 1)]) (.cons p2 (.cons p31 (.cons p421 (.cons p166631 .nil)))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p4349402633 : Nat.Prime 4349402633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (71, 1), (467, 1), (863, 1)]) (.cons p2 (.cons p19 (.cons p71 (.cons p467 (.cons p863 .nil))))) (by decide +kernel)
private theorem row16486 : Covered 16486 16487 :=
  one (certified_pair (j:=16486) (d:=135) p4349402363 p4349402633 (by decide +kernel))
private theorem p33461 : Nat.Prime 33461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p167305001 : Nat.Prime 167305001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 4), (33461, 1)]) (.cons p2 (.cons p5 (.cons p33461 .nil))) (by decide +kernel)
private theorem p4349930027 : Nat.Prime 4349930027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (167305001, 1)]) (.cons p2 (.cons p13 (.cons p167305001 .nil))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p12281 : Nat.Prime 12281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p307 .nil))) (by decide +kernel)
private theorem p4349930201 : Nat.Prime 4349930201 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (5, 2), (7, 1), (11, 1), (23, 1), (12281, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p23 (.cons p12281 .nil)))))) (by decide +kernel)
private theorem row16487 : Covered 16487 16488 :=
  one (certified_pair (j:=16487) (d:=87) p4349930027 p4349930201 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p120846031 : Nat.Prime 120846031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (211, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p211 (.cons p1123 .nil)))))) (by decide +kernel)
private theorem p4350457117 : Nat.Prime 4350457117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (120846031, 1)]) (.cons p2 (.cons p3 (.cons p120846031 .nil))) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p47977 : Nat.Prime 47977 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1999, 1)]) (.cons p2 (.cons p3 (.cons p1999 .nil))) (by decide +kernel)
private theorem p4350458407 : Nat.Prime 4350458407 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (127, 1), (47977, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p127 (.cons p47977 .nil)))))) (by decide +kernel)
private theorem row16488 : Covered 16488 16489 :=
  one (certified_pair (j:=16488) (d:=645) p4350457117 p4350458407 (by decide +kernel))
private theorem p4350985211 : Nat.Prime 4350985211 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (23, 1), (263, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p23 (.cons p263 (.cons p503 .nil))))))) (by decide +kernel)
private theorem p625861 : Nat.Prime 625861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p61 .nil))))) (by decide +kernel)
private theorem p4350985673 : Nat.Prime 4350985673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (79, 1), (625861, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p625861 .nil)))) (by decide +kernel)
private theorem row16489 : Covered 16489 16490 :=
  one (certified_pair (j:=16489) (d:=231) p4350985211 p4350985673 (by decide +kernel))
private theorem p1096099 : Nat.Prime 1096099 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (31, 1), (71, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p71 (.cons p83 .nil))))) (by decide +kernel)
private theorem p4351513031 : Nat.Prime 4351513031 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (397, 1), (1096099, 1)]) (.cons p2 (.cons p5 (.cons p397 (.cons p1096099 .nil)))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p11273 : Nat.Prime 11273 :=
  certified_prime (a:=3) (f:=[(2, 3), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p4351513277 : Nat.Prime 4351513277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (283, 1), (11273, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p283 (.cons p11273 .nil))))) (by decide +kernel)
private theorem row16490 : Covered 16490 16491 :=
  one (certified_pair (j:=16490) (d:=123) p4351513031 p4351513277 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p4352040757 : Nat.Prime 4352040757 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (1571, 1), (10993, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1571 (.cons p10993 .nil))))) (by decide +kernel)
private theorem p391441 : Nat.Prime 391441 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p233 .nil))))) (by decide +kernel)
private theorem p4352041039 : Nat.Prime 4352041039 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (109, 1), (391441, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 (.cons p391441 .nil))))) (by decide +kernel)
private theorem row16491 : Covered 16491 16492 :=
  one (certified_pair (j:=16491) (d:=141) p4352040757 p4352041039 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p159739 : Nat.Prime 159739 :=
  certified_prime (a:=22) (f:=[(2, 1), (3, 1), (79, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p337 .nil)))) (by decide +kernel)
private theorem p41851619 : Nat.Prime 41851619 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (159739, 1)]) (.cons p2 (.cons p131 (.cons p159739 .nil))) (by decide +kernel)
private theorem p4352568377 : Nat.Prime 4352568377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (41851619, 1)]) (.cons p2 (.cons p13 (.cons p41851619 .nil))) (by decide +kernel)
private theorem p5244059 : Nat.Prime 5244059 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (89, 1), (1733, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p1733 .nil)))) (by decide +kernel)
private theorem p4352568971 : Nat.Prime 4352568971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (83, 1), (5244059, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p5244059 .nil)))) (by decide +kernel)
private theorem row16492 : Covered 16492 16493 :=
  one (certified_pair (j:=16492) (d:=297) p4352568377 p4352568971 (by decide +kernel))
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p6571 : Nat.Prime 6571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p144563 : Nat.Prime 144563 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (6571, 1)]) (.cons p2 (.cons p11 (.cons p6571 .nil))) (by decide +kernel)
private theorem p289127 : Nat.Prime 289127 :=
  certified_prime (a:=5) (f:=[(2, 1), (144563, 1)]) (.cons p2 (.cons p144563 .nil)) (by decide +kernel)
private theorem p4353096113 : Nat.Prime 4353096113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (941, 1), (289127, 1)]) (.cons p2 (.cons p941 (.cons p289127 .nil))) (by decide +kernel)
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4353096851 : Nat.Prime 4353096851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (83, 1), (331, 1), (3169, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p331 (.cons p3169 .nil))))) (by decide +kernel)
private theorem row16493 : Covered 16493 16494 :=
  one (certified_pair (j:=16493) (d:=369) p4353096113 p4353096851 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p4353624211 : Nat.Prime 4353624211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 2), (457, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p457 (.cons p1879 .nil)))))) (by decide +kernel)
private theorem p44201 : Nat.Prime 44201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1591237 : Nat.Prime 1591237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (44201, 1)]) (.cons p2 (.cons p3 (.cons p44201 .nil))) (by decide +kernel)
private theorem p4353624433 : Nat.Prime 4353624433 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (19, 1), (1591237, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1591237 .nil)))) (by decide +kernel)
private theorem row16494 : Covered 16494 16495 :=
  one (certified_pair (j:=16494) (d:=111) p4353624211 p4353624433 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p114582947 : Nat.Prime 114582947 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (811, 1), (1723, 1)]) (.cons p2 (.cons p41 (.cons p811 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p4354151987 : Nat.Prime 4354151987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (114582947, 1)]) (.cons p2 (.cons p19 (.cons p114582947 .nil))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4354152401 : Nat.Prime 4354152401 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 2), (13, 1), (631, 1), (1327, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p631 (.cons p1327 .nil))))) (by decide +kernel)
private theorem row16495 : Covered 16495 16496 :=
  one (certified_pair (j:=16495) (d:=207) p4354151987 p4354152401 (by decide +kernel))
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p88463 : Nat.Prime 88463 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4021, 1)]) (.cons p2 (.cons p11 (.cons p4021 .nil))) (by decide +kernel)
private theorem p4354679639 : Nat.Prime 4354679639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (151, 1), (163, 1), (88463, 1)]) (.cons p2 (.cons p151 (.cons p163 (.cons p88463 .nil)))) (by decide +kernel)
private theorem p8867 : Nat.Prime 8867 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p70937 : Nat.Prime 70937 :=
  certified_prime (a:=3) (f:=[(2, 3), (8867, 1)]) (.cons p2 (.cons p8867 .nil)) (by decide +kernel)
private theorem p4354680557 : Nat.Prime 4354680557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (103, 1), (149, 1), (70937, 1)]) (.cons p2 (.cons p103 (.cons p149 (.cons p70937 .nil)))) (by decide +kernel)
private theorem row16496 : Covered 16496 16497 :=
  one (certified_pair (j:=16496) (d:=459) p4354679639 p4354680557 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p4355207347 : Nat.Prime 4355207347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (89, 1), (677, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p677 (.cons p1721 .nil)))))) (by decide +kernel)
private theorem p6048901 : Nat.Prime 6048901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (11, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p4355208721 : Nat.Prime 4355208721 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (6048901, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6048901 .nil)))) (by decide +kernel)
private theorem row16497 : Covered 16497 16498 :=
  one (certified_pair (j:=16497) (d:=687) p4355207347 p4355208721 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p5018129 : Nat.Prime 5018129 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (19, 1), (971, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p971 .nil)))) (by decide +kernel)
private theorem p311123999 : Nat.Prime 311123999 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (5018129, 1)]) (.cons p2 (.cons p31 (.cons p5018129 .nil))) (by decide +kernel)
private theorem p4355735987 : Nat.Prime 4355735987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (311123999, 1)]) (.cons p2 (.cons p7 (.cons p311123999 .nil))) (by decide +kernel)
private theorem p8647 : Nat.Prime 8647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p4355736017 : Nat.Prime 4355736017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (1657, 1), (8647, 1)]) (.cons p2 (.cons p19 (.cons p1657 (.cons p8647 .nil)))) (by decide +kernel)
private theorem row16498 : Covered 16498 16499 :=
  one (certified_pair (j:=16498) (d:=15) p4355735987 p4355736017 (by decide +kernel))
private theorem p10687 : Nat.Prime 10687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 .nil)))) (by decide +kernel)
private theorem p64123 : Nat.Prime 64123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (10687, 1)]) (.cons p2 (.cons p3 (.cons p10687 .nil))) (by decide +kernel)
private theorem p1410707 : Nat.Prime 1410707 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (64123, 1)]) (.cons p2 (.cons p11 (.cons p64123 .nil))) (by decide +kernel)
private theorem p11285657 : Nat.Prime 11285657 :=
  certified_prime (a:=3) (f:=[(2, 3), (1410707, 1)]) (.cons p2 (.cons p1410707 .nil)) (by decide +kernel)
private theorem p4356263603 : Nat.Prime 4356263603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (193, 1), (11285657, 1)]) (.cons p2 (.cons p193 (.cons p11285657 .nil))) (by decide +kernel)
private theorem p21523 : Nat.Prime 21523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p211 .nil)))) (by decide +kernel)
private theorem p473507 : Nat.Prime 473507 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (21523, 1)]) (.cons p2 (.cons p11 (.cons p21523 .nil))) (by decide +kernel)
private theorem p4356264401 : Nat.Prime 4356264401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (23, 1), (473507, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p473507 .nil)))) (by decide +kernel)
private theorem row16499 : Covered 16499 16500 :=
  one (certified_pair (j:=16499) (d:=399) p4356263603 p4356264401 (by decide +kernel))
private theorem p11087 : Nat.Prime 11087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p241 .nil))) (by decide +kernel)
private theorem p4356791869 : Nat.Prime 4356791869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (229, 1), (11087, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p229 (.cons p11087 .nil)))))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p47939 : Nat.Prime 47939 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2179, 1)]) (.cons p2 (.cons p11 (.cons p2179 .nil))) (by decide +kernel)
private theorem p4356792199 : Nat.Prime 4356792199 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (11, 1), (17, 1), (47939, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p47939 .nil))))) (by decide +kernel)
private theorem row16500 : Covered 16500 16501 :=
  one (certified_pair (j:=16500) (d:=165) p4356791869 p4356792199 (by decide +kernel))
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p32999 : Nat.Prime 32999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2357, 1)]) (.cons p2 (.cons p7 (.cons p2357 .nil))) (by decide +kernel)
private theorem p4357319957 : Nat.Prime 4357319957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (3001, 1), (32999, 1)]) (.cons p2 (.cons p11 (.cons p3001 (.cons p32999 .nil)))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4357320239 : Nat.Prime 4357320239 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (23, 1), (29, 2), (163, 1), (691, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p163 (.cons p691 .nil))))) (by decide +kernel)
private theorem row16501 : Covered 16501 16502 :=
  one (certified_pair (j:=16501) (d:=141) p4357319957 p4357320239 (by decide +kernel))
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p189901 : Nat.Prime 189901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 .nil)))) (by decide +kernel)
private theorem p4357848149 : Nat.Prime 4357848149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5737, 1), (189901, 1)]) (.cons p2 (.cons p5737 (.cons p189901 .nil))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p5851 : Nat.Prime 5851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p128172007 : Nat.Prime 128172007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1217, 1), (5851, 1)]) (.cons p2 (.cons p3 (.cons p1217 (.cons p5851 .nil)))) (by decide +kernel)
private theorem p4357848239 : Nat.Prime 4357848239 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (17, 1), (128172007, 1)]) (.cons p2 (.cons p17 (.cons p128172007 .nil))) (by decide +kernel)
private theorem row16502 : Covered 16502 16503 :=
  one (certified_pair (j:=16502) (d:=45) p4357848149 p4357848239 (by decide +kernel))
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p785293 : Nat.Prime 785293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (2111, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2111 .nil)))) (by decide +kernel)
private theorem p4358376151 : Nat.Prime 4358376151 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (37, 1), (785293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p785293 .nil))))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p6155899 : Nat.Prime 6155899 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p1423 .nil))))) (by decide +kernel)
private theorem p4358376493 : Nat.Prime 4358376493 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (59, 1), (6155899, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p6155899 .nil)))) (by decide +kernel)
private theorem row16503 : Covered 16503 16504 :=
  one (certified_pair (j:=16503) (d:=171) p4358376151 p4358376493 (by decide +kernel))
private theorem p9729697 : Nat.Prime 9729697 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (43, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2357 .nil)))) (by decide +kernel)
private theorem p4358904257 : Nat.Prime 4358904257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (9729697, 1)]) (.cons p2 (.cons p7 (.cons p9729697 .nil))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1125169 : Nat.Prime 1125169 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (2131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2131 .nil)))) (by decide +kernel)
private theorem p4358904707 : Nat.Prime 4358904707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (149, 1), (1125169, 1)]) (.cons p2 (.cons p13 (.cons p149 (.cons p1125169 .nil)))) (by decide +kernel)
private theorem row16504 : Covered 16504 16505 :=
  one (certified_pair (j:=16504) (d:=225) p4358904257 p4358904707 (by decide +kernel))
private theorem p135151 : Nat.Prime 135151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2432719 : Nat.Prime 2432719 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (135151, 1)]) (.cons p2 (.cons p3 (.cons p135151 .nil))) (by decide +kernel)
private theorem p4359432449 : Nat.Prime 4359432449 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (7, 1), (2432719, 1)]) (.cons p2 (.cons p7 (.cons p2432719 .nil))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p2179716449 : Nat.Prime 2179716449 :=
  certified_prime (a:=6) (f:=[(2, 5), (7, 1), (13, 1), (191, 1), (3919, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p191 (.cons p3919 .nil))))) (by decide +kernel)
private theorem p4359432899 : Nat.Prime 4359432899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2179716449, 1)]) (.cons p2 (.cons p2179716449 .nil)) (by decide +kernel)
private theorem row16505 : Covered 16505 16506 :=
  one (certified_pair (j:=16505) (d:=225) p4359432449 p4359432899 (by decide +kernel))
private theorem p99679 : Nat.Prime 99679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p449 .nil)))) (by decide +kernel)
private theorem p726659911 : Nat.Prime 726659911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 6), (5, 1), (99679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p99679 .nil)))) (by decide +kernel)
private theorem p4359959467 : Nat.Prime 4359959467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (726659911, 1)]) (.cons p2 (.cons p3 (.cons p726659911 .nil))) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p47149 : Nat.Prime 47149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3929, 1)]) (.cons p2 (.cons p3 (.cons p3929 .nil))) (by decide +kernel)
private theorem p4359962329 : Nat.Prime 4359962329 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (3853, 1), (47149, 1)]) (.cons p2 (.cons p3 (.cons p3853 (.cons p47149 .nil)))) (by decide +kernel)
private theorem row16506 : Covered 16506 16507 :=
  one (certified_pair (j:=16506) (d:=1431) p4359959467 p4359962329 (by decide +kernel))
private theorem p31379 : Nat.Prime 31379 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (541, 1)]) (.cons p2 (.cons p29 (.cons p541 .nil))) (by decide +kernel)
private theorem p69481 : Nat.Prime 69481 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p4360488599 : Nat.Prime 4360488599 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (31379, 1), (69481, 1)]) (.cons p2 (.cons p31379 (.cons p69481 .nil))) (by decide +kernel)
private theorem p18191 : Nat.Prime 18191 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p107 .nil)))) (by decide +kernel)
private theorem p36383 : Nat.Prime 36383 :=
  certified_prime (a:=5) (f:=[(2, 1), (18191, 1)]) (.cons p2 (.cons p18191 .nil)) (by decide +kernel)
private theorem p72767 : Nat.Prime 72767 :=
  certified_prime (a:=5) (f:=[(2, 1), (36383, 1)]) (.cons p2 (.cons p36383 .nil)) (by decide +kernel)
private theorem p4360489709 : Nat.Prime 4360489709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (71, 1), (211, 1), (72767, 1)]) (.cons p2 (.cons p71 (.cons p211 (.cons p72767 .nil)))) (by decide +kernel)
private theorem row16507 : Covered 16507 16508 :=
  one (certified_pair (j:=16507) (d:=555) p4360488599 p4360489709 (by decide +kernel))
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4361017121 : Nat.Prime 4361017121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (23, 1), (359, 1), (3301, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p359 (.cons p3301 .nil))))) (by decide +kernel)
private theorem p4361017763 : Nat.Prime 4361017763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (53, 1), (97, 1), (197, 1), (2153, 1)]) (.cons p2 (.cons p53 (.cons p97 (.cons p197 (.cons p2153 .nil))))) (by decide +kernel)
private theorem row16508 : Covered 16508 16509 :=
  one (certified_pair (j:=16508) (d:=321) p4361017121 p4361017763 (by decide +kernel))
private theorem p17307721 : Nat.Prime 17307721 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (131, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p367 .nil))))) (by decide +kernel)
private theorem p4361545693 : Nat.Prime 4361545693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (17307721, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17307721 .nil)))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p1498813 : Nat.Prime 1498813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (2549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2549 .nil)))) (by decide +kernel)
private theorem p4361545831 : Nat.Prime 4361545831 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (97, 1), (1498813, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p1498813 .nil))))) (by decide +kernel)
private theorem row16509 : Covered 16509 16510 :=
  one (certified_pair (j:=16509) (d:=69) p4361545693 p4361545831 (by decide +kernel))
private theorem p117361 : Nat.Prime 117361 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p4362073649 : Nat.Prime 4362073649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (23, 1), (101, 1), (117361, 1)]) (.cons p2 (.cons p23 (.cons p101 (.cons p117361 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p23873 : Nat.Prime 23873 :=
  certified_prime (a:=3) (f:=[(2, 6), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p272629661 : Nat.Prime 272629661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (571, 1), (23873, 1)]) (.cons p2 (.cons p5 (.cons p571 (.cons p23873 .nil)))) (by decide +kernel)
private theorem p2181037289 : Nat.Prime 2181037289 :=
  certified_prime (a:=3) (f:=[(2, 3), (272629661, 1)]) (.cons p2 (.cons p272629661 .nil)) (by decide +kernel)
private theorem p4362074579 : Nat.Prime 4362074579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2181037289, 1)]) (.cons p2 (.cons p2181037289 .nil)) (by decide +kernel)
private theorem row16510 : Covered 16510 16511 :=
  one (certified_pair (j:=16510) (d:=465) p4362073649 p4362074579 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p10853 : Nat.Prime 10853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2713, 1)]) (.cons p2 (.cons p2713 .nil)) (by decide +kernel)
private theorem p100493 : Nat.Prime 100493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p97 .nil)))) (by decide +kernel)
private theorem p4362602117 : Nat.Prime 4362602117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (10853, 1), (100493, 1)]) (.cons p2 (.cons p10853 (.cons p100493 .nil))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p6277 : Nat.Prime 6277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p4362602879 : Nat.Prime 4362602879 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (23, 1), (29, 1), (521, 1), (6277, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p521 (.cons p6277 .nil))))) (by decide +kernel)
private theorem row16511 : Covered 16511 16512 :=
  one (certified_pair (j:=16511) (d:=381) p4362602117 p4362602879 (by decide +kernel))
private theorem p93229 : Nat.Prime 93229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p457 .nil)))) (by decide +kernel)
private theorem p372917 : Nat.Prime 372917 :=
  certified_prime (a:=2) (f:=[(2, 2), (93229, 1)]) (.cons p2 (.cons p93229 .nil)) (by decide +kernel)
private theorem p2237503 : Nat.Prime 2237503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (372917, 1)]) (.cons p2 (.cons p3 (.cons p372917 .nil))) (by decide +kernel)
private theorem p4363130851 : Nat.Prime 4363130851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (2237503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2237503 .nil))))) (by decide +kernel)
private theorem p4363130977 : Nat.Prime 4363130977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (181, 1), (293, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p293 (.cons p857 .nil))))) (by decide +kernel)
private theorem row16512 : Covered 16512 16513 :=
  one (certified_pair (j:=16512) (d:=63) p4363130851 p4363130977 (by decide +kernel))
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p327209 : Nat.Prime 327209 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (5843, 1)]) (.cons p2 (.cons p7 (.cons p5843 .nil))) (by decide +kernel)
private theorem p2181829613 : Nat.Prime 2181829613 :=
  certified_prime (a:=2) (f:=[(2, 2), (1667, 1), (327209, 1)]) (.cons p2 (.cons p1667 (.cons p327209 .nil))) (by decide +kernel)
private theorem p4363659227 : Nat.Prime 4363659227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2181829613, 1)]) (.cons p2 (.cons p2181829613 .nil)) (by decide +kernel)
private theorem p43051 : Nat.Prime 43051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 .nil))))) (by decide +kernel)
private theorem p430511 : Nat.Prime 430511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43051, 1)]) (.cons p2 (.cons p5 (.cons p43051 .nil))) (by decide +kernel)
private theorem p4363659497 : Nat.Prime 4363659497 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (181, 1), (430511, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p430511 .nil)))) (by decide +kernel)
private theorem row16513 : Covered 16513 16514 :=
  one (certified_pair (j:=16513) (d:=135) p4363659227 p4363659497 (by decide +kernel))
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p33037 : Nat.Prime 33037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2753 .nil))) (by decide +kernel)
private theorem p4364187701 : Nat.Prime 4364187701 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (5, 2), (1321, 1), (33037, 1)]) (.cons p2 (.cons p5 (.cons p1321 (.cons p33037 .nil)))) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p280583 : Nat.Prime 280583 :=
  certified_prime (a:=7) (f:=[(2, 1), (53, 1), (2647, 1)]) (.cons p2 (.cons p53 (.cons p2647 .nil))) (by decide +kernel)
private theorem p4364187983 : Nat.Prime 4364187983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (101, 1), (280583, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p101 (.cons p280583 .nil))))) (by decide +kernel)
private theorem row16514 : Covered 16514 16515 :=
  one (certified_pair (j:=16514) (d:=141) p4364187701 p4364187983 (by decide +kernel))
private theorem p29473 : Nat.Prime 29473 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p4364715517 : Nat.Prime 4364715517 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (41, 1), (43, 1), (29473, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p43 (.cons p29473 .nil)))))) (by decide +kernel)
private theorem p120539 : Nat.Prime 120539 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (5479, 1)]) (.cons p2 (.cons p11 (.cons p5479 .nil))) (by decide +kernel)
private theorem p4364717191 : Nat.Prime 4364717191 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (71, 1), (120539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p71 (.cons p120539 .nil)))))) (by decide +kernel)
private theorem row16515 : Covered 16515 16516 :=
  one (certified_pair (j:=16515) (d:=837) p4364715517 p4364717191 (by decide +kernel))
private theorem p6047 : Nat.Prime 6047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3023, 1)]) (.cons p2 (.cons p3023 .nil)) (by decide +kernel)
private theorem p4365244643 : Nat.Prime 4365244643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 2), (19, 1), (157, 1), (6047, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p157 (.cons p6047 .nil))))) (by decide +kernel)
private theorem p13641391 : Nat.Prime 13641391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (59, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p367 .nil)))))) (by decide +kernel)
private theorem p136413911 : Nat.Prime 136413911 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (13641391, 1)]) (.cons p2 (.cons p5 (.cons p13641391 .nil))) (by decide +kernel)
private theorem p4365245153 : Nat.Prime 4365245153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (136413911, 1)]) (.cons p2 (.cons p136413911 .nil)) (by decide +kernel)
private theorem row16516 : Covered 16516 16517 :=
  one (certified_pair (j:=16516) (d:=255) p4365244643 p4365245153 (by decide +kernel))
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p71039 : Nat.Prime 71039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (3229, 1)]) (.cons p2 (.cons p11 (.cons p3229 .nil))) (by decide +kernel)
private theorem p47454053 : Nat.Prime 47454053 :=
  certified_prime (a:=2) (f:=[(2, 2), (167, 1), (71039, 1)]) (.cons p2 (.cons p167 (.cons p71039 .nil))) (by decide +kernel)
private theorem p4365772877 : Nat.Prime 4365772877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (47454053, 1)]) (.cons p2 (.cons p23 (.cons p47454053 .nil))) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p4365774071 : Nat.Prime 4365774071 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (7, 2), (47, 1), (163, 1), (1163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p163 (.cons p1163 .nil)))))) (by decide +kernel)
private theorem row16517 : Covered 16517 16518 :=
  one (certified_pair (j:=16517) (d:=597) p4365772877 p4365774071 (by decide +kernel))
private theorem p4177 : Nat.Prime 4177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p23474741 : Nat.Prime 23474741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (281, 1), (4177, 1)]) (.cons p2 (.cons p5 (.cons p281 (.cons p4177 .nil)))) (by decide +kernel)
private theorem p4366301827 : Nat.Prime 4366301827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (23474741, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p23474741 .nil)))) (by decide +kernel)
private theorem p4366302337 : Nat.Prime 4366302337 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 7), (3, 2), (11, 1), (23, 1), (71, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p71 (.cons p211 .nil)))))) (by decide +kernel)
private theorem row16518 : Covered 16518 16519 :=
  one (certified_pair (j:=16518) (d:=255) p4366301827 p4366302337 (by decide +kernel))
private theorem p11321 : Nat.Prime 11321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p283 .nil))) (by decide +kernel)
private theorem p1086817 : Nat.Prime 1086817 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11321, 1)]) (.cons p2 (.cons p3 (.cons p11321 .nil))) (by decide +kernel)
private theorem p4366830707 : Nat.Prime 4366830707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (41, 1), (1086817, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p1086817 .nil)))) (by decide +kernel)
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p51043 : Nat.Prime 51043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p181 .nil)))) (by decide +kernel)
private theorem p4366830737 : Nat.Prime 4366830737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5347, 1), (51043, 1)]) (.cons p2 (.cons p5347 (.cons p51043 .nil))) (by decide +kernel)
private theorem row16519 : Covered 16519 16520 :=
  one (certified_pair (j:=16519) (d:=15) p4366830707 p4366830737 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p42451 : Nat.Prime 42451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 .nil)))) (by decide +kernel)
private theorem p4367358881 : Nat.Prime 4367358881 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (643, 1), (42451, 1)]) (.cons p2 (.cons p5 (.cons p643 (.cons p42451 .nil)))) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p4367359907 : Nat.Prime 4367359907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (13, 1), (1223, 1), (2803, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1223 (.cons p2803 .nil))))) (by decide +kernel)
private theorem row16520 : Covered 16520 16521 :=
  one (certified_pair (j:=16520) (d:=513) p4367358881 p4367359907 (by decide +kernel))
private theorem p2843677 : Nat.Prime 2843677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (43, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p167 .nil))))) (by decide +kernel)
private theorem p45498833 : Nat.Prime 45498833 :=
  certified_prime (a:=3) (f:=[(2, 4), (2843677, 1)]) (.cons p2 (.cons p2843677 .nil)) (by decide +kernel)
private theorem p4367887969 : Nat.Prime 4367887969 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 5), (3, 1), (45498833, 1)]) (.cons p2 (.cons p3 (.cons p45498833 .nil))) (by decide +kernel)
private theorem p109159 : Nat.Prime 109159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p113 .nil))))) (by decide +kernel)
private theorem p4367888227 : Nat.Prime 4367888227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (13, 1), (19, 1), (109159, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p109159 .nil))))) (by decide +kernel)
private theorem row16521 : Covered 16521 16522 :=
  one (certified_pair (j:=16521) (d:=129) p4367887969 p4367888227 (by decide +kernel))
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p135623 : Nat.Prime 135623 :=
  certified_prime (a:=10) (f:=[(2, 1), (19, 1), (43, 1), (83, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p83 .nil)))) (by decide +kernel)
private theorem p4368416831 : Nat.Prime 4368416831 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (3221, 1), (135623, 1)]) (.cons p2 (.cons p5 (.cons p3221 (.cons p135623 .nil)))) (by decide +kernel)
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p4368416837 : Nat.Prime 4368416837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (4721, 2)]) (.cons p2 (.cons p7 (.cons p4721 .nil))) (by decide +kernel)
private theorem row16522 : Covered 16522 16523 :=
  one (certified_pair (j:=16522) (d:=3) p4368416831 p4368416837 (by decide +kernel))
private theorem p36007 : Nat.Prime 36007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p353 .nil)))) (by decide +kernel)
private theorem p4368945353 : Nat.Prime 4368945353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (523, 1), (36007, 1)]) (.cons p2 (.cons p29 (.cons p523 (.cons p36007 .nil)))) (by decide +kernel)
private theorem p4368945851 : Nat.Prime 4368945851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (103, 1), (281, 1), (3019, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p281 (.cons p3019 .nil))))) (by decide +kernel)
private theorem row16523 : Covered 16523 16524 :=
  one (certified_pair (j:=16523) (d:=249) p4368945353 p4368945851 (by decide +kernel))
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p10403509 : Nat.Prime 10403509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (811, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p811 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p4369473781 : Nat.Prime 4369473781 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (10403509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p10403509 .nil))))) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p12041 : Nat.Prime 12041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p24083 : Nat.Prime 24083 :=
  certified_prime (a:=2) (f:=[(2, 1), (12041, 1)]) (.cons p2 (.cons p12041 .nil)) (by decide +kernel)
private theorem p4369475023 : Nat.Prime 4369475023 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (2749, 1), (24083, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2749 (.cons p24083 .nil))))) (by decide +kernel)
private theorem row16524 : Covered 16524 16525 :=
  one (certified_pair (j:=16524) (d:=621) p4369473781 p4369475023 (by decide +kernel))
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p1056577 : Nat.Prime 1056577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (5503, 1)]) (.cons p2 (.cons p3 (.cons p5503 .nil))) (by decide +kernel)
private theorem p99318239 : Nat.Prime 99318239 :=
  certified_prime (a:=11) (f:=[(2, 1), (47, 1), (1056577, 1)]) (.cons p2 (.cons p47 (.cons p1056577 .nil))) (by decide +kernel)
private theorem p4370002517 : Nat.Prime 4370002517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (99318239, 1)]) (.cons p2 (.cons p11 (.cons p99318239 .nil))) (by decide +kernel)
private theorem p81001 : Nat.Prime 81001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 4), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4370003951 : Nat.Prime 4370003951 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 2), (13, 1), (83, 1), (81001, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83 (.cons p81001 .nil))))) (by decide +kernel)
private theorem row16525 : Covered 16525 16526 :=
  one (certified_pair (j:=16525) (d:=717) p4370002517 p4370003951 (by decide +kernel))
private theorem p13883 : Nat.Prime 13883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p631 .nil))) (by decide +kernel)
private theorem p83299 : Nat.Prime 83299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13883, 1)]) (.cons p2 (.cons p3 (.cons p13883 .nil))) (by decide +kernel)
private theorem p4370531933 : Nat.Prime 4370531933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (1009, 1), (83299, 1)]) (.cons p2 (.cons p13 (.cons p1009 (.cons p83299 .nil)))) (by decide +kernel)
private theorem p140297 : Nat.Prime 140297 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p71 .nil)))) (by decide +kernel)
private theorem p37038409 : Nat.Prime 37038409 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (11, 1), (140297, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p140297 .nil)))) (by decide +kernel)
private theorem p4370532263 : Nat.Prime 4370532263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (37038409, 1)]) (.cons p2 (.cons p59 (.cons p37038409 .nil))) (by decide +kernel)
private theorem row16526 : Covered 16526 16527 :=
  one (certified_pair (j:=16526) (d:=165) p4370531933 p4370532263 (by decide +kernel))
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p9713467 : Nat.Prime 9713467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 2), (3671, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3671 .nil)))) (by decide +kernel)
private theorem p4371060151 : Nat.Prime 4371060151 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (9713467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9713467 .nil)))) (by decide +kernel)
private theorem p185089 : Nat.Prime 185089 :=
  certified_prime (a:=19) (f:=[(2, 8), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p364255153 : Nat.Prime 364255153 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (41, 1), (185089, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p185089 .nil)))) (by decide +kernel)
private theorem p4371061837 : Nat.Prime 4371061837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (364255153, 1)]) (.cons p2 (.cons p3 (.cons p364255153 .nil))) (by decide +kernel)
private theorem row16527 : Covered 16527 16528 :=
  one (certified_pair (j:=16527) (d:=843) p4371060151 p4371061837 (by decide +kernel))
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p12097 : Nat.Prime 12097 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4371589667 : Nat.Prime 4371589667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (101, 1), (1789, 1), (12097, 1)]) (.cons p2 (.cons p101 (.cons p1789 (.cons p12097 .nil)))) (by decide +kernel)
private theorem p136612193 : Nat.Prime 136612193 :=
  certified_prime (a:=3) (f:=[(2, 5), (887, 1), (4813, 1)]) (.cons p2 (.cons p887 (.cons p4813 .nil))) (by decide +kernel)
private theorem p4371590177 : Nat.Prime 4371590177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (136612193, 1)]) (.cons p2 (.cons p136612193 .nil)) (by decide +kernel)
private theorem row16528 : Covered 16528 16529 :=
  one (certified_pair (j:=16528) (d:=255) p4371589667 p4371590177 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p5879 : Nat.Prime 5879 :=
  certified_prime (a:=11) (f:=[(2, 1), (2939, 1)]) (.cons p2 (.cons p2939 .nil)) (by decide +kernel)
private theorem p4372118237 : Nat.Prime 4372118237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (89, 1), (2089, 1), (5879, 1)]) (.cons p2 (.cons p89 (.cons p2089 (.cons p5879 .nil)))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p18119 : Nat.Prime 18119 :=
  certified_prime (a:=17) (f:=[(2, 1), (9059, 1)]) (.cons p2 (.cons p9059 .nil)) (by decide +kernel)
private theorem p905951 : Nat.Prime 905951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (18119, 1)]) (.cons p2 (.cons p5 (.cons p18119 .nil))) (by decide +kernel)
private theorem p4372119527 : Nat.Prime 4372119527 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (19, 1), (127, 1), (905951, 1)]) (.cons p2 (.cons p19 (.cons p127 (.cons p905951 .nil)))) (by decide +kernel)
private theorem row16529 : Covered 16529 16530 :=
  one (certified_pair (j:=16529) (d:=645) p4372118237 p4372119527 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p4372647649 : Nat.Prime 4372647649 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 1), (59, 1), (541, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p541 (.cons p1427 .nil))))) (by decide +kernel)
private theorem p29443 : Nat.Prime 29443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p701 .nil)))) (by decide +kernel)
private theorem p471089 : Nat.Prime 471089 :=
  certified_prime (a:=3) (f:=[(2, 4), (29443, 1)]) (.cons p2 (.cons p29443 .nil)) (by decide +kernel)
private theorem p4372648099 : Nat.Prime 4372648099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1), (471089, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p471089 .nil)))))) (by decide +kernel)
private theorem row16530 : Covered 16530 16531 :=
  one (certified_pair (j:=16530) (d:=225) p4372647649 p4372648099 (by decide +kernel))
private theorem p85121 : Nat.Prime 85121 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p28770899 : Nat.Prime 28770899 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 2), (85121, 1)]) (.cons p2 (.cons p13 (.cons p85121 .nil))) (by decide +kernel)
private theorem p4373176649 : Nat.Prime 4373176649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (28770899, 1)]) (.cons p2 (.cons p19 (.cons p28770899 .nil))) (by decide +kernel)
private theorem p7103 : Nat.Prime 7103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p2102489 : Nat.Prime 2102489 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (7103, 1)]) (.cons p2 (.cons p37 (.cons p7103 .nil))) (by decide +kernel)
private theorem p168199121 : Nat.Prime 168199121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (2102489, 1)]) (.cons p2 (.cons p5 (.cons p2102489 .nil))) (by decide +kernel)
private theorem p4373177147 : Nat.Prime 4373177147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (168199121, 1)]) (.cons p2 (.cons p13 (.cons p168199121 .nil))) (by decide +kernel)
private theorem row16531 : Covered 16531 16532 :=
  one (certified_pair (j:=16531) (d:=249) p4373176649 p4373177147 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p6569 : Nat.Prime 6569 :=
  certified_prime (a:=3) (f:=[(2, 3), (821, 1)]) (.cons p2 (.cons p821 .nil)) (by decide +kernel)
private theorem p4373705891 : Nat.Prime 4373705891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (139, 1), (479, 1), (6569, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p479 (.cons p6569 .nil))))) (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p41131 : Nat.Prime 41131 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 .nil)))) (by decide +kernel)
private theorem p4373706017 : Nat.Prime 4373706017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (3323, 1), (41131, 1)]) (.cons p2 (.cons p3323 (.cons p41131 .nil))) (by decide +kernel)
private theorem row16532 : Covered 16532 16533 :=
  one (certified_pair (j:=16532) (d:=63) p4373705891 p4373706017 (by decide +kernel))
private theorem p62897 : Nat.Prime 62897 :=
  certified_prime (a:=3) (f:=[(2, 4), (3931, 1)]) (.cons p2 (.cons p3931 .nil)) (by decide +kernel)
private theorem p4374234763 : Nat.Prime 4374234763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (173, 1), (62897, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p173 (.cons p62897 .nil))))) (by decide +kernel)
private theorem p23563 : Nat.Prime 23563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p4374235321 : Nat.Prime 4374235321 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (17, 1), (23563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p23563 .nil))))))) (by decide +kernel)
private theorem row16533 : Covered 16533 16534 :=
  one (certified_pair (j:=16533) (d:=279) p4374234763 p4374235321 (by decide +kernel))
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p4374764123 : Nat.Prime 4374764123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (107, 1), (307, 1), (3917, 1)]) (.cons p2 (.cons p17 (.cons p107 (.cons p307 (.cons p3917 .nil))))) (by decide +kernel)
private theorem p13177 : Nat.Prime 13177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p21873821 : Nat.Prime 21873821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (83, 1), (13177, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p13177 .nil)))) (by decide +kernel)
private theorem p4374764201 : Nat.Prime 4374764201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (21873821, 1)]) (.cons p2 (.cons p5 (.cons p21873821 .nil))) (by decide +kernel)
private theorem row16534 : Covered 16534 16535 :=
  one (certified_pair (j:=16534) (d:=39) p4374764123 p4374764201 (by decide +kernel))
private theorem p293999 : Nat.Prime 293999 :=
  certified_prime (a:=23) (f:=[(2, 1), (17, 1), (8647, 1)]) (.cons p2 (.cons p17 (.cons p8647 .nil))) (by decide +kernel)
private theorem p4375293119 : Nat.Prime 4375293119 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (1063, 1), (293999, 1)]) (.cons p2 (.cons p7 (.cons p1063 (.cons p293999 .nil)))) (by decide +kernel)
private theorem p10531 : Nat.Prime 10531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p103867 : Nat.Prime 103867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2473, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2473 .nil)))) (by decide +kernel)
private theorem p4375293509 : Nat.Prime 4375293509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (10531, 1), (103867, 1)]) (.cons p2 (.cons p10531 (.cons p103867 .nil))) (by decide +kernel)
private theorem row16535 : Covered 16535 16536 :=
  one (certified_pair (j:=16535) (d:=195) p4375293119 p4375293509 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4375822177 : Nat.Prime 4375822177 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 4), (11, 1), (167, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p167 (.cons p919 .nil))))) (by decide +kernel)
private theorem p1093409 : Nat.Prime 1093409 :=
  certified_prime (a:=3) (f:=[(2, 5), (47, 1), (727, 1)]) (.cons p2 (.cons p47 (.cons p727 .nil))) (by decide +kernel)
private theorem p4375822819 : Nat.Prime 4375822819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1), (1093409, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p1093409 .nil))))) (by decide +kernel)
private theorem row16536 : Covered 16536 16537 :=
  one (certified_pair (j:=16536) (d:=321) p4375822177 p4375822819 (by decide +kernel))
private theorem p17401 : Nat.Prime 17401 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4376351501 : Nat.Prime 4376351501 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 3), (503, 1), (17401, 1)]) (.cons p2 (.cons p5 (.cons p503 (.cons p17401 .nil)))) (by decide +kernel)
private theorem p17011 : Nat.Prime 17011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4376351927 : Nat.Prime 4376351927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (307, 1), (419, 1), (17011, 1)]) (.cons p2 (.cons p307 (.cons p419 (.cons p17011 .nil)))) (by decide +kernel)
private theorem row16537 : Covered 16537 16538 :=
  one (certified_pair (j:=16537) (d:=213) p4376351501 p4376351927 (by decide +kernel))
private theorem p29009 : Nat.Prime 29009 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p2668829 : Nat.Prime 2668829 :=
  certified_prime (a:=3) (f:=[(2, 2), (23, 1), (29009, 1)]) (.cons p2 (.cons p23 (.cons p29009 .nil))) (by decide +kernel)
private theorem p5337659 : Nat.Prime 5337659 :=
  certified_prime (a:=2) (f:=[(2, 1), (2668829, 1)]) (.cons p2 (.cons p2668829 .nil)) (by decide +kernel)
private theorem p10675319 : Nat.Prime 10675319 :=
  certified_prime (a:=7) (f:=[(2, 1), (5337659, 1)]) (.cons p2 (.cons p5337659 .nil)) (by decide +kernel)
private theorem p4376880791 : Nat.Prime 4376880791 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (41, 1), (10675319, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p10675319 .nil)))) (by decide +kernel)
private theorem p15619 : Nat.Prime 15619 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p137 .nil)))) (by decide +kernel)
private theorem p4376881133 : Nat.Prime 4376881133 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (13, 1), (17, 1), (317, 1), (15619, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p317 (.cons p15619 .nil))))) (by decide +kernel)
private theorem row16538 : Covered 16538 16539 :=
  one (certified_pair (j:=16538) (d:=171) p4376880791 p4376881133 (by decide +kernel))
private theorem p14479 : Nat.Prime 14479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p127 .nil)))) (by decide +kernel)
private theorem p1476859 : Nat.Prime 1476859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (14479, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p14479 .nil)))) (by decide +kernel)
private theorem p4377410077 : Nat.Prime 4377410077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (19, 1), (1476859, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p1476859 .nil))))) (by decide +kernel)
private theorem p353473 : Nat.Prime 353473 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p5655569 : Nat.Prime 5655569 :=
  certified_prime (a:=3) (f:=[(2, 4), (353473, 1)]) (.cons p2 (.cons p353473 .nil)) (by decide +kernel)
private theorem p4377410407 : Nat.Prime 4377410407 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (5655569, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p5655569 .nil)))) (by decide +kernel)
private theorem row16539 : Covered 16539 16540 :=
  one (certified_pair (j:=16539) (d:=165) p4377410077 p4377410407 (by decide +kernel))
private theorem p2163013 : Nat.Prime 2163013 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (23, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p461 .nil))))) (by decide +kernel)
private theorem p8652053 : Nat.Prime 8652053 :=
  certified_prime (a:=2) (f:=[(2, 2), (2163013, 1)]) (.cons p2 (.cons p2163013 .nil)) (by decide +kernel)
private theorem p4377938819 : Nat.Prime 4377938819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (8652053, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p8652053 .nil)))) (by decide +kernel)
private theorem p28081 : Nat.Prime 28081 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p68405317 : Nat.Prime 68405317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1), (28081, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p28081 .nil))))) (by decide +kernel)
private theorem p4377940289 : Nat.Prime 4377940289 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (68405317, 1)]) (.cons p2 (.cons p68405317 .nil)) (by decide +kernel)
private theorem row16540 : Covered 16540 16541 :=
  one (certified_pair (j:=16540) (d:=735) p4377938819 p4377940289 (by decide +kernel))
private theorem p9533 : Nat.Prime 9533 :=
  certified_prime (a:=2) (f:=[(2, 2), (2383, 1)]) (.cons p2 (.cons p2383 .nil)) (by decide +kernel)
private theorem p4378468769 : Nat.Prime 4378468769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (31, 1), (463, 1), (9533, 1)]) (.cons p2 (.cons p31 (.cons p463 (.cons p9533 .nil)))) (by decide +kernel)
private theorem p10597 : Nat.Prime 10597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p7735811 : Nat.Prime 7735811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (10597, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p10597 .nil)))) (by decide +kernel)
private theorem p4378469027 : Nat.Prime 4378469027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (283, 1), (7735811, 1)]) (.cons p2 (.cons p283 (.cons p7735811 .nil))) (by decide +kernel)
private theorem row16541 : Covered 16541 16542 :=
  one (certified_pair (j:=16541) (d:=129) p4378468769 p4378469027 (by decide +kernel))
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p299603 : Nat.Prime 299603 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (2539, 1)]) (.cons p2 (.cons p59 (.cons p2539 .nil))) (by decide +kernel)
private theorem p12583327 : Nat.Prime 12583327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (299603, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p299603 .nil)))) (by decide +kernel)
private theorem p4378997797 : Nat.Prime 4378997797 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (12583327, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p12583327 .nil)))) (by decide +kernel)
private theorem p7253 : Nat.Prime 7253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p4378998751 : Nat.Prime 4378998751 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 4), (7, 1), (23, 1), (7253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p7253 .nil)))))) (by decide +kernel)
private theorem row16542 : Covered 16542 16543 :=
  one (certified_pair (j:=16542) (d:=477) p4378997797 p4378998751 (by decide +kernel))
private theorem p216551 : Nat.Prime 216551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (61, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p71 .nil)))) (by decide +kernel)
private theorem p27718529 : Nat.Prime 27718529 :=
  certified_prime (a:=3) (f:=[(2, 7), (216551, 1)]) (.cons p2 (.cons p216551 .nil)) (by decide +kernel)
private theorem p4379527583 : Nat.Prime 4379527583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (79, 1), (27718529, 1)]) (.cons p2 (.cons p79 (.cons p27718529 .nil))) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p77023 : Nat.Prime 77023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p389 .nil)))) (by decide +kernel)
private theorem p4379527781 : Nat.Prime 4379527781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (2843, 1), (77023, 1)]) (.cons p2 (.cons p5 (.cons p2843 (.cons p77023 .nil)))) (by decide +kernel)
private theorem row16543 : Covered 16543 16544 :=
  one (certified_pair (j:=16543) (d:=99) p4379527583 p4379527781 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p2194417 : Nat.Prime 2194417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p311 .nil)))) (by decide +kernel)
private theorem p4380056333 : Nat.Prime 4380056333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (499, 1), (2194417, 1)]) (.cons p2 (.cons p499 (.cons p2194417 .nil))) (by decide +kernel)
private theorem p9227 : Nat.Prime 9227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (659, 1)]) (.cons p2 (.cons p7 (.cons p659 .nil))) (by decide +kernel)
private theorem p4336691 : Nat.Prime 4336691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (9227, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p9227 .nil)))) (by decide +kernel)
private theorem p4380057911 : Nat.Prime 4380057911 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (101, 1), (4336691, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p4336691 .nil)))) (by decide +kernel)
private theorem row16544 : Covered 16544 16545 :=
  one (certified_pair (j:=16544) (d:=789) p4380056333 p4380057911 (by decide +kernel))
private theorem p6469 : Nat.Prime 6469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p116443 : Nat.Prime 116443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (6469, 1)]) (.cons p2 (.cons p3 (.cons p6469 .nil))) (by decide +kernel)
private theorem p4380585661 : Nat.Prime 4380585661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (19, 1), (116443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p116443 .nil)))))) (by decide +kernel)
private theorem p104299703 : Nat.Prime 104299703 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (19, 1), (109, 1), (149, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p109 (.cons p149 .nil))))) (by decide +kernel)
private theorem p4380587527 : Nat.Prime 4380587527 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (104299703, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p104299703 .nil)))) (by decide +kernel)
private theorem row16545 : Covered 16545 16546 :=
  one (certified_pair (j:=16545) (d:=933) p4380585661 p4380587527 (by decide +kernel))
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4381115597 : Nat.Prime 4381115597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (1013, 1), (7561, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p1013 (.cons p7561 .nil))))) (by decide +kernel)
private theorem p46901 : Nat.Prime 46901 :=
  certified_prime (a:=11) (f:=[(2, 2), (5, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p11350043 : Nat.Prime 11350043 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (46901, 1)]) (.cons p2 (.cons p11 (.cons p46901 .nil))) (by decide +kernel)
private theorem p4381116599 : Nat.Prime 4381116599 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (193, 1), (11350043, 1)]) (.cons p2 (.cons p193 (.cons p11350043 .nil))) (by decide +kernel)
private theorem row16546 : Covered 16546 16547 :=
  one (certified_pair (j:=16546) (d:=501) p4381115597 p4381116599 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4381645451 : Nat.Prime 4381645451 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (13, 1), (17, 1), (37, 1), (1531, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p37 (.cons p1531 .nil))))))) (by decide +kernel)
private theorem p273852863 : Nat.Prime 273852863 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (601, 1), (1663, 1)]) (.cons p2 (.cons p137 (.cons p601 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p547705727 : Nat.Prime 547705727 :=
  certified_prime (a:=5) (f:=[(2, 1), (273852863, 1)]) (.cons p2 (.cons p273852863 .nil)) (by decide +kernel)
private theorem p4381645817 : Nat.Prime 4381645817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (547705727, 1)]) (.cons p2 (.cons p547705727 .nil)) (by decide +kernel)
private theorem row16547 : Covered 16547 16548 :=
  one (certified_pair (j:=16547) (d:=183) p4381645451 p4381645817 (by decide +kernel))
private theorem p18539 : Nat.Prime 18539 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p17389583 : Nat.Prime 17389583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (67, 1), (18539, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p18539 .nil)))) (by decide +kernel)
private theorem p34779167 : Nat.Prime 34779167 :=
  certified_prime (a:=5) (f:=[(2, 1), (17389583, 1)]) (.cons p2 (.cons p17389583 .nil)) (by decide +kernel)
private theorem p4382175043 : Nat.Prime 4382175043 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (34779167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p34779167 .nil)))) (by decide +kernel)
private theorem p2282383 : Nat.Prime 2282383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (23, 1), (37, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p149 .nil))))) (by decide +kernel)
private theorem p4382175361 : Nat.Prime 4382175361 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 7), (3, 1), (5, 1), (2282383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2282383 .nil)))) (by decide +kernel)
private theorem row16548 : Covered 16548 16549 :=
  one (certified_pair (j:=16548) (d:=159) p4382175043 p4382175361 (by decide +kernel))
private theorem p273919 : Nat.Prime 273919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p643 .nil)))) (by decide +kernel)
private theorem p10956761 : Nat.Prime 10956761 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (273919, 1)]) (.cons p2 (.cons p5 (.cons p273919 .nil))) (by decide +kernel)
private theorem p87654089 : Nat.Prime 87654089 :=
  certified_prime (a:=3) (f:=[(2, 3), (10956761, 1)]) (.cons p2 (.cons p10956761 .nil)) (by decide +kernel)
private theorem p4382704451 : Nat.Prime 4382704451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (87654089, 1)]) (.cons p2 (.cons p5 (.cons p87654089 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p1222853 : Nat.Prime 1222853 :=
  certified_prime (a:=2) (f:=[(2, 2), (311, 1), (983, 1)]) (.cons p2 (.cons p311 (.cons p983 .nil))) (by decide +kernel)
private theorem p4382705153 : Nat.Prime 4382705153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 9), (7, 1), (1222853, 1)]) (.cons p2 (.cons p7 (.cons p1222853 .nil))) (by decide +kernel)
private theorem row16549 : Covered 16549 16550 :=
  one (certified_pair (j:=16549) (d:=351) p4382704451 p4382705153 (by decide +kernel))
private theorem p5419 : Nat.Prime 5419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4383234017 : Nat.Prime 4383234017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (23, 1), (157, 1), (5419, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p157 (.cons p5419 .nil))))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p66463 : Nat.Prime 66463 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p53 .nil))))) (by decide +kernel)
private theorem p4383234851 : Nat.Prime 4383234851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (1319, 1), (66463, 1)]) (.cons p2 (.cons p5 (.cons p1319 (.cons p66463 .nil)))) (by decide +kernel)
private theorem row16550 : Covered 16550 16551 :=
  one (certified_pair (j:=16550) (d:=417) p4383234017 p4383234851 (by decide +kernel))
private theorem p12841 : Nat.Prime 12841 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p4383763309 : Nat.Prime 4383763309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (29, 1), (109, 1), (12841, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p109 (.cons p12841 .nil))))) (by decide +kernel)
private theorem p12619 : Nat.Prime 12619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (701, 1)]) (.cons p2 (.cons p3 (.cons p701 .nil))) (by decide +kernel)
private theorem p7237 : Nat.Prime 7237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p28949 : Nat.Prime 28949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7237, 1)]) (.cons p2 (.cons p7237 .nil)) (by decide +kernel)
private theorem p57899 : Nat.Prime 57899 :=
  certified_prime (a:=2) (f:=[(2, 1), (28949, 1)]) (.cons p2 (.cons p28949 .nil)) (by decide +kernel)
private theorem p4383764887 : Nat.Prime 4383764887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (12619, 1), (57899, 1)]) (.cons p2 (.cons p3 (.cons p12619 (.cons p57899 .nil)))) (by decide +kernel)
private theorem row16551 : Covered 16551 16552 :=
  one (certified_pair (j:=16551) (d:=789) p4383763309 p4383764887 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p4384293161 : Nat.Prime 4384293161 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (1481, 1), (5693, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1481 (.cons p5693 .nil))))) (by decide +kernel)
private theorem p47269 : Nat.Prime 47269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p32237459 : Nat.Prime 32237459 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (47269, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p47269 .nil)))) (by decide +kernel)
private theorem p2192147213 : Nat.Prime 2192147213 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (32237459, 1)]) (.cons p2 (.cons p17 (.cons p32237459 .nil))) (by decide +kernel)
private theorem p4384294427 : Nat.Prime 4384294427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2192147213, 1)]) (.cons p2 (.cons p2192147213 .nil)) (by decide +kernel)
private theorem row16552 : Covered 16552 16553 :=
  one (certified_pair (j:=16552) (d:=633) p4384293161 p4384294427 (by decide +kernel))
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4384823213 : Nat.Prime 4384823213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (1087, 1), (1871, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1087 (.cons p1871 .nil))))) (by decide +kernel)
private theorem p14144593 : Nat.Prime 14144593 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (43, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p4384823831 : Nat.Prime 4384823831 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (14144593, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p14144593 .nil)))) (by decide +kernel)
private theorem row16553 : Covered 16553 16554 :=
  one (certified_pair (j:=16553) (d:=309) p4384823213 p4384823831 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p11897 : Nat.Prime 11897 :=
  certified_prime (a:=3) (f:=[(2, 3), (1487, 1)]) (.cons p2 (.cons p1487 .nil)) (by decide +kernel)
private theorem p4385353171 : Nat.Prime 4385353171 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (1117, 1), (11897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1117 (.cons p11897 .nil)))))) (by decide +kernel)
private theorem p207169 : Nat.Prime 207169 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p4385353393 : Nat.Prime 4385353393 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 3), (7, 2), (207169, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p207169 .nil)))) (by decide +kernel)
private theorem row16554 : Covered 16554 16555 :=
  one (certified_pair (j:=16554) (d:=111) p4385353171 p4385353393 (by decide +kernel))
private theorem p51713 : Nat.Prime 51713 :=
  certified_prime (a:=3) (f:=[(2, 9), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p4385882957 : Nat.Prime 4385882957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (233, 1), (51713, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p233 (.cons p51713 .nil))))) (by decide +kernel)
private theorem p33737563 : Nat.Prime 33737563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (179, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p179 (.cons p283 .nil))))) (by decide +kernel)
private theorem p4385883191 : Nat.Prime 4385883191 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (13, 1), (33737563, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p33737563 .nil)))) (by decide +kernel)
private theorem row16555 : Covered 16555 16556 :=
  one (certified_pair (j:=16555) (d:=117) p4385882957 p4385883191 (by decide +kernel))
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p4386412733 : Nat.Prime 4386412733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (919, 1), (4831, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p919 (.cons p4831 .nil))))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2553209 : Nat.Prime 2553209 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (127, 1), (359, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p359 .nil)))) (by decide +kernel)
private theorem p4386413063 : Nat.Prime 4386413063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (859, 1), (2553209, 1)]) (.cons p2 (.cons p859 (.cons p2553209 .nil))) (by decide +kernel)
private theorem row16556 : Covered 16556 16557 :=
  one (certified_pair (j:=16556) (d:=165) p4386412733 p4386413063 (by decide +kernel))
private theorem p155731 : Nat.Prime 155731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p179 .nil))))) (by decide +kernel)
private theorem p4386942271 : Nat.Prime 4386942271 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (3, 2), (5, 1), (313, 1), (155731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 (.cons p155731 .nil))))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p27733 : Nat.Prime 27733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2311, 1)]) (.cons p2 (.cons p3 (.cons p2311 .nil))) (by decide +kernel)
private theorem p166399 : Nat.Prime 166399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (27733, 1)]) (.cons p2 (.cons p3 (.cons p27733 .nil))) (by decide +kernel)
private theorem p4386943237 : Nat.Prime 4386943237 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (13, 3), (166399, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p166399 .nil)))) (by decide +kernel)
private theorem row16557 : Covered 16557 16558 :=
  one (certified_pair (j:=16557) (d:=483) p4386942271 p4386943237 (by decide +kernel))
private theorem p6509603 : Nat.Prime 6509603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (449, 1), (659, 1)]) (.cons p2 (.cons p11 (.cons p449 (.cons p659 .nil)))) (by decide +kernel)
private theorem p4387472423 : Nat.Prime 4387472423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (337, 1), (6509603, 1)]) (.cons p2 (.cons p337 (.cons p6509603 .nil))) (by decide +kernel)
private theorem p1136651 : Nat.Prime 1136651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (127, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p179 .nil)))) (by decide +kernel)
private theorem p4387472861 : Nat.Prime 4387472861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (193, 1), (1136651, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p1136651 .nil)))) (by decide +kernel)
private theorem row16558 : Covered 16558 16559 :=
  one (certified_pair (j:=16558) (d:=219) p4387472423 p4387472861 (by decide +kernel))
private theorem p8681 : Nat.Prime 8681 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4388002433 : Nat.Prime 4388002433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (11, 1), (359, 1), (8681, 1)]) (.cons p2 (.cons p11 (.cons p359 (.cons p8681 .nil)))) (by decide +kernel)
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4388002691 : Nat.Prime 4388002691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (4051, 1), (5701, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p4051 (.cons p5701 .nil))))) (by decide +kernel)
private theorem row16559 : Covered 16559 16560 :=
  one (certified_pair (j:=16559) (d:=129) p4388002433 p4388002691 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p415109 : Nat.Prime 415109 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (661, 1)]) (.cons p2 (.cons p157 (.cons p661 .nil))) (by decide +kernel)
private theorem p4388532349 : Nat.Prime 4388532349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (881, 1), (415109, 1)]) (.cons p2 (.cons p3 (.cons p881 (.cons p415109 .nil)))) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p4388532679 : Nat.Prime 4388532679 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (73, 1), (1489, 1), (2243, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1489 (.cons p2243 .nil))))) (by decide +kernel)
private theorem row16560 : Covered 16560 16561 :=
  one (certified_pair (j:=16560) (d:=165) p4388532349 p4388532679 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p26029 : Nat.Prime 26029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p4389062039 : Nat.Prime 4389062039 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (59, 1), (1429, 1), (26029, 1)]) (.cons p2 (.cons p59 (.cons p1429 (.cons p26029 .nil)))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p215827 : Nat.Prime 215827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2767 .nil)))) (by decide +kernel)
private theorem p863309 : Nat.Prime 863309 :=
  certified_prime (a:=2) (f:=[(2, 2), (215827, 1)]) (.cons p2 (.cons p215827 .nil)) (by decide +kernel)
private theorem p4389062957 : Nat.Prime 4389062957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (41, 1), (863309, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p863309 .nil)))) (by decide +kernel)
private theorem row16561 : Covered 16561 16562 :=
  one (certified_pair (j:=16561) (d:=459) p4389062039 p4389062957 (by decide +kernel))
private theorem p13693 : Nat.Prime 13693 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p4389592397 : Nat.Prime 4389592397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (107, 2), (13693, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p13693 .nil)))) (by decide +kernel)
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p149969 : Nat.Prime 149969 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4389592631 : Nat.Prime 4389592631 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (2927, 1), (149969, 1)]) (.cons p2 (.cons p5 (.cons p2927 (.cons p149969 .nil)))) (by decide +kernel)
private theorem row16562 : Covered 16562 16563 :=
  one (certified_pair (j:=16562) (d:=117) p4389592397 p4389592631 (by decide +kernel))
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p49123 : Nat.Prime 49123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2729, 1)]) (.cons p2 (.cons p3 (.cons p2729 .nil))) (by decide +kernel)
private theorem p4390122511 : Nat.Prime 4390122511 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3, 3), (5, 1), (331, 1), (49123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 (.cons p49123 .nil))))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p3771583 : Nat.Prime 3771583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (281, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p4390122613 : Nat.Prime 4390122613 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (97, 1), (3771583, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p3771583 .nil)))) (by decide +kernel)
private theorem row16563 : Covered 16563 16564 :=
  one (certified_pair (j:=16563) (d:=51) p4390122511 p4390122613 (by decide +kernel))
private theorem p154753 : Nat.Prime 154753 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4390652117 : Nat.Prime 4390652117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (173, 1), (154753, 1)]) (.cons p2 (.cons p41 (.cons p173 (.cons p154753 .nil)))) (by decide +kernel)
private theorem p311659 : Nat.Prime 311659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (127, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p409 .nil)))) (by decide +kernel)
private theorem p3739909 : Nat.Prime 3739909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311659, 1)]) (.cons p2 (.cons p3 (.cons p311659 .nil))) (by decide +kernel)
private theorem p4390653167 : Nat.Prime 4390653167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (587, 1), (3739909, 1)]) (.cons p2 (.cons p587 (.cons p3739909 .nil))) (by decide +kernel)
private theorem row16564 : Covered 16564 16565 :=
  one (certified_pair (j:=16564) (d:=525) p4390652117 p4390653167 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4391182181 : Nat.Prime 4391182181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (947, 1), (3011, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p947 (.cons p3011 .nil)))))) (by decide +kernel)
private theorem p9413 : Nat.Prime 9413 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (181, 1)]) (.cons p2 (.cons p13 (.cons p181 .nil))) (by decide +kernel)
private theorem p233251 : Nat.Prime 233251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 .nil)))) (by decide +kernel)
private theorem p4391183327 : Nat.Prime 4391183327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (9413, 1), (233251, 1)]) (.cons p2 (.cons p9413 (.cons p233251 .nil))) (by decide +kernel)
private theorem row16565 : Covered 16565 16566 :=
  one (certified_pair (j:=16565) (d:=573) p4391182181 p4391183327 (by decide +kernel))
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p731952071 : Nat.Prime 731952071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (149, 1), (463, 1), (1061, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p463 (.cons p1061 .nil))))) (by decide +kernel)
private theorem p4391712427 : Nat.Prime 4391712427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (731952071, 1)]) (.cons p2 (.cons p3 (.cons p731952071 .nil))) (by decide +kernel)
private theorem p4391713369 : Nat.Prime 4391713369 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 3), (3, 2), (7, 1), (29, 1), (269, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p269 (.cons p1117 .nil)))))) (by decide +kernel)
private theorem row16566 : Covered 16566 16567 :=
  one (certified_pair (j:=16566) (d:=471) p4391712427 p4391713369 (by decide +kernel))
private theorem p4801 : Nat.Prime 4801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4392242861 : Nat.Prime 4392242861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (149, 1), (307, 1), (4801, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p307 (.cons p4801 .nil))))) (by decide +kernel)
private theorem p355417 : Nat.Prime 355417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (59, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p251 .nil)))) (by decide +kernel)
private theorem p4392243287 : Nat.Prime 4392243287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (167, 1), (355417, 1)]) (.cons p2 (.cons p37 (.cons p167 (.cons p355417 .nil)))) (by decide +kernel)
private theorem row16567 : Covered 16567 16568 :=
  one (certified_pair (j:=16567) (d:=213) p4392242861 p4392243287 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p30253 : Nat.Prime 30253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2521, 1)]) (.cons p2 (.cons p3 (.cons p2521 .nil))) (by decide +kernel)
private theorem p121013 : Nat.Prime 121013 :=
  certified_prime (a:=2) (f:=[(2, 2), (30253, 1)]) (.cons p2 (.cons p30253 .nil)) (by decide +kernel)
private theorem p3630391 : Nat.Prime 3630391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (121013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p121013 .nil)))) (by decide +kernel)
private theorem p4392773111 : Nat.Prime 4392773111 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 2), (3630391, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3630391 .nil)))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p266293 : Nat.Prime 266293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p569 .nil)))) (by decide +kernel)
private theorem p1065173 : Nat.Prime 1065173 :=
  certified_prime (a:=2) (f:=[(2, 2), (266293, 1)]) (.cons p2 (.cons p266293 .nil)) (by decide +kernel)
private theorem p4392773453 : Nat.Prime 4392773453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1031, 1), (1065173, 1)]) (.cons p2 (.cons p1031 (.cons p1065173 .nil))) (by decide +kernel)
private theorem row16568 : Covered 16568 16569 :=
  one (certified_pair (j:=16568) (d:=171) p4392773111 p4392773453 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p356831 : Nat.Prime 356831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (2099, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p4393303273 : Nat.Prime 4393303273 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 4), (19, 1), (356831, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p356831 .nil)))) (by decide +kernel)
private theorem p17467 : Nat.Prime 17467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1117889 : Nat.Prime 1117889 :=
  certified_prime (a:=3) (f:=[(2, 6), (17467, 1)]) (.cons p2 (.cons p17467 .nil)) (by decide +kernel)
private theorem p4393303771 : Nat.Prime 4393303771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1), (1117889, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p1117889 .nil))))) (by decide +kernel)
private theorem row16569 : Covered 16569 16570 :=
  one (certified_pair (j:=16569) (d:=249) p4393303273 p4393303771 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p11083 : Nat.Prime 11083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p1847 .nil))) (by decide +kernel)
private theorem p21124199 : Nat.Prime 21124199 :=
  certified_prime (a:=13) (f:=[(2, 1), (953, 1), (11083, 1)]) (.cons p2 (.cons p953 (.cons p11083 .nil))) (by decide +kernel)
private theorem p168993593 : Nat.Prime 168993593 :=
  certified_prime (a:=3) (f:=[(2, 3), (21124199, 1)]) (.cons p2 (.cons p21124199 .nil)) (by decide +kernel)
private theorem p4393833419 : Nat.Prime 4393833419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (168993593, 1)]) (.cons p2 (.cons p13 (.cons p168993593 .nil))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p203947 : Nat.Prime 203947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (1789, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1789 .nil)))) (by decide +kernel)
private theorem p4393834169 : Nat.Prime 4393834169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (2693, 1), (203947, 1)]) (.cons p2 (.cons p2693 (.cons p203947 .nil))) (by decide +kernel)
private theorem row16570 : Covered 16570 16571 :=
  one (certified_pair (j:=16570) (d:=375) p4393833419 p4393834169 (by decide +kernel))
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p10753 : Nat.Prime 10753 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4394363993 : Nat.Prime 4394363993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (2221, 1), (10753, 1)]) (.cons p2 (.cons p23 (.cons p2221 (.cons p10753 .nil)))) (by decide +kernel)
private theorem p40237 : Nat.Prime 40237 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p479 .nil)))) (by decide +kernel)
private theorem p4587019 : Nat.Prime 4587019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (40237, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p40237 .nil)))) (by decide +kernel)
private theorem p4394364203 : Nat.Prime 4394364203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (479, 1), (4587019, 1)]) (.cons p2 (.cons p479 (.cons p4587019 .nil))) (by decide +kernel)
private theorem row16571 : Covered 16571 16572 :=
  one (certified_pair (j:=16571) (d:=105) p4394363993 p4394364203 (by decide +kernel))
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4394894401 : Nat.Prime 4394894401 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 6), (3, 2), (5, 2), (13, 1), (17, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p1381 .nil)))))) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p62233 : Nat.Prime 62233 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p2593 .nil))) (by decide +kernel)
private theorem p732482411 : Nat.Prime 732482411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (107, 1), (62233, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p107 (.cons p62233 .nil))))) (by decide +kernel)
private theorem p4394894467 : Nat.Prime 4394894467 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (732482411, 1)]) (.cons p2 (.cons p3 (.cons p732482411 .nil))) (by decide +kernel)
private theorem row16572 : Covered 16572 16573 :=
  one (certified_pair (j:=16572) (d:=33) p4394894401 p4394894467 (by decide +kernel))
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4395424751 : Nat.Prime 4395424751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 3), (2683, 1), (6553, 1)]) (.cons p2 (.cons p5 (.cons p2683 (.cons p6553 .nil)))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p25747 : Nat.Prime 25747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p613 .nil)))) (by decide +kernel)
private theorem p4395424853 : Nat.Prime 4395424853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (67, 1), (25747, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p67 (.cons p25747 .nil))))) (by decide +kernel)
private theorem row16573 : Covered 16573 16574 :=
  one (certified_pair (j:=16573) (d:=51) p4395424751 p4395424853 (by decide +kernel))
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p24943 : Nat.Prime 24943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (4157, 1)]) (.cons p2 (.cons p3 (.cons p4157 .nil))) (by decide +kernel)
private theorem p219797717 : Nat.Prime 219797717 :=
  certified_prime (a:=2) (f:=[(2, 2), (2203, 1), (24943, 1)]) (.cons p2 (.cons p2203 (.cons p24943 .nil))) (by decide +kernel)
private theorem p4395954341 : Nat.Prime 4395954341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (219797717, 1)]) (.cons p2 (.cons p5 (.cons p219797717 .nil))) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p968699 : Nat.Prime 968699 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (6131, 1)]) (.cons p2 (.cons p79 (.cons p6131 .nil))) (by decide +kernel)
private theorem p4395956063 : Nat.Prime 4395956063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2269, 1), (968699, 1)]) (.cons p2 (.cons p2269 (.cons p968699 .nil))) (by decide +kernel)
private theorem row16574 : Covered 16574 16575 :=
  one (certified_pair (j:=16574) (d:=861) p4395954341 p4395956063 (by decide +kernel))
private theorem p7741 : Nat.Prime 7741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4396485469 : Nat.Prime 4396485469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (47, 1), (53, 1), (7741, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 (.cons p53 (.cons p7741 .nil)))))) (by decide +kernel)
private theorem p10169 : Nat.Prime 10169 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p24019 : Nat.Prime 24019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p4003 .nil))) (by decide +kernel)
private theorem p4396485799 : Nat.Prime 4396485799 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (10169, 1), (24019, 1)]) (.cons p2 (.cons p3 (.cons p10169 (.cons p24019 .nil)))) (by decide +kernel)
private theorem row16575 : Covered 16575 16576 :=
  one (certified_pair (j:=16575) (d:=165) p4396485469 p4396485799 (by decide +kernel))
private theorem p9817 : Nat.Prime 9817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p20359 : Nat.Prime 20359 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4397014667 : Nat.Prime 4397014667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (9817, 1), (20359, 1)]) (.cons p2 (.cons p11 (.cons p9817 (.cons p20359 .nil)))) (by decide +kernel)
private theorem p25247 : Nat.Prime 25247 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (971, 1)]) (.cons p2 (.cons p13 (.cons p971 .nil))) (by decide +kernel)
private theorem p549627191 : Nat.Prime 549627191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (311, 1), (25247, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p311 (.cons p25247 .nil))))) (by decide +kernel)
private theorem p4397017529 : Nat.Prime 4397017529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (549627191, 1)]) (.cons p2 (.cons p549627191 .nil)) (by decide +kernel)
private theorem row16576 : Covered 16576 16577 :=
  one (certified_pair (j:=16576) (d:=1431) p4397014667 p4397017529 (by decide +kernel))
private theorem p31277 : Nat.Prime 31277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1117, 1)]) (.cons p2 (.cons p7 (.cons p1117 .nil))) (by decide +kernel)
private theorem p4397546201 : Nat.Prime 4397546201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (19, 1), (37, 1), (31277, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p37 (.cons p31277 .nil))))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p314110499 : Nat.Prime 314110499 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (389, 1), (2389, 1)]) (.cons p2 (.cons p13 (.cons p389 (.cons p2389 .nil)))) (by decide +kernel)
private theorem p4397546987 : Nat.Prime 4397546987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (314110499, 1)]) (.cons p2 (.cons p7 (.cons p314110499 .nil))) (by decide +kernel)
private theorem row16577 : Covered 16577 16578 :=
  one (certified_pair (j:=16577) (d:=393) p4397546201 p4397546987 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p19867 : Nat.Prime 19867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p4398076993 : Nat.Prime 4398076993 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 1), (1153, 1), (19867, 1)]) (.cons p2 (.cons p3 (.cons p1153 (.cons p19867 .nil)))) (by decide +kernel)
private theorem p4398077251 : Nat.Prime 4398077251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (5, 3), (7, 1), (19, 1), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p23 (.cons p71 .nil))))))) (by decide +kernel)
private theorem row16578 : Covered 16578 16579 :=
  one (certified_pair (j:=16578) (d:=129) p4398076993 p4398077251 (by decide +kernel))
private theorem p622151 : Nat.Prime 622151 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 2), (23, 1), (541, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p541 .nil)))) (by decide +kernel)
private theorem p4398607571 : Nat.Prime 4398607571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (101, 1), (622151, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p622151 .nil))))) (by decide +kernel)
private theorem p5527 : Nat.Prime 5527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p45818831 : Nat.Prime 45818831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (829, 1), (5527, 1)]) (.cons p2 (.cons p5 (.cons p829 (.cons p5527 .nil)))) (by decide +kernel)
private theorem p274912987 : Nat.Prime 274912987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (45818831, 1)]) (.cons p2 (.cons p3 (.cons p45818831 .nil))) (by decide +kernel)
private theorem p4398607793 : Nat.Prime 4398607793 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (274912987, 1)]) (.cons p2 (.cons p274912987 .nil)) (by decide +kernel)
private theorem row16579 : Covered 16579 16580 :=
  one (certified_pair (j:=16579) (d:=111) p4398607571 p4398607793 (by decide +kernel))
private theorem p4399138241 : Nat.Prime 4399138241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (23, 1), (103, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p103 (.cons p829 .nil)))))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p190159 : Nat.Prime 190159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p773 .nil)))) (by decide +kernel)
private theorem p4399138307 : Nat.Prime 4399138307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (269, 1), (190159, 1)]) (.cons p2 (.cons p43 (.cons p269 (.cons p190159 .nil)))) (by decide +kernel)
private theorem row16580 : Covered 16580 16581 :=
  one (certified_pair (j:=16580) (d:=33) p4399138241 p4399138307 (by decide +kernel))
private theorem p6917 : Nat.Prime 6917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11779 : Nat.Prime 11779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p151 .nil)))) (by decide +kernel)
private theorem p4399668523 : Nat.Prime 4399668523 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (6917, 1), (11779, 1)]) (.cons p2 (.cons p3 (.cons p6917 (.cons p11779 .nil)))) (by decide +kernel)
private theorem p183319553 : Nat.Prime 183319553 :=
  certified_prime (a:=3) (f:=[(2, 10), (13, 1), (47, 1), (293, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p293 .nil)))) (by decide +kernel)
private theorem p4399669273 : Nat.Prime 4399669273 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (183319553, 1)]) (.cons p2 (.cons p3 (.cons p183319553 .nil))) (by decide +kernel)
private theorem row16581 : Covered 16581 16582 :=
  one (certified_pair (j:=16581) (d:=375) p4399668523 p4399669273 (by decide +kernel))
private theorem p104369 : Nat.Prime 104369 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (593, 1)]) (.cons p2 (.cons p11 (.cons p593 .nil))) (by decide +kernel)
private theorem p2087381 : Nat.Prime 2087381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (104369, 1)]) (.cons p2 (.cons p5 (.cons p104369 .nil))) (by decide +kernel)
private theorem p4400199149 : Nat.Prime 4400199149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (31, 1), (2087381, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p2087381 .nil)))) (by decide +kernel)
private theorem p28572727 : Nat.Prime 28572727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (43, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p43 (.cons p1217 .nil)))))) (by decide +kernel)
private theorem p4400199959 : Nat.Prime 4400199959 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (28572727, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p28572727 .nil)))) (by decide +kernel)
private theorem row16582 : Covered 16582 16583 :=
  one (certified_pair (j:=16582) (d:=405) p4400199149 p4400199959 (by decide +kernel))
private theorem p15671 : Nat.Prime 15671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1567, 1)]) (.cons p2 (.cons p5 (.cons p1567 .nil))) (by decide +kernel)
private theorem p4400730221 : Nat.Prime 4400730221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (739, 1), (15671, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p739 (.cons p15671 .nil))))) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p55337 : Nat.Prime 55337 :=
  certified_prime (a:=3) (f:=[(2, 3), (6917, 1)]) (.cons p2 (.cons p6917 .nil)) (by decide +kernel)
private theorem p4400730263 : Nat.Prime 4400730263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (2339, 1), (55337, 1)]) (.cons p2 (.cons p17 (.cons p2339 (.cons p55337 .nil)))) (by decide +kernel)
private theorem row16583 : Covered 16583 16584 :=
  one (certified_pair (j:=16583) (d:=21) p4400730221 p4400730263 (by decide +kernel))
private theorem p23909 : Nat.Prime 23909 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (139, 1)]) (.cons p2 (.cons p43 (.cons p139 .nil))) (by decide +kernel)
private theorem p47819 : Nat.Prime 47819 :=
  certified_prime (a:=2) (f:=[(2, 1), (23909, 1)]) (.cons p2 (.cons p23909 .nil)) (by decide +kernel)
private theorem p146708693 : Nat.Prime 146708693 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (59, 1), (47819, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p47819 .nil)))) (by decide +kernel)
private theorem p4401260791 : Nat.Prime 4401260791 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (146708693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p146708693 .nil)))) (by decide +kernel)
private theorem p1920271 : Nat.Prime 1920271 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (23, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p4401261133 : Nat.Prime 4401261133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (191, 1), (1920271, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p1920271 .nil)))) (by decide +kernel)
private theorem row16584 : Covered 16584 16585 :=
  one (certified_pair (j:=16584) (d:=171) p4401260791 p4401261133 (by decide +kernel))
private theorem p2498179 : Nat.Prime 2498179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (7057, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p7057 .nil)))) (by decide +kernel)
private theorem p4401791399 : Nat.Prime 4401791399 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (881, 1), (2498179, 1)]) (.cons p2 (.cons p881 (.cons p2498179 .nil))) (by decide +kernel)
private theorem p58111 : Nat.Prime 58111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p149 .nil))))) (by decide +kernel)
private theorem p4401792029 : Nat.Prime 4401792029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (653, 1), (58111, 1)]) (.cons p2 (.cons p29 (.cons p653 (.cons p58111 .nil)))) (by decide +kernel)
private theorem row16585 : Covered 16585 16586 :=
  one (certified_pair (j:=16585) (d:=315) p4401791399 p4401792029 (by decide +kernel))
private theorem p32411 : Nat.Prime 32411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p463 .nil)))) (by decide +kernel)
private theorem p4083787 : Nat.Prime 4083787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (32411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p32411 .nil)))) (by decide +kernel)
private theorem p4402322387 : Nat.Prime 4402322387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (4083787, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p4083787 .nil)))) (by decide +kernel)
private theorem p45857527 : Nat.Prime 45857527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (19, 1), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p19 (.cons p29 (.cons p97 .nil))))))) (by decide +kernel)
private theorem p275145163 : Nat.Prime 275145163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (45857527, 1)]) (.cons p2 (.cons p3 (.cons p45857527 .nil))) (by decide +kernel)
private theorem p4402322609 : Nat.Prime 4402322609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (275145163, 1)]) (.cons p2 (.cons p275145163 .nil)) (by decide +kernel)
private theorem row16586 : Covered 16586 16587 :=
  one (certified_pair (j:=16586) (d:=111) p4402322387 p4402322609 (by decide +kernel))
private theorem p10691 : Nat.Prime 10691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1069, 1)]) (.cons p2 (.cons p5 (.cons p1069 .nil))) (by decide +kernel)
private theorem p17159 : Nat.Prime 17159 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (373, 1)]) (.cons p2 (.cons p23 (.cons p373 .nil))) (by decide +kernel)
private theorem p34319 : Nat.Prime 34319 :=
  certified_prime (a:=19) (f:=[(2, 1), (17159, 1)]) (.cons p2 (.cons p17159 .nil)) (by decide +kernel)
private theorem p4402853149 : Nat.Prime 4402853149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (10691, 1), (34319, 1)]) (.cons p2 (.cons p3 (.cons p10691 (.cons p34319 .nil)))) (by decide +kernel)
private theorem p8317 : Nat.Prime 8317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p244602971 : Nat.Prime 244602971 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (173, 1), (8317, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p173 (.cons p8317 .nil))))) (by decide +kernel)
private theorem p4402853479 : Nat.Prime 4402853479 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (244602971, 1)]) (.cons p2 (.cons p3 (.cons p244602971 .nil))) (by decide +kernel)
private theorem row16587 : Covered 16587 16588 :=
  one (certified_pair (j:=16587) (d:=165) p4402853149 p4402853479 (by decide +kernel))
private theorem p4649 : Nat.Prime 4649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p29599 : Nat.Prime 29599 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (4933, 1)]) (.cons p2 (.cons p3 (.cons p4933 .nil))) (by decide +kernel)
private theorem p4403384033 : Nat.Prime 4403384033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (4649, 1), (29599, 1)]) (.cons p2 (.cons p4649 (.cons p29599 .nil))) (by decide +kernel)
private theorem p2432809 : Nat.Prime 2432809 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (7, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1609 .nil)))) (by decide +kernel)
private theorem p4403384291 : Nat.Prime 4403384291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (181, 1), (2432809, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p2432809 .nil)))) (by decide +kernel)
private theorem row16588 : Covered 16588 16589 :=
  one (certified_pair (j:=16588) (d:=129) p4403384033 p4403384291 (by decide +kernel))
private theorem p80071 : Nat.Prime 80071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p157 .nil))))) (by decide +kernel)
private theorem p800711 : Nat.Prime 800711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (80071, 1)]) (.cons p2 (.cons p5 (.cons p80071 .nil))) (by decide +kernel)
private theorem p1601423 : Nat.Prime 1601423 :=
  certified_prime (a:=5) (f:=[(2, 1), (800711, 1)]) (.cons p2 (.cons p800711 .nil)) (by decide +kernel)
private theorem p4403913251 : Nat.Prime 4403913251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (11, 1), (1601423, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1601423 .nil)))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p11177 : Nat.Prime 11177 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (127, 1)]) (.cons p2 (.cons p11 (.cons p127 .nil))) (by decide +kernel)
private theorem p4403916833 : Nat.Prime 4403916833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (1759, 1), (11177, 1)]) (.cons p2 (.cons p7 (.cons p1759 (.cons p11177 .nil)))) (by decide +kernel)
private theorem row16589 : Covered 16589 16590 :=
  one (certified_pair (j:=16589) (d:=1791) p4403913251 p4403916833 (by decide +kernel))
private theorem p27407 : Nat.Prime 27407 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (193, 1)]) (.cons p2 (.cons p71 (.cons p193 .nil))) (by decide +kernel)
private theorem p164443 : Nat.Prime 164443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (27407, 1)]) (.cons p2 (.cons p3 (.cons p27407 .nil))) (by decide +kernel)
private theorem p986659 : Nat.Prime 986659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (164443, 1)]) (.cons p2 (.cons p3 (.cons p164443 .nil))) (by decide +kernel)
private theorem p4404445777 : Nat.Prime 4404445777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (31, 1), (986659, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p986659 .nil)))) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p20973553 : Nat.Prime 20973553 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (79, 1), (5531, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p5531 .nil)))) (by decide +kernel)
private theorem p4404446131 : Nat.Prime 4404446131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (20973553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p20973553 .nil))))) (by decide +kernel)
private theorem row16590 : Covered 16590 16591 :=
  one (certified_pair (j:=16590) (d:=177) p4404445777 p4404446131 (by decide +kernel))
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p157320571 : Nat.Prime 157320571 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (19, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p2281 .nil)))))) (by decide +kernel)
private theorem p4404975989 : Nat.Prime 4404975989 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (157320571, 1)]) (.cons p2 (.cons p7 (.cons p157320571 .nil))) (by decide +kernel)
private theorem p239167 : Nat.Prime 239167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (43, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4404977807 : Nat.Prime 4404977807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (9209, 1), (239167, 1)]) (.cons p2 (.cons p9209 (.cons p239167 .nil))) (by decide +kernel)
private theorem row16591 : Covered 16591 16592 :=
  one (certified_pair (j:=16591) (d:=909) p4404975989 p4404977807 (by decide +kernel))
private theorem p50291 : Nat.Prime 50291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p107 .nil)))) (by decide +kernel)
private theorem p301747 : Nat.Prime 301747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (50291, 1)]) (.cons p2 (.cons p3 (.cons p50291 .nil))) (by decide +kernel)
private theorem p3017471 : Nat.Prime 3017471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (301747, 1)]) (.cons p2 (.cons p5 (.cons p301747 .nil))) (by decide +kernel)
private theorem p4405507661 : Nat.Prime 4405507661 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (73, 1), (3017471, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p3017471 .nil)))) (by decide +kernel)
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p314679149 : Nat.Prime 314679149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2549, 1), (4409, 1)]) (.cons p2 (.cons p7 (.cons p2549 (.cons p4409 .nil)))) (by decide +kernel)
private theorem p4405508087 : Nat.Prime 4405508087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (314679149, 1)]) (.cons p2 (.cons p7 (.cons p314679149 .nil))) (by decide +kernel)
private theorem row16592 : Covered 16592 16593 :=
  one (certified_pair (j:=16592) (d:=213) p4405507661 p4405508087 (by decide +kernel))
private theorem p815933 : Nat.Prime 815933 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (17, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p24477991 : Nat.Prime 24477991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (815933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p815933 .nil)))) (by decide +kernel)
private theorem p4406038381 : Nat.Prime 4406038381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (24477991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24477991 .nil)))) (by decide +kernel)
private theorem p92219 : Nat.Prime 92219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (941, 1)]) (.cons p2 (.cons p7 (.cons p941 .nil))) (by decide +kernel)
private theorem p4406039383 : Nat.Prime 4406039383 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7963, 1), (92219, 1)]) (.cons p2 (.cons p3 (.cons p7963 (.cons p92219 .nil)))) (by decide +kernel)
private theorem row16593 : Covered 16593 16594 :=
  one (certified_pair (j:=16593) (d:=501) p4406038381 p4406039383 (by decide +kernel))
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p129604963 : Nat.Prime 129604963 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (71, 1), (307, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p307 (.cons p991 .nil))))) (by decide +kernel)
private theorem p4406568743 : Nat.Prime 4406568743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (129604963, 1)]) (.cons p2 (.cons p17 (.cons p129604963 .nil))) (by decide +kernel)
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p4406571101 : Nat.Prime 4406571101 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (5573, 1), (7907, 1)]) (.cons p2 (.cons p5 (.cons p5573 (.cons p7907 .nil)))) (by decide +kernel)
private theorem row16594 : Covered 16594 16595 :=
  one (certified_pair (j:=16594) (d:=1179) p4406568743 p4406571101 (by decide +kernel))
private theorem p46567 : Nat.Prime 46567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p199 .nil)))) (by decide +kernel)
private theorem p78698231 : Nat.Prime 78698231 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 2), (46567, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p46567 .nil)))) (by decide +kernel)
private theorem p4407100937 : Nat.Prime 4407100937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (78698231, 1)]) (.cons p2 (.cons p7 (.cons p78698231 .nil))) (by decide +kernel)
private theorem p4877 : Nat.Prime 4877 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p4407101051 : Nat.Prime 4407101051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (31, 1), (53, 1), (4877, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p53 (.cons p4877 .nil)))))) (by decide +kernel)
private theorem row16595 : Covered 16595 16596 :=
  one (certified_pair (j:=16595) (d:=57) p4407100937 p4407101051 (by decide +kernel))
private theorem p52709 : Nat.Prime 52709 :=
  certified_prime (a:=2) (f:=[(2, 2), (13177, 1)]) (.cons p2 (.cons p13177 .nil)) (by decide +kernel)
private theorem p4407631999 : Nat.Prime 4407631999 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (181, 1), (52709, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p181 (.cons p52709 .nil)))))) (by decide +kernel)
private theorem p106681 : Nat.Prime 106681 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p127 .nil))))) (by decide +kernel)
private theorem p4407632197 : Nat.Prime 4407632197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (313, 1), (106681, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p313 (.cons p106681 .nil))))) (by decide +kernel)
private theorem row16596 : Covered 16596 16597 :=
  one (certified_pair (j:=16596) (d:=99) p4407631999 p4407632197 (by decide +kernel))
private theorem p27431 : Nat.Prime 27431 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem p4408161701 : Nat.Prime 4408161701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (1607, 1), (27431, 1)]) (.cons p2 (.cons p5 (.cons p1607 (.cons p27431 .nil)))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p49033 : Nat.Prime 49033 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p4408164767 : Nat.Prime 4408164767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (79, 1), (569, 1), (49033, 1)]) (.cons p2 (.cons p79 (.cons p569 (.cons p49033 .nil)))) (by decide +kernel)
private theorem row16597 : Covered 16597 16598 :=
  one (certified_pair (j:=16597) (d:=1533) p4408161701 p4408164767 (by decide +kernel))
private theorem p81353 : Nat.Prime 81353 :=
  certified_prime (a:=3) (f:=[(2, 3), (10169, 1)]) (.cons p2 (.cons p10169 .nil)) (by decide +kernel)
private theorem p488119 : Nat.Prime 488119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (81353, 1)]) (.cons p2 (.cons p3 (.cons p81353 .nil))) (by decide +kernel)
private theorem p1952477 : Nat.Prime 1952477 :=
  certified_prime (a:=2) (f:=[(2, 2), (488119, 1)]) (.cons p2 (.cons p488119 .nil)) (by decide +kernel)
private theorem p4408693067 : Nat.Prime 4408693067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1129, 1), (1952477, 1)]) (.cons p2 (.cons p1129 (.cons p1952477 .nil))) (by decide +kernel)
private theorem p14887 : Nat.Prime 14887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (827, 1)]) (.cons p2 (.cons p3 (.cons p827 .nil))) (by decide +kernel)
private theorem p551086967 : Nat.Prime 551086967 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (223, 1), (14887, 1)]) (.cons p2 (.cons p83 (.cons p223 (.cons p14887 .nil)))) (by decide +kernel)
private theorem p4408695737 : Nat.Prime 4408695737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (551086967, 1)]) (.cons p2 (.cons p551086967 .nil)) (by decide +kernel)
private theorem row16598 : Covered 16598 16599 :=
  one (certified_pair (j:=16598) (d:=1335) p4408693067 p4408695737 (by decide +kernel))
private theorem p900577 : Nat.Prime 900577 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (53, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p59 .nil)))) (by decide +kernel)
private theorem p30619619 : Nat.Prime 30619619 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (900577, 1)]) (.cons p2 (.cons p17 (.cons p900577 .nil))) (by decide +kernel)
private theorem p4409225137 : Nat.Prime 4409225137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (30619619, 1)]) (.cons p2 (.cons p3 (.cons p30619619 .nil))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4409226067 : Nat.Prime 4409226067 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (211, 1), (647, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 (.cons p647 (.cons p769 .nil)))))) (by decide +kernel)
private theorem row16599 : Covered 16599 16600 :=
  one (certified_pair (j:=16599) (d:=465) p4409225137 p4409226067 (by decide +kernel))
private theorem p551219597 : Nat.Prime 551219597 :=
  certified_prime (a:=2) (f:=[(2, 2), (263, 1), (331, 1), (1583, 1)]) (.cons p2 (.cons p263 (.cons p331 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p4409756777 : Nat.Prime 4409756777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (551219597, 1)]) (.cons p2 (.cons p551219597 .nil)) (by decide +kernel)
private theorem p5726957 : Nat.Prime 5726957 :=
  certified_prime (a:=2) (f:=[(2, 2), (631, 1), (2269, 1)]) (.cons p2 (.cons p631 (.cons p2269 .nil))) (by decide +kernel)
private theorem p4409756891 : Nat.Prime 4409756891 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (5726957, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p5726957 .nil))))) (by decide +kernel)
private theorem row16600 : Covered 16600 16601 :=
  one (certified_pair (j:=16600) (d:=57) p4409756777 p4409756891 (by decide +kernel))
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p37375321 : Nat.Prime 37375321 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (59, 1), (5279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p5279 .nil))))) (by decide +kernel)
private theorem p4410287879 : Nat.Prime 4410287879 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (59, 1), (37375321, 1)]) (.cons p2 (.cons p59 (.cons p37375321 .nil))) (by decide +kernel)
private theorem p38333 : Nat.Prime 38333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 2)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p4410288317 : Nat.Prime 4410288317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (587, 1), (38333, 1)]) (.cons p2 (.cons p7 (.cons p587 (.cons p38333 .nil)))) (by decide +kernel)
private theorem row16601 : Covered 16601 16602 :=
  one (certified_pair (j:=16601) (d:=219) p4410287879 p4410288317 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4410818989 : Nat.Prime 4410818989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (61, 1), (149, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p61 (.cons p149 (.cons p1093 .nil)))))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p120851 : Nat.Prime 120851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (2417, 1)]) (.cons p2 (.cons p5 (.cons p2417 .nil))) (by decide +kernel)
private theorem p4410819799 : Nat.Prime 4410819799 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (79, 1), (120851, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p79 (.cons p120851 .nil)))))) (by decide +kernel)
private theorem row16602 : Covered 16602 16603 :=
  one (certified_pair (j:=16602) (d:=405) p4410818989 p4410819799 (by decide +kernel))
private theorem p54013 : Nat.Prime 54013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p643 .nil)))) (by decide +kernel)
private theorem p26574397 : Nat.Prime 26574397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (54013, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p54013 .nil)))) (by decide +kernel)
private theorem p4411349903 : Nat.Prime 4411349903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (26574397, 1)]) (.cons p2 (.cons p83 (.cons p26574397 .nil))) (by decide +kernel)
private theorem p5717 : Nat.Prime 5717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1)]) (.cons p2 (.cons p1429 .nil)) (by decide +kernel)
private theorem p4411351541 : Nat.Prime 4411351541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (941, 1), (5717, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p941 (.cons p5717 .nil))))) (by decide +kernel)
private theorem row16603 : Covered 16603 16604 :=
  one (certified_pair (j:=16603) (d:=819) p4411349903 p4411351541 (by decide +kernel))
private theorem p255613 : Nat.Prime 255613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p179 .nil))))) (by decide +kernel)
private theorem p4411880381 : Nat.Prime 4411880381 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (863, 1), (255613, 1)]) (.cons p2 (.cons p5 (.cons p863 (.cons p255613 .nil)))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p4411883783 : Nat.Prime 4411883783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (109, 1), (587, 1), (1499, 1)]) (.cons p2 (.cons p23 (.cons p109 (.cons p587 (.cons p1499 .nil))))) (by decide +kernel)
private theorem row16604 : Covered 16604 16605 :=
  one (certified_pair (j:=16604) (d:=1701) p4411880381 p4411883783 (by decide +kernel))
private theorem p14939 : Nat.Prime 14939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p4412412919 : Nat.Prime 4412412919 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (61, 1), (269, 1), (14939, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p269 (.cons p14939 .nil))))) (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p4412414029 : Nat.Prime 4412414029 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 2), (3, 1), (11, 1), (5479, 1), (6101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5479 (.cons p6101 .nil))))) (by decide +kernel)
private theorem row16605 : Covered 16605 16606 :=
  one (certified_pair (j:=16605) (d:=555) p4412412919 p4412414029 (by decide +kernel))
private theorem p785501 : Nat.Prime 785501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (1571, 1)]) (.cons p2 (.cons p5 (.cons p1571 .nil))) (by decide +kernel)
private theorem p4412944619 : Nat.Prime 4412944619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (53, 2), (785501, 1)]) (.cons p2 (.cons p53 (.cons p785501 .nil))) (by decide +kernel)
private theorem p4412945177 : Nat.Prime 4412945177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (43, 1), (1193, 1), (10753, 1)]) (.cons p2 (.cons p43 (.cons p1193 (.cons p10753 .nil)))) (by decide +kernel)
private theorem row16606 : Covered 16606 16607 :=
  one (certified_pair (j:=16606) (d:=279) p4412944619 p4412945177 (by decide +kernel))
private theorem p1572871 : Nat.Prime 1572871 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (37, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p4413476027 : Nat.Prime 4413476027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (61, 1), (1572871, 1)]) (.cons p2 (.cons p23 (.cons p61 (.cons p1572871 .nil)))) (by decide +kernel)
private theorem p6577 : Nat.Prime 6577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p118387 : Nat.Prime 118387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (6577, 1)]) (.cons p2 (.cons p3 (.cons p6577 .nil))) (by decide +kernel)
private theorem p473549 : Nat.Prime 473549 :=
  certified_prime (a:=2) (f:=[(2, 2), (118387, 1)]) (.cons p2 (.cons p118387 .nil)) (by decide +kernel)
private theorem p4413476681 : Nat.Prime 4413476681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (233, 1), (473549, 1)]) (.cons p2 (.cons p5 (.cons p233 (.cons p473549 .nil)))) (by decide +kernel)
private theorem row16607 : Covered 16607 16608 :=
  one (certified_pair (j:=16607) (d:=327) p4413476027 p4413476681 (by decide +kernel))
private theorem p597133 : Nat.Prime 597133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 .nil)))) (by decide +kernel)
private theorem p13136927 : Nat.Prime 13136927 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (597133, 1)]) (.cons p2 (.cons p11 (.cons p597133 .nil))) (by decide +kernel)
private theorem p4414007473 : Nat.Prime 4414007473 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (13136927, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13136927 .nil)))) (by decide +kernel)
private theorem p147133607 : Nat.Prime 147133607 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (421, 1), (541, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p421 (.cons p541 .nil))))) (by decide +kernel)
private theorem p4414008211 : Nat.Prime 4414008211 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (147133607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p147133607 .nil)))) (by decide +kernel)
private theorem row16608 : Covered 16608 16609 :=
  one (certified_pair (j:=16608) (d:=369) p4414007473 p4414008211 (by decide +kernel))
private theorem p4951 : Nat.Prime 4951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p63689 : Nat.Prime 63689 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (419, 1)]) (.cons p2 (.cons p19 (.cons p419 .nil))) (by decide +kernel)
private theorem p4414539347 : Nat.Prime 4414539347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (4951, 1), (63689, 1)]) (.cons p2 (.cons p7 (.cons p4951 (.cons p63689 .nil)))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p684637 : Nat.Prime 684637 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (59, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p967 .nil)))) (by decide +kernel)
private theorem p4414539377 : Nat.Prime 4414539377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (31, 1), (684637, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p684637 .nil)))) (by decide +kernel)
private theorem row16609 : Covered 16609 16610 :=
  one (certified_pair (j:=16609) (d:=15) p4414539347 p4414539377 (by decide +kernel))
private theorem p2207535353 : Nat.Prime 2207535353 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (89, 1), (521, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p521 (.cons p541 .nil))))) (by decide +kernel)
private theorem p4415070707 : Nat.Prime 4415070707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2207535353, 1)]) (.cons p2 (.cons p2207535353 .nil)) (by decide +kernel)
private theorem p726163 : Nat.Prime 726163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (3271, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p3271 .nil)))) (by decide +kernel)
private theorem p55188389 : Nat.Prime 55188389 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (726163, 1)]) (.cons p2 (.cons p19 (.cons p726163 .nil))) (by decide +kernel)
private theorem p4415071121 : Nat.Prime 4415071121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (55188389, 1)]) (.cons p2 (.cons p5 (.cons p55188389 .nil))) (by decide +kernel)
private theorem row16610 : Covered 16610 16611 :=
  one (certified_pair (j:=16610) (d:=207) p4415070707 p4415071121 (by decide +kernel))
private theorem p4415602159 : Nat.Prime 4415602159 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 2), (11, 1), (83, 1), (139, 1), (1933, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p139 (.cons p1933 .nil)))))) (by decide +kernel)
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p4415602837 : Nat.Prime 4415602837 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 2), (3, 1), (23, 1), (2713, 1), (5897, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2713 (.cons p5897 .nil))))) (by decide +kernel)
private theorem row16611 : Covered 16611 16612 :=
  one (certified_pair (j:=16611) (d:=339) p4415602159 p4415602837 (by decide +kernel))
private theorem p2712613 : Nat.Prime 2712613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p751 .nil))))) (by decide +kernel)
private theorem p59677487 : Nat.Prime 59677487 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (2712613, 1)]) (.cons p2 (.cons p11 (.cons p2712613 .nil))) (by decide +kernel)
private theorem p4416134039 : Nat.Prime 4416134039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (37, 1), (59677487, 1)]) (.cons p2 (.cons p37 (.cons p59677487 .nil))) (by decide +kernel)
private theorem p4416134189 : Nat.Prime 4416134189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (83, 1), (131, 1), (1721, 1)]) (.cons p2 (.cons p59 (.cons p83 (.cons p131 (.cons p1721 .nil))))) (by decide +kernel)
private theorem row16612 : Covered 16612 16613 :=
  one (certified_pair (j:=16612) (d:=75) p4416134039 p4416134189 (by decide +kernel))
private theorem p10321 : Nat.Prime 10321 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p42793 : Nat.Prime 42793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p1783 .nil))) (by decide +kernel)
private theorem p4416665531 : Nat.Prime 4416665531 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (10321, 1), (42793, 1)]) (.cons p2 (.cons p5 (.cons p10321 (.cons p42793 .nil)))) (by decide +kernel)
private theorem p148091 : Nat.Prime 148091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p251 .nil)))) (by decide +kernel)
private theorem p552083249 : Nat.Prime 552083249 :=
  certified_prime (a:=3) (f:=[(2, 4), (233, 1), (148091, 1)]) (.cons p2 (.cons p233 (.cons p148091 .nil))) (by decide +kernel)
private theorem p4416665993 : Nat.Prime 4416665993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (552083249, 1)]) (.cons p2 (.cons p552083249 .nil)) (by decide +kernel)
private theorem row16613 : Covered 16613 16614 :=
  one (certified_pair (j:=16613) (d:=231) p4416665531 p4416665993 (by decide +kernel))
private theorem p22441 : Nat.Prime 22441 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p4417196677 : Nat.Prime 4417196677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (349, 1), (22441, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p349 (.cons p22441 .nil))))) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p6779 : Nat.Prime 6779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3389, 1)]) (.cons p2 (.cons p3389 .nil)) (by decide +kernel)
private theorem p2453999 : Nat.Prime 2453999 :=
  certified_prime (a:=7) (f:=[(2, 1), (181, 1), (6779, 1)]) (.cons p2 (.cons p181 (.cons p6779 .nil))) (by decide +kernel)
private theorem p736199701 : Nat.Prime 736199701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (2453999, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2453999 .nil)))) (by decide +kernel)
private theorem p4417198207 : Nat.Prime 4417198207 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (736199701, 1)]) (.cons p2 (.cons p3 (.cons p736199701 .nil))) (by decide +kernel)
private theorem row16614 : Covered 16614 16615 :=
  one (certified_pair (j:=16614) (d:=765) p4417196677 p4417198207 (by decide +kernel))
private theorem p39199 : Nat.Prime 39199 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (47, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p139 .nil)))) (by decide +kernel)
private theorem p2743931 : Nat.Prime 2743931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (39199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p39199 .nil)))) (by decide +kernel)
private theorem p4417728911 : Nat.Prime 4417728911 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (2743931, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p2743931 .nil))))) (by decide +kernel)
private theorem p32917 : Nat.Prime 32917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem p1185013 : Nat.Prime 1185013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (32917, 1)]) (.cons p2 (.cons p3 (.cons p32917 .nil))) (by decide +kernel)
private theorem p4740053 : Nat.Prime 4740053 :=
  certified_prime (a:=2) (f:=[(2, 2), (1185013, 1)]) (.cons p2 (.cons p1185013 .nil)) (by decide +kernel)
private theorem p4417729397 : Nat.Prime 4417729397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (233, 1), (4740053, 1)]) (.cons p2 (.cons p233 (.cons p4740053 .nil))) (by decide +kernel)
private theorem row16615 : Covered 16615 16616 :=
  one (certified_pair (j:=16615) (d:=243) p4417728911 p4417729397 (by decide +kernel))
private theorem p8807 : Nat.Prime 8807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p315590039 : Nat.Prime 315590039 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (23, 1), (41, 1), (8807, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p41 (.cons p8807 .nil))))) (by decide +kernel)
private theorem p4418260547 : Nat.Prime 4418260547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (315590039, 1)]) (.cons p2 (.cons p7 (.cons p315590039 .nil))) (by decide +kernel)
private theorem p17258833 : Nat.Prime 17258833 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 5), (23, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p193 .nil)))) (by decide +kernel)
private theorem p4418261249 : Nat.Prime 4418261249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (17258833, 1)]) (.cons p2 (.cons p17258833 .nil)) (by decide +kernel)
private theorem row16616 : Covered 16616 16617 :=
  one (certified_pair (j:=16616) (d:=351) p4418260547 p4418261249 (by decide +kernel))
private theorem p94771 : Nat.Prime 94771 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 6), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4418792647 : Nat.Prime 4418792647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (409, 1), (94771, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p409 (.cons p94771 .nil))))) (by decide +kernel)
private theorem p4418792701 : Nat.Prime 4418792701 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (31, 1), (103, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p103 (.cons p659 .nil))))))) (by decide +kernel)
private theorem row16617 : Covered 16617 16618 :=
  one (certified_pair (j:=16617) (d:=27) p4418792647 p4418792701 (by decide +kernel))
private theorem p43969 : Nat.Prime 43969 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p4419324191 : Nat.Prime 4419324191 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (23, 2), (43969, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p43969 .nil))))) (by decide +kernel)
private theorem p25321 : Nat.Prime 25321 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 .nil)))) (by decide +kernel)
private theorem p43633 : Nat.Prime 43633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p4419324773 : Nat.Prime 4419324773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (25321, 1), (43633, 1)]) (.cons p2 (.cons p25321 (.cons p43633 .nil))) (by decide +kernel)
private theorem row16618 : Covered 16618 16619 :=
  one (certified_pair (j:=16618) (d:=291) p4419324191 p4419324773 (by decide +kernel))
private theorem p266449 : Nat.Prime 266449 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p61 .nil))))) (by decide +kernel)
private theorem p4419856013 : Nat.Prime 4419856013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (29, 1), (266449, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p29 (.cons p266449 .nil))))) (by decide +kernel)
private theorem p28429 : Nat.Prime 28429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4419856631 : Nat.Prime 4419856631 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (2221, 1), (28429, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2221 (.cons p28429 .nil))))) (by decide +kernel)
private theorem row16619 : Covered 16619 16620 :=
  one (certified_pair (j:=16619) (d:=309) p4419856013 p4419856631 (by decide +kernel))
private theorem p1918571 : Nat.Prime 1918571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (173, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p1109 .nil)))) (by decide +kernel)
private theorem p11511427 : Nat.Prime 11511427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1918571, 1)]) (.cons p2 (.cons p3 (.cons p1918571 .nil))) (by decide +kernel)
private theorem p4420387969 : Nat.Prime 4420387969 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 7), (3, 1), (11511427, 1)]) (.cons p2 (.cons p3 (.cons p11511427 .nil))) (by decide +kernel)
private theorem p531169 : Nat.Prime 531169 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (11, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p503 .nil)))) (by decide +kernel)
private theorem p4420388419 : Nat.Prime 4420388419 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (73, 1), (531169, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 (.cons p531169 .nil))))) (by decide +kernel)
private theorem row16620 : Covered 16620 16621 :=
  one (certified_pair (j:=16620) (d:=225) p4420387969 p4420388419 (by decide +kernel))
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p2975047 : Nat.Prime 2975047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (4549, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p4549 .nil)))) (by decide +kernel)
private theorem p4420919843 : Nat.Prime 4420919843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (743, 1), (2975047, 1)]) (.cons p2 (.cons p743 (.cons p2975047 .nil))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p89189 : Nat.Prime 89189 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (2027, 1)]) (.cons p2 (.cons p11 (.cons p2027 .nil))) (by decide +kernel)
private theorem p4420920353 : Nat.Prime 4420920353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (1549, 1), (89189, 1)]) (.cons p2 (.cons p1549 (.cons p89189 .nil))) (by decide +kernel)
private theorem row16621 : Covered 16621 16622 :=
  one (certified_pair (j:=16621) (d:=255) p4420919843 p4420920353 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p1383433 : Nat.Prime 1383433 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (59, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p977 .nil)))) (by decide +kernel)
private theorem p4421451869 : Nat.Prime 4421451869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (47, 1), (1383433, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p1383433 .nil)))) (by decide +kernel)
private theorem p18041 : Nat.Prime 18041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4421452199 : Nat.Prime 4421452199 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (283, 1), (433, 1), (18041, 1)]) (.cons p2 (.cons p283 (.cons p433 (.cons p18041 .nil)))) (by decide +kernel)
private theorem row16622 : Covered 16622 16623 :=
  one (certified_pair (j:=16622) (d:=165) p4421451869 p4421452199 (by decide +kernel))
private theorem p4421983777 : Nat.Prime 4421983777 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (43, 1), (199, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p199 (.cons p769 .nil)))))) (by decide +kernel)
private theorem p24337 : Nat.Prime 24337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4421984227 : Nat.Prime 4421984227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (2753, 1), (24337, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2753 (.cons p24337 .nil))))) (by decide +kernel)
private theorem row16623 : Covered 16623 16624 :=
  one (certified_pair (j:=16623) (d:=225) p4421983777 p4421984227 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p1343413 : Nat.Prime 1343413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1777 .nil)))) (by decide +kernel)
private theorem p4422515597 : Nat.Prime 4422515597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (823, 1), (1343413, 1)]) (.cons p2 (.cons p823 (.cons p1343413 .nil))) (by decide +kernel)
private theorem p1248593 : Nat.Prime 1248593 :=
  certified_prime (a:=3) (f:=[(2, 4), (73, 1), (1069, 1)]) (.cons p2 (.cons p73 (.cons p1069 .nil))) (by decide +kernel)
private theorem p4422516407 : Nat.Prime 4422516407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (23, 1), (1248593, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p1248593 .nil))))) (by decide +kernel)
private theorem row16624 : Covered 16624 16625 :=
  one (certified_pair (j:=16624) (d:=405) p4422515597 p4422516407 (by decide +kernel))
private theorem p442304803 : Nat.Prime 442304803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (41, 1), (739, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p739 (.cons p811 .nil))))) (by decide +kernel)
private theorem p4423048031 : Nat.Prime 4423048031 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 1), (442304803, 1)]) (.cons p2 (.cons p5 (.cons p442304803 .nil))) (by decide +kernel)
private theorem p4423048037 : Nat.Prime 4423048037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (3023, 2)]) (.cons p2 (.cons p11 (.cons p3023 .nil))) (by decide +kernel)
private theorem row16625 : Covered 16625 16626 :=
  one (certified_pair (j:=16625) (d:=3) p4423048031 p4423048037 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p4423580023 : Nat.Prime 4423580023 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (43, 1), (53, 1), (101, 1), (3203, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p53 (.cons p101 (.cons p3203 .nil)))))) (by decide +kernel)
private theorem p4423580173 : Nat.Prime 4423580173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (89, 1), (313, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p313 (.cons p401 .nil)))))) (by decide +kernel)
private theorem row16626 : Covered 16626 16627 :=
  one (certified_pair (j:=16626) (d:=75) p4423580023 p4423580173 (by decide +kernel))
private theorem p4424112149 : Nat.Prime 4424112149 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (73, 1), (83, 1), (277, 1), (659, 1)]) (.cons p2 (.cons p73 (.cons p83 (.cons p277 (.cons p659 .nil))))) (by decide +kernel)
private theorem p4424112239 : Nat.Prime 4424112239 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (23, 1), (31, 1), (103, 1), (331, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 (.cons p31 (.cons p103 (.cons p331 .nil))))))) (by decide +kernel)
private theorem row16627 : Covered 16627 16628 :=
  one (certified_pair (j:=16627) (d:=45) p4424112149 p4424112239 (by decide +kernel))
private theorem p4424644127 : Nat.Prime 4424644127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (359, 1), (883, 1), (997, 1)]) (.cons p2 (.cons p7 (.cons p359 (.cons p883 (.cons p997 .nil))))) (by decide +kernel)
private theorem p23581 : Nat.Prime 23581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p4424644517 : Nat.Prime 4424644517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (769, 1), (23581, 1)]) (.cons p2 (.cons p61 (.cons p769 (.cons p23581 .nil)))) (by decide +kernel)
private theorem row16628 : Covered 16628 16629 :=
  one (certified_pair (j:=16628) (d:=195) p4424644127 p4424644517 (by decide +kernel))
private theorem p6073 : Nat.Prime 6073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4425176473 : Nat.Prime 4425176473 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (97, 1), (313, 1), (6073, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p313 (.cons p6073 .nil))))) (by decide +kernel)
private theorem p60727 : Nat.Prime 60727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p349 .nil)))) (by decide +kernel)
private theorem p4425176491 : Nat.Prime 4425176491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (347, 1), (60727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p347 (.cons p60727 .nil)))))) (by decide +kernel)
private theorem row16629 : Covered 16629 16630 :=
  one (certified_pair (j:=16629) (d:=9) p4425176473 p4425176491 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p123169 : Nat.Prime 123169 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p4425708509 : Nat.Prime 4425708509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (691, 1), (123169, 1)]) (.cons p2 (.cons p13 (.cons p691 (.cons p123169 .nil)))) (by decide +kernel)
private theorem p20887 : Nat.Prime 20887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 2)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1587413 : Nat.Prime 1587413 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (20887, 1)]) (.cons p2 (.cons p19 (.cons p20887 .nil))) (by decide +kernel)
private theorem p3174827 : Nat.Prime 3174827 :=
  certified_prime (a:=2) (f:=[(2, 1), (1587413, 1)]) (.cons p2 (.cons p1587413 .nil)) (by decide +kernel)
private theorem p4425708839 : Nat.Prime 4425708839 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (17, 1), (41, 1), (3174827, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p3174827 .nil)))) (by decide +kernel)
private theorem row16630 : Covered 16630 16631 :=
  one (certified_pair (j:=16630) (d:=165) p4425708509 p4425708839 (by decide +kernel))
private theorem p35543 : Nat.Prime 35543 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1367, 1)]) (.cons p2 (.cons p13 (.cons p1367 .nil))) (by decide +kernel)
private theorem p4426240877 : Nat.Prime 4426240877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (163, 1), (191, 1), (35543, 1)]) (.cons p2 (.cons p163 (.cons p191 (.cons p35543 .nil)))) (by decide +kernel)
private theorem p16633 : Nat.Prime 16633 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p201192769 : Nat.Prime 201192769 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 3), (7, 1), (16633, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p16633 .nil)))) (by decide +kernel)
private theorem p4426240919 : Nat.Prime 4426240919 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (201192769, 1)]) (.cons p2 (.cons p11 (.cons p201192769 .nil))) (by decide +kernel)
private theorem row16631 : Covered 16631 16632 :=
  one (certified_pair (j:=16631) (d:=21) p4426240877 p4426240919 (by decide +kernel))
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p737795371 : Nat.Prime 737795371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (503, 1), (3761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p503 (.cons p3761 .nil)))))) (by decide +kernel)
private theorem p4426772227 : Nat.Prime 4426772227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (737795371, 1)]) (.cons p2 (.cons p3 (.cons p737795371 .nil))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p4426774081 : Nat.Prime 4426774081 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 6), (3, 1), (5, 1), (2011, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2011 (.cons p2293 .nil))))) (by decide +kernel)
private theorem row16632 : Covered 16632 16633 :=
  one (certified_pair (j:=16632) (d:=927) p4426772227 p4426774081 (by decide +kernel))
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p18671 : Nat.Prime 18671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1867, 1)]) (.cons p2 (.cons p5 (.cons p1867 .nil))) (by decide +kernel)
private theorem p4427304863 : Nat.Prime 4427304863 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (2237, 1), (18671, 1)]) (.cons p2 (.cons p53 (.cons p2237 (.cons p18671 .nil)))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p221365301 : Nat.Prime 221365301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (47, 1), (3623, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p47 (.cons p3623 .nil))))) (by decide +kernel)
private theorem p4427306021 : Nat.Prime 4427306021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (221365301, 1)]) (.cons p2 (.cons p5 (.cons p221365301 .nil))) (by decide +kernel)
private theorem row16633 : Covered 16633 16634 :=
  one (certified_pair (j:=16633) (d:=579) p4427304863 p4427306021 (by decide +kernel))
private theorem p6653 : Nat.Prime 6653 :=
  certified_prime (a:=2) (f:=[(2, 2), (1663, 1)]) (.cons p2 (.cons p1663 .nil)) (by decide +kernel)
private theorem p4427837621 : Nat.Prime 4427837621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (107, 1), (311, 1), (6653, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p311 (.cons p6653 .nil))))) (by decide +kernel)
private theorem p35747 : Nat.Prime 35747 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (293, 1)]) (.cons p2 (.cons p61 (.cons p293 .nil))) (by decide +kernel)
private theorem p61933 : Nat.Prime 61933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p397 .nil)))) (by decide +kernel)
private theorem p4427837903 : Nat.Prime 4427837903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (35747, 1), (61933, 1)]) (.cons p2 (.cons p35747 (.cons p61933 .nil))) (by decide +kernel)
private theorem row16634 : Covered 16634 16635 :=
  one (certified_pair (j:=16634) (d:=141) p4427837621 p4427837903 (by decide +kernel))
private theorem p246020561 : Nat.Prime 246020561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1), (59, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p59 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p4428370099 : Nat.Prime 4428370099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (246020561, 1)]) (.cons p2 (.cons p3 (.cons p246020561 .nil))) (by decide +kernel)
private theorem p8893 : Nat.Prime 8893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p53359 : Nat.Prime 53359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8893, 1)]) (.cons p2 (.cons p3 (.cons p8893 .nil))) (by decide +kernel)
private theorem p4428370129 : Nat.Prime 4428370129 :=
  certified_prime_with_fuel (fuel:=33) (a:=33) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (19, 1), (53359, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p53359 .nil)))))) (by decide +kernel)
private theorem row16635 : Covered 16635 16636 :=
  one (certified_pair (j:=16635) (d:=15) p4428370099 p4428370129 (by decide +kernel))
private theorem p13754353 : Nat.Prime 13754353 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (29, 1), (41, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p241 .nil))))) (by decide +kernel)
private theorem p4428901667 : Nat.Prime 4428901667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (13754353, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p13754353 .nil)))) (by decide +kernel)
private theorem p57097 : Nat.Prime 57097 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1370329 : Nat.Prime 1370329 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 1), (57097, 1)]) (.cons p2 (.cons p3 (.cons p57097 .nil))) (by decide +kernel)
private theorem p4428903329 : Nat.Prime 4428903329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (101, 1), (1370329, 1)]) (.cons p2 (.cons p101 (.cons p1370329 .nil))) (by decide +kernel)
private theorem row16636 : Covered 16636 16637 :=
  one (certified_pair (j:=16636) (d:=831) p4428901667 p4428903329 (by decide +kernel))
private theorem p139871 : Nat.Prime 139871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (71, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p197 .nil)))) (by decide +kernel)
private theorem p76369567 : Nat.Prime 76369567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (139871, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p139871 .nil))))) (by decide +kernel)
private theorem p4429434887 : Nat.Prime 4429434887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (76369567, 1)]) (.cons p2 (.cons p29 (.cons p76369567 .nil))) (by decide +kernel)
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p31638821 : Nat.Prime 31638821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (239, 1), (6619, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p6619 .nil)))) (by decide +kernel)
private theorem p4429434941 : Nat.Prime 4429434941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (31638821, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31638821 .nil)))) (by decide +kernel)
private theorem row16637 : Covered 16637 16638 :=
  one (certified_pair (j:=16637) (d:=27) p4429434887 p4429434941 (by decide +kernel))
private theorem p25471 : Nat.Prime 25471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 .nil)))) (by decide +kernel)
private theorem p4429967263 : Nat.Prime 4429967263 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (101, 1), (25471, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p101 (.cons p25471 .nil)))))) (by decide +kernel)
private theorem p69457 : Nat.Prime 69457 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p1447 .nil))) (by decide +kernel)
private theorem p4429967461 : Nat.Prime 4429967461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1063, 1), (69457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1063 (.cons p69457 .nil))))) (by decide +kernel)
private theorem row16638 : Covered 16638 16639 :=
  one (certified_pair (j:=16638) (d:=99) p4429967263 p4429967461 (by decide +kernel))
private theorem p852347 : Nat.Prime 852347 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (43, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p43 (.cons p53 .nil))))) (by decide +kernel)
private theorem p4430499707 : Nat.Prime 4430499707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (113, 1), (852347, 1)]) (.cons p2 (.cons p23 (.cons p113 (.cons p852347 .nil)))) (by decide +kernel)
private theorem p252767 : Nat.Prime 252767 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (2689, 1)]) (.cons p2 (.cons p47 (.cons p2689 .nil))) (by decide +kernel)
private theorem p4430499977 : Nat.Prime 4430499977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (313, 1), (252767, 1)]) (.cons p2 (.cons p7 (.cons p313 (.cons p252767 .nil)))) (by decide +kernel)
private theorem row16639 : Covered 16639 16640 :=
  one (certified_pair (j:=16639) (d:=135) p4430499707 p4430499977 (by decide +kernel))
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p276939493 : Nat.Prime 276939493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (179, 1), (4159, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p179 (.cons p4159 .nil))))) (by decide +kernel)
private theorem p4431031889 : Nat.Prime 4431031889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (276939493, 1)]) (.cons p2 (.cons p276939493 .nil)) (by decide +kernel)
private theorem p89959 : Nat.Prime 89959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p47 .nil))))) (by decide +kernel)
private theorem p359837 : Nat.Prime 359837 :=
  certified_prime (a:=2) (f:=[(2, 2), (89959, 1)]) (.cons p2 (.cons p89959 .nil)) (by decide +kernel)
private theorem p4431032819 : Nat.Prime 4431032819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (131, 1), (359837, 1)]) (.cons p2 (.cons p47 (.cons p131 (.cons p359837 .nil)))) (by decide +kernel)
private theorem row16640 : Covered 16640 16641 :=
  one (certified_pair (j:=16640) (d:=465) p4431031889 p4431032819 (by decide +kernel))
private theorem p17183 : Nat.Prime 17183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (71, 1)]) (.cons p2 (.cons p11 (.cons p71 .nil))) (by decide +kernel)
private theorem p4431564433 : Nat.Prime 4431564433 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 4), (199, 1), (17183, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p17183 .nil)))) (by decide +kernel)
private theorem p105513461 : Nat.Prime 105513461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 2), (19, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p31 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p4431565363 : Nat.Prime 4431565363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (105513461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p105513461 .nil)))) (by decide +kernel)
private theorem row16641 : Covered 16641 16642 :=
  one (certified_pair (j:=16641) (d:=465) p4431564433 p4431565363 (by decide +kernel))
private theorem p7993 : Nat.Prime 7993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p31973 : Nat.Prime 31973 :=
  certified_prime (a:=2) (f:=[(2, 2), (7993, 1)]) (.cons p2 (.cons p7993 .nil)) (by decide +kernel)
private theorem p4432097261 : Nat.Prime 4432097261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (239, 1), (31973, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p239 (.cons p31973 .nil))))) (by decide +kernel)
private theorem p16175539 : Nat.Prime 16175539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (83, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p401 .nil)))) (by decide +kernel)
private theorem p4432097687 : Nat.Prime 4432097687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (137, 1), (16175539, 1)]) (.cons p2 (.cons p137 (.cons p16175539 .nil))) (by decide +kernel)
private theorem row16642 : Covered 16642 16643 :=
  one (certified_pair (j:=16642) (d:=213) p4432097261 p4432097687 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p16091 : Nat.Prime 16091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1609, 1)]) (.cons p2 (.cons p5 (.cons p1609 .nil))) (by decide +kernel)
private theorem p32183 : Nat.Prime 32183 :=
  certified_prime (a:=5) (f:=[(2, 1), (16091, 1)]) (.cons p2 (.cons p16091 .nil)) (by decide +kernel)
private theorem p4432628957 : Nat.Prime 4432628957 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (4919, 1), (32183, 1)]) (.cons p2 (.cons p7 (.cons p4919 (.cons p32183 .nil)))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p12491 : Nat.Prime 12491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p1249 .nil))) (by decide +kernel)
private theorem p7393 : Nat.Prime 7393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p177433 : Nat.Prime 177433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7393, 1)]) (.cons p2 (.cons p3 (.cons p7393 .nil))) (by decide +kernel)
private theorem p4432631207 : Nat.Prime 4432631207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (12491, 1), (177433, 1)]) (.cons p2 (.cons p12491 (.cons p177433 .nil))) (by decide +kernel)
private theorem row16643 : Covered 16643 16644 :=
  one (certified_pair (j:=16643) (d:=1125) p4432628957 p4432631207 (by decide +kernel))
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p13577 : Nat.Prime 13577 :=
  certified_prime (a:=3) (f:=[(2, 3), (1697, 1)]) (.cons p2 (.cons p1697 .nil)) (by decide +kernel)
private theorem p24628679 : Nat.Prime 24628679 :=
  certified_prime (a:=11) (f:=[(2, 1), (907, 1), (13577, 1)]) (.cons p2 (.cons p907 (.cons p13577 .nil))) (by decide +kernel)
private theorem p4433162221 : Nat.Prime 4433162221 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (24628679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24628679 .nil)))) (by decide +kernel)
private theorem p388057 : Nat.Prime 388057 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (19, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p92357567 : Nat.Prime 92357567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (388057, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p388057 .nil)))) (by decide +kernel)
private theorem p738860537 : Nat.Prime 738860537 :=
  certified_prime (a:=3) (f:=[(2, 3), (92357567, 1)]) (.cons p2 (.cons p92357567 .nil)) (by decide +kernel)
private theorem p4433163223 : Nat.Prime 4433163223 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (738860537, 1)]) (.cons p2 (.cons p3 (.cons p738860537 .nil))) (by decide +kernel)
private theorem row16644 : Covered 16644 16645 :=
  one (certified_pair (j:=16644) (d:=501) p4433162221 p4433163223 (by decide +kernel))
private theorem p43003 : Nat.Prime 43003 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (2389, 1)]) (.cons p2 (.cons p3 (.cons p2389 .nil))) (by decide +kernel)
private theorem p51551 : Nat.Prime 51551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (1031, 1)]) (.cons p2 (.cons p5 (.cons p1031 .nil))) (by decide +kernel)
private theorem p4433695307 : Nat.Prime 4433695307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43003, 1), (51551, 1)]) (.cons p2 (.cons p43003 (.cons p51551 .nil))) (by decide +kernel)
private theorem p12457 : Nat.Prime 12457 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p110842387 : Nat.Prime 110842387 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (1483, 1), (12457, 1)]) (.cons p2 (.cons p3 (.cons p1483 (.cons p12457 .nil)))) (by decide +kernel)
private theorem p4433695481 : Nat.Prime 4433695481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (110842387, 1)]) (.cons p2 (.cons p5 (.cons p110842387 .nil))) (by decide +kernel)
private theorem row16645 : Covered 16645 16646 :=
  one (certified_pair (j:=16645) (d:=87) p4433695307 p4433695481 (by decide +kernel))
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5329601 : Nat.Prime 5329601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (3331, 1)]) (.cons p2 (.cons p5 (.cons p3331 .nil))) (by decide +kernel)
private theorem p170547233 : Nat.Prime 170547233 :=
  certified_prime (a:=3) (f:=[(2, 5), (5329601, 1)]) (.cons p2 (.cons p5329601 .nil)) (by decide +kernel)
private theorem p4434228059 : Nat.Prime 4434228059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (170547233, 1)]) (.cons p2 (.cons p13 (.cons p170547233 .nil))) (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p7537 : Nat.Prime 7537 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p4434228137 : Nat.Prime 4434228137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (5657, 1), (7537, 1)]) (.cons p2 (.cons p13 (.cons p5657 (.cons p7537 .nil)))) (by decide +kernel)
private theorem row16646 : Covered 16646 16647 :=
  one (certified_pair (j:=16646) (d:=39) p4434228059 p4434228137 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p67193341 : Nat.Prime 67193341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (439, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p439 (.cons p2551 .nil))))) (by decide +kernel)
private theorem p4434760507 : Nat.Prime 4434760507 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67193341, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67193341 .nil)))) (by decide +kernel)
private theorem p47933 : Nat.Prime 47933 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (521, 1)]) (.cons p2 (.cons p23 (.cons p521 .nil))) (by decide +kernel)
private theorem p4434761161 : Nat.Prime 4434761161 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (257, 1), (47933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p257 (.cons p47933 .nil))))) (by decide +kernel)
private theorem row16647 : Covered 16647 16648 :=
  one (certified_pair (j:=16647) (d:=327) p4434760507 p4434761161 (by decide +kernel))
private theorem p1174601 : Nat.Prime 1174601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (839, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p839 .nil)))) (by decide +kernel)
private theorem p4435293377 : Nat.Prime 4435293377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (59, 1), (1174601, 1)]) (.cons p2 (.cons p59 (.cons p1174601 .nil))) (by decide +kernel)
private theorem p14879 : Nat.Prime 14879 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (173, 1)]) (.cons p2 (.cons p43 (.cons p173 .nil))) (by decide +kernel)
private theorem p29759 : Nat.Prime 29759 :=
  certified_prime (a:=7) (f:=[(2, 1), (14879, 1)]) (.cons p2 (.cons p14879 .nil)) (by decide +kernel)
private theorem p357109 : Nat.Prime 357109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (29759, 1)]) (.cons p2 (.cons p3 (.cons p29759 .nil))) (by decide +kernel)
private theorem p96419431 : Nat.Prime 96419431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (357109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p357109 .nil)))) (by decide +kernel)
private theorem p4435293827 : Nat.Prime 4435293827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (96419431, 1)]) (.cons p2 (.cons p23 (.cons p96419431 .nil))) (by decide +kernel)
private theorem row16648 : Covered 16648 16649 :=
  one (certified_pair (j:=16648) (d:=225) p4435293377 p4435293827 (by decide +kernel))
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p208333 : Nat.Prime 208333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (643, 1)]) (.cons p2 (.cons p3 (.cons p643 .nil))) (by decide +kernel)
private theorem p4435826237 : Nat.Prime 4435826237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5323, 1), (208333, 1)]) (.cons p2 (.cons p5323 (.cons p208333 .nil))) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p4435826567 : Nat.Prime 4435826567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (179, 1), (3083, 1), (4019, 1)]) (.cons p2 (.cons p179 (.cons p3083 (.cons p4019 .nil)))) (by decide +kernel)
private theorem row16649 : Covered 16649 16650 :=
  one (certified_pair (j:=16649) (d:=165) p4435826237 p4435826567 (by decide +kernel))
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p19489 : Nat.Prime 19489 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4436359027 : Nat.Prime 4436359027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (3449, 1), (19489, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3449 (.cons p19489 .nil))))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p16229 : Nat.Prime 16229 :=
  certified_prime (a:=2) (f:=[(2, 2), (4057, 1)]) (.cons p2 (.cons p4057 .nil)) (by decide +kernel)
private theorem p4436359441 : Nat.Prime 4436359441 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (67, 1), (16229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p67 (.cons p16229 .nil)))))) (by decide +kernel)
private theorem row16650 : Covered 16650 16651 :=
  one (certified_pair (j:=16650) (d:=207) p4436359027 p4436359441 (by decide +kernel))
private theorem p5009 : Nat.Prime 5009 :=
  certified_prime (a:=3) (f:=[(2, 4), (313, 1)]) (.cons p2 (.cons p313 .nil)) (by decide +kernel)
private theorem p2218446029 : Nat.Prime 2218446029 :=
  certified_prime (a:=2) (f:=[(2, 2), (263, 1), (421, 1), (5009, 1)]) (.cons p2 (.cons p263 (.cons p421 (.cons p5009 .nil)))) (by decide +kernel)
private theorem p4436892059 : Nat.Prime 4436892059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2218446029, 1)]) (.cons p2 (.cons p2218446029 .nil)) (by decide +kernel)
private theorem p16381 : Nat.Prime 16381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p33857 : Nat.Prime 33857 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 2)]) (.cons p2 (.cons p23 .nil)) (by decide +kernel)
private theorem p4436892137 : Nat.Prime 4436892137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (16381, 1), (33857, 1)]) (.cons p2 (.cons p16381 (.cons p33857 .nil))) (by decide +kernel)
private theorem row16651 : Covered 16651 16652 :=
  one (certified_pair (j:=16651) (d:=39) p4436892059 p4436892137 (by decide +kernel))
private theorem p10319593 : Nat.Prime 10319593 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (29, 1), (14827, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p14827 .nil)))) (by decide +kernel)
private theorem p4437424991 : Nat.Prime 4437424991 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 1), (43, 1), (10319593, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p10319593 .nil)))) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4437424997 : Nat.Prime 4437424997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 2), (1753, 2)]) (.cons p2 (.cons p19 (.cons p1753 .nil))) (by decide +kernel)
private theorem row16652 : Covered 16652 16653 :=
  one (certified_pair (j:=16652) (d:=3) p4437424991 p4437424997 (by decide +kernel))
private theorem p46171 : Nat.Prime 46171 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p369829711 : Nat.Prime 369829711 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 2), (5, 1), (89, 1), (46171, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p46171 .nil))))) (by decide +kernel)
private theorem p4437956533 : Nat.Prime 4437956533 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (369829711, 1)]) (.cons p2 (.cons p3 (.cons p369829711 .nil))) (by decide +kernel)
private theorem p4437959311 : Nat.Prime 4437959311 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (41, 1), (263, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 (.cons p263 (.cons p269 .nil))))))) (by decide +kernel)
private theorem row16653 : Covered 16653 16654 :=
  one (certified_pair (j:=16653) (d:=1389) p4437956533 p4437959311 (by decide +kernel))
private theorem p6661 : Nat.Prime 6661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p8329 : Nat.Prime 8329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p33317 : Nat.Prime 33317 :=
  certified_prime (a:=2) (f:=[(2, 2), (8329, 1)]) (.cons p2 (.cons p8329 .nil)) (by decide +kernel)
private theorem p4438490741 : Nat.Prime 4438490741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (6661, 1), (33317, 1)]) (.cons p2 (.cons p5 (.cons p6661 (.cons p33317 .nil)))) (by decide +kernel)
private theorem p4953673 : Nat.Prime 4953673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (107, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p643 .nil)))) (by decide +kernel)
private theorem p317035073 : Nat.Prime 317035073 :=
  certified_prime (a:=3) (f:=[(2, 6), (4953673, 1)]) (.cons p2 (.cons p4953673 .nil)) (by decide +kernel)
private theorem p4438491023 : Nat.Prime 4438491023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (317035073, 1)]) (.cons p2 (.cons p7 (.cons p317035073 .nil))) (by decide +kernel)
private theorem row16654 : Covered 16654 16655 :=
  one (certified_pair (j:=16654) (d:=141) p4438490741 p4438491023 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p4439023559 : Nat.Prime 4439023559 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (43, 1), (61, 1), (619, 1), (1367, 1)]) (.cons p2 (.cons p43 (.cons p61 (.cons p619 (.cons p1367 .nil))))) (by decide +kernel)
private theorem p32869 : Nat.Prime 32869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p4439024189 : Nat.Prime 4439024189 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (19, 1), (1777, 1), (32869, 1)]) (.cons p2 (.cons p19 (.cons p1777 (.cons p32869 .nil)))) (by decide +kernel)
private theorem row16655 : Covered 16655 16656 :=
  one (certified_pair (j:=16655) (d:=315) p4439023559 p4439024189 (by decide +kernel))
private theorem p45697 : Nat.Prime 45697 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2924609 : Nat.Prime 2924609 :=
  certified_prime (a:=3) (f:=[(2, 6), (45697, 1)]) (.cons p2 (.cons p45697 .nil)) (by decide +kernel)
private theorem p4439556463 : Nat.Prime 4439556463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (2924609, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p2924609 .nil))))) (by decide +kernel)
private theorem p79357 : Nat.Prime 79357 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (17, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p389 .nil)))) (by decide +kernel)
private theorem p476143 : Nat.Prime 476143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (79357, 1)]) (.cons p2 (.cons p3 (.cons p79357 .nil))) (by decide +kernel)
private theorem p4439557333 : Nat.Prime 4439557333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (37, 1), (476143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p476143 .nil))))) (by decide +kernel)
private theorem row16656 : Covered 16656 16657 :=
  one (certified_pair (j:=16656) (d:=435) p4439556463 p4439557333 (by decide +kernel))
private theorem p153001 : Nat.Prime 153001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4440089021 : Nat.Prime 4440089021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (1451, 1), (153001, 1)]) (.cons p2 (.cons p5 (.cons p1451 (.cons p153001 .nil)))) (by decide +kernel)
private theorem p12541 : Nat.Prime 12541 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p4440090887 : Nat.Prime 4440090887 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 3), (19, 1), (12541, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p12541 .nil))))) (by decide +kernel)
private theorem row16657 : Covered 16657 16658 :=
  one (certified_pair (j:=16657) (d:=933) p4440089021 p4440090887 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p21983281 : Nat.Prime 21983281 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 2), (757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p757 .nil))))) (by decide +kernel)
private theorem p4440622763 : Nat.Prime 4440622763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (101, 1), (21983281, 1)]) (.cons p2 (.cons p101 (.cons p21983281 .nil))) (by decide +kernel)
private theorem p39451 : Nat.Prime 39451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 .nil)))) (by decide +kernel)
private theorem p236707 : Nat.Prime 236707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (39451, 1)]) (.cons p2 (.cons p3 (.cons p39451 .nil))) (by decide +kernel)
private theorem p4440623321 : Nat.Prime 4440623321 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (67, 1), (236707, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p236707 .nil))))) (by decide +kernel)
private theorem row16658 : Covered 16658 16659 :=
  one (certified_pair (j:=16658) (d:=279) p4440622763 p4440623321 (by decide +kernel))
private theorem p30497 : Nat.Prime 30497 :=
  certified_prime (a:=3) (f:=[(2, 5), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p4441156123 : Nat.Prime 4441156123 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (1867, 1), (30497, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1867 (.cons p30497 .nil))))) (by decide +kernel)
private theorem p4441156201 : Nat.Prime 4441156201 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 2), (5, 2), (13, 1), (53, 1), (3581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p53 (.cons p3581 .nil)))))) (by decide +kernel)
private theorem row16659 : Covered 16659 16660 :=
  one (certified_pair (j:=16659) (d:=39) p4441156123 p4441156201 (by decide +kernel))
private theorem p1110422197 : Nat.Prime 1110422197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (13, 1), (43, 1), (6131, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p6131 .nil))))) (by decide +kernel)
private theorem p4441688789 : Nat.Prime 4441688789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1110422197, 1)]) (.cons p2 (.cons p1110422197 .nil)) (by decide +kernel)
private theorem p28111961 : Nat.Prime 28111961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (643, 1), (1093, 1)]) (.cons p2 (.cons p5 (.cons p643 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p4441689839 : Nat.Prime 4441689839 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (79, 1), (28111961, 1)]) (.cons p2 (.cons p79 (.cons p28111961 .nil))) (by decide +kernel)
private theorem row16660 : Covered 16660 16661 :=
  one (certified_pair (j:=16660) (d:=525) p4441688789 p4441689839 (by decide +kernel))
private theorem p30089 : Nat.Prime 30089 :=
  certified_prime (a:=3) (f:=[(2, 3), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p1624807 : Nat.Prime 1624807 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 3), (30089, 1)]) (.cons p2 (.cons p3 (.cons p30089 .nil))) (by decide +kernel)
private theorem p4442222339 : Nat.Prime 4442222339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1367, 1), (1624807, 1)]) (.cons p2 (.cons p1367 (.cons p1624807 .nil))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p34757 : Nat.Prime 34757 :=
  certified_prime (a:=2) (f:=[(2, 2), (8689, 1)]) (.cons p2 (.cons p8689 .nil)) (by decide +kernel)
private theorem p4442222657 : Nat.Prime 4442222657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (1997, 1), (34757, 1)]) (.cons p2 (.cons p1997 (.cons p34757 .nil))) (by decide +kernel)
private theorem row16661 : Covered 16661 16662 :=
  one (certified_pair (j:=16661) (d:=159) p4442222339 p4442222657 (by decide +kernel))
private theorem p148091831 : Nat.Prime 148091831 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (47, 1), (487, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p487 (.cons p647 .nil))))) (by decide +kernel)
private theorem p4442754931 : Nat.Prime 4442754931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (148091831, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p148091831 .nil)))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p6473 : Nat.Prime 6473 :=
  certified_prime (a:=3) (f:=[(2, 3), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p4442756497 : Nat.Prime 4442756497 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (79, 1), (181, 1), (6473, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p181 (.cons p6473 .nil))))) (by decide +kernel)
private theorem row16662 : Covered 16662 16663 :=
  one (certified_pair (j:=16662) (d:=783) p4442754931 p4442756497 (by decide +kernel))
private theorem p4663 : Nat.Prime 4663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4443288767 : Nat.Prime 4443288767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (2347, 1), (4663, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p2347 (.cons p4663 .nil))))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p4443289157 : Nat.Prime 4443289157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (151, 1), (313, 1), (1237, 1)]) (.cons p2 (.cons p19 (.cons p151 (.cons p313 (.cons p1237 .nil))))) (by decide +kernel)
private theorem row16663 : Covered 16663 16664 :=
  one (certified_pair (j:=16663) (d:=195) p4443288767 p4443289157 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p16691 : Nat.Prime 16691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1669, 1)]) (.cons p2 (.cons p5 (.cons p1669 .nil))) (by decide +kernel)
private theorem p433967 : Nat.Prime 433967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (16691, 1)]) (.cons p2 (.cons p13 (.cons p16691 .nil))) (by decide +kernel)
private theorem p55547777 : Nat.Prime 55547777 :=
  certified_prime (a:=3) (f:=[(2, 7), (433967, 1)]) (.cons p2 (.cons p433967 .nil)) (by decide +kernel)
private theorem p4443822161 : Nat.Prime 4443822161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (55547777, 1)]) (.cons p2 (.cons p5 (.cons p55547777 .nil))) (by decide +kernel)
private theorem p59281 : Nat.Prime 59281 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p4443822323 : Nat.Prime 4443822323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (1013, 1), (59281, 1)]) (.cons p2 (.cons p37 (.cons p1013 (.cons p59281 .nil)))) (by decide +kernel)
private theorem row16664 : Covered 16664 16665 :=
  one (certified_pair (j:=16664) (d:=81) p4443822161 p4443822323 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p147761 : Nat.Prime 147761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1847, 1)]) (.cons p2 (.cons p5 (.cons p1847 .nil))) (by decide +kernel)
private theorem p4444355359 : Nat.Prime 4444355359 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (557, 1), (147761, 1)]) (.cons p2 (.cons p3 (.cons p557 (.cons p147761 .nil)))) (by decide +kernel)
private theorem p50923 : Nat.Prime 50923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4444355749 : Nat.Prime 4444355749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1039, 1), (50923, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1039 (.cons p50923 .nil))))) (by decide +kernel)
private theorem row16665 : Covered 16665 16666 :=
  one (certified_pair (j:=16665) (d:=195) p4444355359 p4444355749 (by decide +kernel))
private theorem p7457867 : Nat.Prime 7457867 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (47, 1), (359, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p47 (.cons p359 .nil))))) (by decide +kernel)
private theorem p4444888733 : Nat.Prime 4444888733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (149, 1), (7457867, 1)]) (.cons p2 (.cons p149 (.cons p7457867 .nil))) (by decide +kernel)
private theorem p7239233 : Nat.Prime 7239233 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (11, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p113 .nil))))) (by decide +kernel)
private theorem p4444889063 : Nat.Prime 4444889063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (307, 1), (7239233, 1)]) (.cons p2 (.cons p307 (.cons p7239233 .nil))) (by decide +kernel)
private theorem row16666 : Covered 16666 16667 :=
  one (certified_pair (j:=16666) (d:=165) p4444888733 p4444889063 (by decide +kernel))
private theorem p214651 : Nat.Prime 214651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4445422211 : Nat.Prime 4445422211 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (19, 1), (109, 1), (214651, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p109 (.cons p214651 .nil))))) (by decide +kernel)
private theorem p12377 : Nat.Prime 12377 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4445422337 : Nat.Prime 4445422337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (23, 1), (61, 1), (12377, 1)]) (.cons p2 (.cons p23 (.cons p61 (.cons p12377 .nil)))) (by decide +kernel)
private theorem row16667 : Covered 16667 16668 :=
  one (certified_pair (j:=16667) (d:=63) p4445422211 p4445422337 (by decide +kernel))
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p246997537 : Nat.Prime 246997537 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (463, 1), (5557, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p5557 .nil)))) (by decide +kernel)
private theorem p4445955667 : Nat.Prime 4445955667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (246997537, 1)]) (.cons p2 (.cons p3 (.cons p246997537 .nil))) (by decide +kernel)
private theorem p1017847 : Nat.Prime 1017847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (61, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4445955697 : Nat.Prime 4445955697 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (1017847, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1017847 .nil))))) (by decide +kernel)
private theorem row16668 : Covered 16668 16669 :=
  one (certified_pair (j:=16668) (d:=15) p4445955667 p4445955697 (by decide +kernel))
private theorem p10847 : Nat.Prime 10847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p51241 : Nat.Prime 51241 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 .nil))))) (by decide +kernel)
private theorem p4446489017 : Nat.Prime 4446489017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (10847, 1), (51241, 1)]) (.cons p2 (.cons p10847 (.cons p51241 .nil))) (by decide +kernel)
private theorem p1138957 : Nat.Prime 1138957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (13, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p149 .nil))))) (by decide +kernel)
private theorem p4555829 : Nat.Prime 4555829 :=
  certified_prime (a:=2) (f:=[(2, 2), (1138957, 1)]) (.cons p2 (.cons p1138957 .nil)) (by decide +kernel)
private theorem p36446633 : Nat.Prime 36446633 :=
  certified_prime (a:=3) (f:=[(2, 3), (4555829, 1)]) (.cons p2 (.cons p4555829 .nil)) (by decide +kernel)
private theorem p4446489227 : Nat.Prime 4446489227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (61, 1), (36446633, 1)]) (.cons p2 (.cons p61 (.cons p36446633 .nil))) (by decide +kernel)
private theorem row16669 : Covered 16669 16670 :=
  one (certified_pair (j:=16669) (d:=105) p4446489017 p4446489227 (by decide +kernel))
private theorem p38336401 : Nat.Prime 38336401 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 2), (23, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p463 .nil))))) (by decide +kernel)
private theorem p2223511259 : Nat.Prime 2223511259 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (38336401, 1)]) (.cons p2 (.cons p29 (.cons p38336401 .nil))) (by decide +kernel)
private theorem p4447022519 : Nat.Prime 4447022519 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2223511259, 1)]) (.cons p2 (.cons p2223511259 .nil)) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p108793 : Nat.Prime 108793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p4447022669 : Nat.Prime 4447022669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (929, 1), (108793, 1)]) (.cons p2 (.cons p11 (.cons p929 (.cons p108793 .nil)))) (by decide +kernel)
private theorem row16670 : Covered 16670 16671 :=
  one (certified_pair (j:=16670) (d:=75) p4447022519 p4447022669 (by decide +kernel))
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8543 : Nat.Prime 8543 :=
  certified_prime (a:=5) (f:=[(2, 1), (4271, 1)]) (.cons p2 (.cons p4271 .nil)) (by decide +kernel)
private theorem p2323697 : Nat.Prime 2323697 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (8543, 1)]) (.cons p2 (.cons p17 (.cons p8543 .nil))) (by decide +kernel)
private theorem p4447556059 : Nat.Prime 4447556059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (2323697, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p2323697 .nil))))) (by decide +kernel)
private theorem p18713 : Nat.Prime 18713 :=
  certified_prime (a:=3) (f:=[(2, 3), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p4447556137 : Nat.Prime 4447556137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (3301, 1), (18713, 1)]) (.cons p2 (.cons p3 (.cons p3301 (.cons p18713 .nil)))) (by decide +kernel)
private theorem row16671 : Covered 16671 16672 :=
  one (certified_pair (j:=16671) (d:=39) p4447556059 p4447556137 (by decide +kernel))
private theorem p24509 : Nat.Prime 24509 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (557, 1)]) (.cons p2 (.cons p11 (.cons p557 .nil))) (by decide +kernel)
private theorem p58527493 : Nat.Prime 58527493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (199, 1), (24509, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p24509 .nil)))) (by decide +kernel)
private theorem p4448089469 : Nat.Prime 4448089469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (58527493, 1)]) (.cons p2 (.cons p19 (.cons p58527493 .nil))) (by decide +kernel)
private theorem p12641 : Nat.Prime 12641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p175939 : Nat.Prime 175939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p71 .nil))))) (by decide +kernel)
private theorem p4448089799 : Nat.Prime 4448089799 :=
  certified_prime_with_fuel (fuel:=33) (a:=37) (f:=[(2, 1), (12641, 1), (175939, 1)]) (.cons p2 (.cons p12641 (.cons p175939 .nil))) (by decide +kernel)
private theorem row16672 : Covered 16672 16673 :=
  one (certified_pair (j:=16672) (d:=165) p4448089469 p4448089799 (by decide +kernel))
private theorem p8087 : Nat.Prime 8087 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (311, 1)]) (.cons p2 (.cons p13 (.cons p311 .nil))) (by decide +kernel)
private theorem p48523 : Nat.Prime 48523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8087, 1)]) (.cons p2 (.cons p3 (.cons p8087 .nil))) (by decide +kernel)
private theorem p194093 : Nat.Prime 194093 :=
  certified_prime (a:=2) (f:=[(2, 2), (48523, 1)]) (.cons p2 (.cons p48523 .nil)) (by decide +kernel)
private theorem p388187 : Nat.Prime 388187 :=
  certified_prime (a:=2) (f:=[(2, 1), (194093, 1)]) (.cons p2 (.cons p194093 .nil)) (by decide +kernel)
private theorem p444862303 : Nat.Prime 444862303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (191, 1), (388187, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p388187 .nil)))) (by decide +kernel)
private theorem p4448623031 : Nat.Prime 4448623031 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (444862303, 1)]) (.cons p2 (.cons p5 (.cons p444862303 .nil))) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p51503 : Nat.Prime 51503 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (2341, 1)]) (.cons p2 (.cons p11 (.cons p2341 .nil))) (by decide +kernel)
private theorem p18232063 : Nat.Prime 18232063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (51503, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p51503 .nil)))) (by decide +kernel)
private theorem p4448623373 : Nat.Prime 4448623373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (18232063, 1)]) (.cons p2 (.cons p61 (.cons p18232063 .nil))) (by decide +kernel)
private theorem row16673 : Covered 16673 16674 :=
  one (certified_pair (j:=16673) (d:=171) p4448623031 p4448623373 (by decide +kernel))
private theorem p6562177 : Nat.Prime 6562177 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (23, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p743 .nil)))) (by decide +kernel)
private theorem p4449156007 : Nat.Prime 4449156007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (113, 1), (6562177, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p6562177 .nil)))) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p9506747 : Nat.Prime 9506747 :=
  certified_prime (a:=2) (f:=[(2, 1), (1789, 1), (2657, 1)]) (.cons p2 (.cons p1789 (.cons p2657 .nil))) (by decide +kernel)
private theorem p4449157597 : Nat.Prime 4449157597 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (9506747, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p9506747 .nil)))) (by decide +kernel)
private theorem row16674 : Covered 16674 16675 :=
  one (certified_pair (j:=16674) (d:=795) p4449156007 p4449157597 (by decide +kernel))
private theorem p2133121 : Nat.Prime 2133121 :=
  certified_prime (a:=17) (f:=[(2, 7), (3, 1), (5, 1), (11, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p101 .nil))))) (by decide +kernel)
private theorem p4449690407 : Nat.Prime 4449690407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (149, 1), (2133121, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p2133121 .nil)))) (by decide +kernel)
private theorem p124781 : Nat.Prime 124781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p367 .nil)))) (by decide +kernel)
private theorem p4449690461 : Nat.Prime 4449690461 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (1783, 1), (124781, 1)]) (.cons p2 (.cons p5 (.cons p1783 (.cons p124781 .nil)))) (by decide +kernel)
private theorem row16675 : Covered 16675 16676 :=
  one (certified_pair (j:=16675) (d:=27) p4449690407 p4449690461 (by decide +kernel))
private theorem p17599 : Nat.Prime 17599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p419 .nil)))) (by decide +kernel)
private theorem p4450223933 : Nat.Prime 4450223933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (821, 1), (17599, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p821 (.cons p17599 .nil))))) (by decide +kernel)
private theorem p202282921 : Nat.Prime 202282921 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 6), (5, 1), (7, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p991 .nil))))) (by decide +kernel)
private theorem p4450224263 : Nat.Prime 4450224263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (202282921, 1)]) (.cons p2 (.cons p11 (.cons p202282921 .nil))) (by decide +kernel)
private theorem row16676 : Covered 16676 16677 :=
  one (certified_pair (j:=16676) (d:=165) p4450223933 p4450224263 (by decide +kernel))
private theorem p260461 : Nat.Prime 260461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1447 .nil)))) (by decide +kernel)
private theorem p4450757569 : Nat.Prime 4450757569 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 6), (3, 1), (89, 1), (260461, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p260461 .nil)))) (by decide +kernel)
private theorem p29201 : Nat.Prime 29201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p4450758019 : Nat.Prime 4450758019 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (191, 1), (29201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p191 (.cons p29201 .nil)))))) (by decide +kernel)
private theorem row16677 : Covered 16677 16678 :=
  one (certified_pair (j:=16677) (d:=225) p4450757569 p4450758019 (by decide +kernel))
private theorem p202331431 : Nat.Prime 202331431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (337, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p337 (.cons p953 .nil)))))) (by decide +kernel)
private theorem p4451291483 : Nat.Prime 4451291483 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (202331431, 1)]) (.cons p2 (.cons p11 (.cons p202331431 .nil))) (by decide +kernel)
private theorem p43933 : Nat.Prime 43933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p523 .nil)))) (by decide +kernel)
private theorem p4451291561 : Nat.Prime 4451291561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (149, 1), (43933, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p149 (.cons p43933 .nil))))) (by decide +kernel)
private theorem row16678 : Covered 16678 16679 :=
  one (certified_pair (j:=16678) (d:=39) p4451291483 p4451291561 (by decide +kernel))
private theorem p65729 : Nat.Prime 65729 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (79, 1)]) (.cons p2 (.cons p13 (.cons p79 .nil))) (by decide +kernel)
private theorem p4451825171 : Nat.Prime 4451825171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (521, 1), (65729, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p521 (.cons p65729 .nil))))) (by decide +kernel)
private theorem p39748441 : Nat.Prime 39748441 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (139, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p2383 .nil))))) (by decide +kernel)
private theorem p4451825393 : Nat.Prime 4451825393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (39748441, 1)]) (.cons p2 (.cons p7 (.cons p39748441 .nil))) (by decide +kernel)
private theorem row16679 : Covered 16679 16680 :=
  one (certified_pair (j:=16679) (d:=111) p4451825171 p4451825393 (by decide +kernel))
private theorem p148411969 : Nat.Prime 148411969 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 1), (67, 1), (83, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p83 (.cons p139 .nil))))) (by decide +kernel)
private theorem p4452359071 : Nat.Prime 4452359071 :=
  certified_prime_with_fuel (fuel:=33) (a:=21) (f:=[(2, 1), (3, 1), (5, 1), (148411969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p148411969 .nil)))) (by decide +kernel)
private theorem p4452359077 : Nat.Prime 4452359077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (11, 2), (337, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p337 .nil)))) (by decide +kernel)
private theorem row16680 : Covered 16680 16681 :=
  one (certified_pair (j:=16680) (d:=3) p4452359071 p4452359077 (by decide +kernel))
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p1477403 : Nat.Prime 1477403 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (2287, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p2287 .nil)))) (by decide +kernel)
private theorem p4452892643 : Nat.Prime 4452892643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (137, 1), (1477403, 1)]) (.cons p2 (.cons p11 (.cons p137 (.cons p1477403 .nil)))) (by decide +kernel)
private theorem p13723 : Nat.Prime 13723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p2287 .nil))) (by decide +kernel)
private theorem p82339 : Nat.Prime 82339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13723, 1)]) (.cons p2 (.cons p3 (.cons p13723 .nil))) (by decide +kernel)
private theorem p139152911 : Nat.Prime 139152911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 2), (82339, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p82339 .nil)))) (by decide +kernel)
private theorem p4452893153 : Nat.Prime 4452893153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (139152911, 1)]) (.cons p2 (.cons p139152911 .nil)) (by decide +kernel)
private theorem row16681 : Covered 16681 16682 :=
  one (certified_pair (j:=16681) (d:=255) p4452892643 p4452893153 (by decide +kernel))
private theorem p12071 : Nat.Prime 12071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4453426457 : Nat.Prime 4453426457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (107, 1), (431, 1), (12071, 1)]) (.cons p2 (.cons p107 (.cons p431 (.cons p12071 .nil)))) (by decide +kernel)
private theorem p42073 : Nat.Prime 42073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p1753 .nil))) (by decide +kernel)
private theorem p4453427051 : Nat.Prime 4453427051 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 2), (29, 1), (73, 1), (42073, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p73 (.cons p42073 .nil))))) (by decide +kernel)
private theorem row16682 : Covered 16682 16683 :=
  one (certified_pair (j:=16682) (d:=297) p4453426457 p4453427051 (by decide +kernel))
private theorem p10168859 : Nat.Prime 10168859 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (37, 1), (67, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p67 (.cons p293 .nil))))) (by decide +kernel)
private theorem p4453960243 : Nat.Prime 4453960243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (10168859, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p10168859 .nil)))) (by decide +kernel)
private theorem p89653 : Nat.Prime 89653 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (31, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p241 .nil)))) (by decide +kernel)
private theorem p4453961041 : Nat.Prime 4453961041 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (23, 1), (89653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p89653 .nil))))) (by decide +kernel)
private theorem row16683 : Covered 16683 16684 :=
  one (certified_pair (j:=16683) (d:=399) p4453960243 p4453961041 (by decide +kernel))
private theorem p4454494307 : Nat.Prime 4454494307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (173, 1), (349, 1), (997, 1)]) (.cons p2 (.cons p37 (.cons p173 (.cons p349 (.cons p997 .nil))))) (by decide +kernel)
private theorem p2626471 : Nat.Prime 2626471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p379 .nil)))))) (by decide +kernel)
private theorem p4454494817 : Nat.Prime 4454494817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (53, 1), (2626471, 1)]) (.cons p2 (.cons p53 (.cons p2626471 .nil))) (by decide +kernel)
private theorem row16684 : Covered 16684 16685 :=
  one (certified_pair (j:=16684) (d:=255) p4454494307 p4454494817 (by decide +kernel))
private theorem p8861 : Nat.Prime 8861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p443 .nil))) (by decide +kernel)
private theorem p4749497 : Nat.Prime 4749497 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (8861, 1)]) (.cons p2 (.cons p67 (.cons p8861 .nil))) (by decide +kernel)
private theorem p4455028187 : Nat.Prime 4455028187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (67, 1), (4749497, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p4749497 .nil)))) (by decide +kernel)
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p159793 : Nat.Prime 159793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (3329, 1)]) (.cons p2 (.cons p3 (.cons p3329 .nil))) (by decide +kernel)
private theorem p4455028841 : Nat.Prime 4455028841 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (5, 1), (17, 1), (41, 1), (159793, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p159793 .nil))))) (by decide +kernel)
private theorem row16685 : Covered 16685 16686 :=
  one (certified_pair (j:=16685) (d:=327) p4455028187 p4455028841 (by decide +kernel))
private theorem p2690557 : Nat.Prime 2690557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p109 .nil))))) (by decide +kernel)
private theorem p4455562393 : Nat.Prime 4455562393 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (23, 1), (2690557, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2690557 .nil)))) (by decide +kernel)
private theorem p13327 : Nat.Prime 13327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p2221 .nil))) (by decide +kernel)
private theorem p55721 : Nat.Prime 55721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p199 .nil)))) (by decide +kernel)
private theorem p4455562603 : Nat.Prime 4455562603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13327, 1), (55721, 1)]) (.cons p2 (.cons p3 (.cons p13327 (.cons p55721 .nil)))) (by decide +kernel)
private theorem row16686 : Covered 16686 16687 :=
  one (certified_pair (j:=16686) (d:=105) p4455562393 p4455562603 (by decide +kernel))
private theorem p159431 : Nat.Prime 159431 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (107, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p149 .nil)))) (by decide +kernel)
private theorem p4456096451 : Nat.Prime 4456096451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (43, 1), (159431, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 (.cons p159431 .nil))))) (by decide +kernel)
private theorem p4095677 : Nat.Prime 4095677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (79, 1), (997, 1)]) (.cons p2 (.cons p13 (.cons p79 (.cons p997 .nil)))) (by decide +kernel)
private theorem p4456096577 : Nat.Prime 4456096577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (17, 1), (4095677, 1)]) (.cons p2 (.cons p17 (.cons p4095677 .nil))) (by decide +kernel)
private theorem row16687 : Covered 16687 16688 :=
  one (certified_pair (j:=16687) (d:=63) p4456096451 p4456096577 (by decide +kernel))
private theorem p4456630511 : Nat.Prime 4456630511 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (43, 1), (139, 1), (173, 1), (431, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p139 (.cons p173 (.cons p431 .nil)))))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4456630613 : Nat.Prime 4456630613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (937, 1), (4591, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p937 (.cons p4591 .nil))))) (by decide +kernel)
private theorem row16688 : Covered 16688 16689 :=
  one (certified_pair (j:=16688) (d:=51) p4456630511 p4456630613 (by decide +kernel))
private theorem p67532797 : Nat.Prime 67532797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1), (167, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p167 (.cons p239 .nil))))) (by decide +kernel)
private theorem p4457164603 : Nat.Prime 4457164603 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (11, 1), (67532797, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67532797 .nil)))) (by decide +kernel)
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4457164681 : Nat.Prime 4457164681 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (1453, 1), (8521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1453 (.cons p8521 .nil))))) (by decide +kernel)
private theorem row16689 : Covered 16689 16690 :=
  one (certified_pair (j:=16689) (d:=39) p4457164603 p4457164681 (by decide +kernel))
private theorem p18301 : Nat.Prime 18301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p329419 : Nat.Prime 329419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (18301, 1)]) (.cons p2 (.cons p3 (.cons p18301 .nil))) (by decide +kernel)
private theorem p11200247 : Nat.Prime 11200247 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (329419, 1)]) (.cons p2 (.cons p17 (.cons p329419 .nil))) (by decide +kernel)
private theorem p4457698307 : Nat.Prime 4457698307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (199, 1), (11200247, 1)]) (.cons p2 (.cons p199 (.cons p11200247 .nil))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p81943 : Nat.Prime 81943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (1951, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1951 .nil)))) (by decide +kernel)
private theorem p4457699201 : Nat.Prime 4457699201 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 7), (5, 2), (17, 1), (81943, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p81943 .nil)))) (by decide +kernel)
private theorem row16690 : Covered 16690 16691 :=
  one (certified_pair (j:=16690) (d:=447) p4457698307 p4457699201 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p530237 : Nat.Prime 530237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (653, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p653 .nil)))) (by decide +kernel)
private theorem p4458232697 : Nat.Prime 4458232697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1051, 1), (530237, 1)]) (.cons p2 (.cons p1051 (.cons p530237 .nil))) (by decide +kernel)
private theorem p20857 : Nat.Prime 20857 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p583997 : Nat.Prime 583997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (20857, 1)]) (.cons p2 (.cons p7 (.cons p20857 .nil))) (by decide +kernel)
private theorem p4458233099 : Nat.Prime 4458233099 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (11, 1), (347, 1), (583997, 1)]) (.cons p2 (.cons p11 (.cons p347 (.cons p583997 .nil)))) (by decide +kernel)
private theorem row16691 : Covered 16691 16692 :=
  one (certified_pair (j:=16691) (d:=201) p4458232697 p4458233099 (by decide +kernel))
private theorem p276461 : Nat.Prime 276461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p601 .nil)))) (by decide +kernel)
private theorem p2211689 : Nat.Prime 2211689 :=
  certified_prime (a:=3) (f:=[(2, 3), (276461, 1)]) (.cons p2 (.cons p276461 .nil)) (by decide +kernel)
private theorem p4423379 : Nat.Prime 4423379 :=
  certified_prime (a:=2) (f:=[(2, 1), (2211689, 1)]) (.cons p2 (.cons p2211689 .nil)) (by decide +kernel)
private theorem p185781919 : Nat.Prime 185781919 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (7, 1), (4423379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4423379 .nil)))) (by decide +kernel)
private theorem p4458766057 : Nat.Prime 4458766057 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (185781919, 1)]) (.cons p2 (.cons p3 (.cons p185781919 .nil))) (by decide +kernel)
private theorem p143461 : Nat.Prime 143461 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p797 .nil)))) (by decide +kernel)
private theorem p21232229 : Nat.Prime 21232229 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (143461, 1)]) (.cons p2 (.cons p37 (.cons p143461 .nil))) (by decide +kernel)
private theorem p4458768091 : Nat.Prime 4458768091 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (21232229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p21232229 .nil))))) (by decide +kernel)
private theorem row16692 : Covered 16692 16693 :=
  one (certified_pair (j:=16692) (d:=1017) p4458766057 p4458768091 (by decide +kernel))
private theorem p15823 : Nat.Prime 15823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p4459301153 : Nat.Prime 4459301153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (8807, 1), (15823, 1)]) (.cons p2 (.cons p8807 (.cons p15823 .nil))) (by decide +kernel)
private theorem p11117 : Nat.Prime 11117 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (397, 1)]) (.cons p2 (.cons p7 (.cons p397 .nil))) (by decide +kernel)
private theorem p88937 : Nat.Prime 88937 :=
  certified_prime (a:=3) (f:=[(2, 3), (11117, 1)]) (.cons p2 (.cons p11117 .nil)) (by decide +kernel)
private theorem p19388267 : Nat.Prime 19388267 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (88937, 1)]) (.cons p2 (.cons p109 (.cons p88937 .nil))) (by decide +kernel)
private theorem p4459301411 : Nat.Prime 4459301411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (19388267, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p19388267 .nil)))) (by decide +kernel)
private theorem row16693 : Covered 16693 16694 :=
  one (certified_pair (j:=16693) (d:=129) p4459301153 p4459301411 (by decide +kernel))
private theorem p23472817 : Nat.Prime 23472817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (293, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p4459835231 : Nat.Prime 4459835231 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (23472817, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23472817 .nil)))) (by decide +kernel)
private theorem p15569 : Nat.Prime 15569 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p139 .nil))) (by decide +kernel)
private theorem p1899419 : Nat.Prime 1899419 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (15569, 1)]) (.cons p2 (.cons p61 (.cons p15569 .nil))) (by decide +kernel)
private theorem p4459835813 : Nat.Prime 4459835813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (587, 1), (1899419, 1)]) (.cons p2 (.cons p587 (.cons p1899419 .nil))) (by decide +kernel)
private theorem row16694 : Covered 16694 16695 :=
  one (certified_pair (j:=16694) (d:=291) p4459835231 p4459835813 (by decide +kernel))
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3608713 : Nat.Prime 3608713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (5569, 1)]) (.cons p2 (.cons p3 (.cons p5569 .nil))) (by decide +kernel)
private theorem p4460369269 : Nat.Prime 4460369269 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (103, 1), (3608713, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p3608713 .nil)))) (by decide +kernel)
private theorem p617951 : Nat.Prime 617951 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 2), (17, 1), (727, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p727 .nil)))) (by decide +kernel)
private theorem p4460370319 : Nat.Prime 4460370319 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (401, 1), (617951, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p617951 .nil)))) (by decide +kernel)
private theorem row16695 : Covered 16695 16696 :=
  one (certified_pair (j:=16695) (d:=525) p4460369269 p4460370319 (by decide +kernel))
private theorem p321901 : Nat.Prime 321901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p4460904059 : Nat.Prime 4460904059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 2), (41, 1), (321901, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p321901 .nil)))) (by decide +kernel)
private theorem p703169 : Nat.Prime 703169 :=
  certified_prime (a:=3) (f:=[(2, 6), (10987, 1)]) (.cons p2 (.cons p10987 .nil)) (by decide +kernel)
private theorem p4460904137 : Nat.Prime 4460904137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (61, 1), (703169, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p703169 .nil)))) (by decide +kernel)
private theorem row16696 : Covered 16696 16697 :=
  one (certified_pair (j:=16696) (d:=39) p4460904059 p4460904137 (by decide +kernel))
private theorem p4283 : Nat.Prime 4283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2141, 1)]) (.cons p2 (.cons p2141 .nil)) (by decide +kernel)
private theorem p4461438347 : Nat.Prime 4461438347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (53, 1), (317, 1), (4283, 1)]) (.cons p2 (.cons p31 (.cons p53 (.cons p317 (.cons p4283 .nil))))) (by decide +kernel)
private theorem p4461438521 : Nat.Prime 4461438521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (17, 1), (139, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p139 (.cons p613 .nil))))))) (by decide +kernel)
private theorem row16697 : Covered 16697 16698 :=
  one (certified_pair (j:=16697) (d:=87) p4461438347 p4461438521 (by decide +kernel))
private theorem p104623 : Nat.Prime 104623 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p53 .nil))))) (by decide +kernel)
private theorem p418493 : Nat.Prime 418493 :=
  certified_prime (a:=2) (f:=[(2, 2), (104623, 1)]) (.cons p2 (.cons p104623 .nil)) (by decide +kernel)
private theorem p4461972367 : Nat.Prime 4461972367 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (1777, 1), (418493, 1)]) (.cons p2 (.cons p3 (.cons p1777 (.cons p418493 .nil)))) (by decide +kernel)
private theorem p5902081 : Nat.Prime 5902081 :=
  certified_prime (a:=21) (f:=[(2, 8), (3, 1), (5, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p53 .nil))))) (by decide +kernel)
private theorem p4461973237 : Nat.Prime 4461973237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (5902081, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5902081 .nil)))) (by decide +kernel)
private theorem row16698 : Covered 16698 16699 :=
  one (certified_pair (j:=16698) (d:=435) p4461972367 p4461973237 (by decide +kernel))
private theorem p4462506833 : Nat.Prime 4462506833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 3), (449, 1), (1811, 1)]) (.cons p2 (.cons p7 (.cons p449 (.cons p1811 .nil)))) (by decide +kernel)
private theorem p17623 : Nat.Prime 17623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p387707 : Nat.Prime 387707 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17623, 1)]) (.cons p2 (.cons p11 (.cons p17623 .nil))) (by decide +kernel)
private theorem p4462507571 : Nat.Prime 4462507571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (1151, 1), (387707, 1)]) (.cons p2 (.cons p5 (.cons p1151 (.cons p387707 .nil)))) (by decide +kernel)
private theorem row16699 : Covered 16699 16700 :=
  one (certified_pair (j:=16699) (d:=369) p4462506833 p4462507571 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p18517 : Nat.Prime 18517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1543, 1)]) (.cons p2 (.cons p3 (.cons p1543 .nil))) (by decide +kernel)
private theorem p159394337 : Nat.Prime 159394337 :=
  certified_prime (a:=3) (f:=[(2, 5), (269, 1), (18517, 1)]) (.cons p2 (.cons p269 (.cons p18517 .nil))) (by decide +kernel)
private theorem p2231520719 : Nat.Prime 2231520719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (159394337, 1)]) (.cons p2 (.cons p7 (.cons p159394337 .nil))) (by decide +kernel)
private theorem p4463041439 : Nat.Prime 4463041439 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (2231520719, 1)]) (.cons p2 (.cons p2231520719 .nil)) (by decide +kernel)
private theorem p13451 : Nat.Prime 13451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p159394351 : Nat.Prime 159394351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (79, 1), (13451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p13451 .nil))))) (by decide +kernel)
private theorem p4463041829 : Nat.Prime 4463041829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (159394351, 1)]) (.cons p2 (.cons p7 (.cons p159394351 .nil))) (by decide +kernel)
private theorem row16700 : Covered 16700 16701 :=
  one (certified_pair (j:=16700) (d:=195) p4463041439 p4463041829 (by decide +kernel))
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p103123 : Nat.Prime 103123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p337 .nil)))) (by decide +kernel)
private theorem p4463575933 : Nat.Prime 4463575933 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (3607, 1), (103123, 1)]) (.cons p2 (.cons p3 (.cons p3607 (.cons p103123 .nil)))) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p4463576263 : Nat.Prime 4463576263 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (107, 1), (569, 1), (4073, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p569 (.cons p4073 .nil))))) (by decide +kernel)
private theorem row16701 : Covered 16701 16702 :=
  one (certified_pair (j:=16701) (d:=165) p4463575933 p4463576263 (by decide +kernel))
private theorem p151799 : Nat.Prime 151799 :=
  certified_prime (a:=7) (f:=[(2, 1), (71, 1), (1069, 1)]) (.cons p2 (.cons p71 (.cons p1069 .nil))) (by decide +kernel)
private theorem p1214393 : Nat.Prime 1214393 :=
  certified_prime (a:=3) (f:=[(2, 3), (151799, 1)]) (.cons p2 (.cons p151799 .nil)) (by decide +kernel)
private theorem p2428787 : Nat.Prime 2428787 :=
  certified_prime (a:=2) (f:=[(2, 1), (1214393, 1)]) (.cons p2 (.cons p1214393 .nil)) (by decide +kernel)
private theorem p4464110507 : Nat.Prime 4464110507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (919, 1), (2428787, 1)]) (.cons p2 (.cons p919 (.cons p2428787 .nil))) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p3016291 : Nat.Prime 3016291 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (3467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p3467 .nil))))) (by decide +kernel)
private theorem p4464110681 : Nat.Prime 4464110681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (3016291, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p3016291 .nil)))) (by decide +kernel)
private theorem row16702 : Covered 16702 16703 :=
  one (certified_pair (j:=16702) (d:=87) p4464110507 p4464110681 (by decide +kernel))
private theorem p7927 : Nat.Prime 7927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p63780643 : Nat.Prime 63780643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (149, 1), (7927, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p7927 .nil)))) (by decide +kernel)
private theorem p4464645011 : Nat.Prime 4464645011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (63780643, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p63780643 .nil)))) (by decide +kernel)
private theorem p4464645233 : Nat.Prime 4464645233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (67, 1), (109, 1), (2011, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p109 (.cons p2011 .nil))))) (by decide +kernel)
private theorem row16703 : Covered 16703 16704 :=
  one (certified_pair (j:=16703) (d:=111) p4464645011 p4464645233 (by decide +kernel))
private theorem p433681 : Nat.Prime 433681 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p139 .nil))))) (by decide +kernel)
private theorem p4465179577 : Nat.Prime 4465179577 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (13, 1), (433681, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p433681 .nil))))) (by decide +kernel)
private theorem p722521 : Nat.Prime 722521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 4), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p744196631 : Nat.Prime 744196631 :=
  certified_prime (a:=34) (f:=[(2, 1), (5, 1), (103, 1), (722521, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p722521 .nil)))) (by decide +kernel)
private theorem p4465179787 : Nat.Prime 4465179787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (744196631, 1)]) (.cons p2 (.cons p3 (.cons p744196631 .nil))) (by decide +kernel)
private theorem row16704 : Covered 16704 16705 :=
  one (certified_pair (j:=16704) (d:=105) p4465179577 p4465179787 (by decide +kernel))
private theorem p401593 : Nat.Prime 401593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p577 .nil)))) (by decide +kernel)
private theorem p223285709 : Nat.Prime 223285709 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (401593, 1)]) (.cons p2 (.cons p139 (.cons p401593 .nil))) (by decide +kernel)
private theorem p4465714181 : Nat.Prime 4465714181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (223285709, 1)]) (.cons p2 (.cons p5 (.cons p223285709 .nil))) (by decide +kernel)
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p10343 : Nat.Prime 10343 :=
  certified_prime (a:=5) (f:=[(2, 1), (5171, 1)]) (.cons p2 (.cons p5171 .nil)) (by decide +kernel)
private theorem p4465714367 : Nat.Prime 4465714367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (3659, 1), (10343, 1)]) (.cons p2 (.cons p59 (.cons p3659 (.cons p10343 .nil)))) (by decide +kernel)
private theorem row16705 : Covered 16705 16706 :=
  one (certified_pair (j:=16705) (d:=93) p4465714181 p4465714367 (by decide +kernel))
private theorem p446893 : Nat.Prime 446893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (167, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p223 .nil)))) (by decide +kernel)
private theorem p4466248643 : Nat.Prime 4466248643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (263, 1), (446893, 1)]) (.cons p2 (.cons p19 (.cons p263 (.cons p446893 .nil)))) (by decide +kernel)
private theorem p16451 : Nat.Prime 16451 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p69785143 : Nat.Prime 69785143 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (101, 1), (16451, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p16451 .nil))))) (by decide +kernel)
private theorem p4466249153 : Nat.Prime 4466249153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (69785143, 1)]) (.cons p2 (.cons p69785143 .nil)) (by decide +kernel)
private theorem row16706 : Covered 16706 16707 :=
  one (certified_pair (j:=16706) (d:=255) p4466248643 p4466249153 (by decide +kernel))
private theorem p4466783071 : Nat.Prime 4466783071 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (97, 1), (139, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p139 (.cons p409 .nil)))))) (by decide +kernel)
private theorem p44119 : Nat.Prime 44119 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4466784037 : Nat.Prime 4466784037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (59, 1), (44119, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p59 (.cons p44119 .nil)))))) (by decide +kernel)
private theorem row16707 : Covered 16707 16708 :=
  one (certified_pair (j:=16707) (d:=483) p4466783071 p4466784037 (by decide +kernel))
private theorem p5563 : Nat.Prime 5563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p667561 : Nat.Prime 667561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (5563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5563 .nil)))) (by decide +kernel)
private theorem p319094159 : Nat.Prime 319094159 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1), (667561, 1)]) (.cons p2 (.cons p239 (.cons p667561 .nil))) (by decide +kernel)
private theorem p4467318227 : Nat.Prime 4467318227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (319094159, 1)]) (.cons p2 (.cons p7 (.cons p319094159 .nil))) (by decide +kernel)
private theorem p9739 : Nat.Prime 9739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p28669 : Nat.Prime 28669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (2389, 1)]) (.cons p2 (.cons p3 (.cons p2389 .nil))) (by decide +kernel)
private theorem p4467318257 : Nat.Prime 4467318257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (9739, 1), (28669, 1)]) (.cons p2 (.cons p9739 (.cons p28669 .nil))) (by decide +kernel)
private theorem row16708 : Covered 16708 16709 :=
  one (certified_pair (j:=16708) (d:=15) p4467318227 p4467318257 (by decide +kernel))
private theorem p4467852173 : Nat.Prime 4467852173 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (29, 1), (59, 1), (179, 1), (521, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p59 (.cons p179 (.cons p521 .nil)))))) (by decide +kernel)
private theorem p8293 : Nat.Prime 8293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p4467853751 : Nat.Prime 4467853751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 4), (431, 1), (8293, 1)]) (.cons p2 (.cons p5 (.cons p431 (.cons p8293 .nil)))) (by decide +kernel)
private theorem row16709 : Covered 16709 16710 :=
  one (certified_pair (j:=16709) (d:=789) p4467852173 p4467853751 (by decide +kernel))
private theorem p19751 : Nat.Prime 19751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p4468387237 : Nat.Prime 4468387237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (1109, 1), (19751, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1109 (.cons p19751 .nil))))) (by decide +kernel)
private theorem p49369 : Nat.Prime 49369 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4468388191 : Nat.Prime 4468388191 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (431, 1), (49369, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p431 (.cons p49369 .nil)))))) (by decide +kernel)
private theorem row16710 : Covered 16710 16711 :=
  one (certified_pair (j:=16710) (d:=477) p4468387237 p4468388191 (by decide +kernel))
private theorem p4468921637 : Nat.Prime 4468921637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (307, 1), (1531, 1), (2377, 1)]) (.cons p2 (.cons p307 (.cons p1531 (.cons p2377 .nil)))) (by decide +kernel)
private theorem p4468923359 : Nat.Prime 4468923359 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (31, 1), (89, 1), (487, 1), (1663, 1)]) (.cons p2 (.cons p31 (.cons p89 (.cons p487 (.cons p1663 .nil))))) (by decide +kernel)
private theorem row16711 : Covered 16711 16712 :=
  one (certified_pair (j:=16711) (d:=861) p4468921637 p4468923359 (by decide +kernel))
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p171902201 : Nat.Prime 171902201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (197, 1), (4363, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p4363 .nil)))) (by decide +kernel)
private theorem p4469457227 : Nat.Prime 4469457227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (171902201, 1)]) (.cons p2 (.cons p13 (.cons p171902201 .nil))) (by decide +kernel)
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p294043 : Nat.Prime 294043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (7001, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7001 .nil)))) (by decide +kernel)
private theorem p1176173 : Nat.Prime 1176173 :=
  certified_prime (a:=2) (f:=[(2, 2), (294043, 1)]) (.cons p2 (.cons p294043 .nil)) (by decide +kernel)
private theorem p4469457401 : Nat.Prime 4469457401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (19, 1), (1176173, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1176173 .nil)))) (by decide +kernel)
private theorem row16712 : Covered 16712 16713 :=
  one (certified_pair (j:=16712) (d:=87) p4469457227 p4469457401 (by decide +kernel))
private theorem p18624967 : Nat.Prime 18624967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (557, 1), (5573, 1)]) (.cons p2 (.cons p3 (.cons p557 (.cons p5573 .nil)))) (by decide +kernel)
private theorem p4469992081 : Nat.Prime 4469992081 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (18624967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18624967 .nil)))) (by decide +kernel)
private theorem p41388817 : Nat.Prime 41388817 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (199, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p199 (.cons p619 .nil))))) (by decide +kernel)
private theorem p744998707 : Nat.Prime 744998707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (41388817, 1)]) (.cons p2 (.cons p3 (.cons p41388817 .nil))) (by decide +kernel)
private theorem p4469992243 : Nat.Prime 4469992243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (744998707, 1)]) (.cons p2 (.cons p3 (.cons p744998707 .nil))) (by decide +kernel)
private theorem row16713 : Covered 16713 16714 :=
  one (certified_pair (j:=16713) (d:=81) p4469992081 p4469992243 (by decide +kernel))
private theorem p106441 : Nat.Prime 106441 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p887 .nil)))) (by decide +kernel)
private theorem p1064411 : Nat.Prime 1064411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (106441, 1)]) (.cons p2 (.cons p5 (.cons p106441 .nil))) (by decide +kernel)
private theorem p223526311 : Nat.Prime 223526311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1064411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1064411 .nil))))) (by decide +kernel)
private theorem p2235263111 : Nat.Prime 2235263111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (223526311, 1)]) (.cons p2 (.cons p5 (.cons p223526311 .nil))) (by decide +kernel)
private theorem p4470526223 : Nat.Prime 4470526223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2235263111, 1)]) (.cons p2 (.cons p2235263111 .nil)) (by decide +kernel)
private theorem p38321 : Nat.Prime 38321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p479 .nil))) (by decide +kernel)
private theorem p4470527861 : Nat.Prime 4470527861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (307, 1), (38321, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p307 (.cons p38321 .nil))))) (by decide +kernel)
private theorem row16714 : Covered 16714 16715 :=
  one (certified_pair (j:=16714) (d:=819) p4470526223 p4470527861 (by decide +kernel))
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p81553 : Nat.Prime 81553 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p1699 .nil))) (by decide +kernel)
private theorem p101615039 : Nat.Prime 101615039 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (89, 1), (81553, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p81553 .nil)))) (by decide +kernel)
private theorem p4471061717 : Nat.Prime 4471061717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (101615039, 1)]) (.cons p2 (.cons p11 (.cons p101615039 .nil))) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p63872317 : Nat.Prime 63872317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (701, 1), (2531, 1)]) (.cons p2 (.cons p3 (.cons p701 (.cons p2531 .nil)))) (by decide +kernel)
private theorem p4471062191 : Nat.Prime 4471062191 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (63872317, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p63872317 .nil)))) (by decide +kernel)
private theorem row16715 : Covered 16715 16716 :=
  one (certified_pair (j:=16715) (d:=237) p4471061717 p4471062191 (by decide +kernel))
private theorem p10071163 : Nat.Prime 10071163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (421, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p443 .nil)))) (by decide +kernel)
private theorem p4471596373 : Nat.Prime 4471596373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (10071163, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p10071163 .nil)))) (by decide +kernel)
private theorem p8872217 : Nat.Prime 8872217 :=
  certified_prime (a:=3) (f:=[(2, 3), (199, 1), (5573, 1)]) (.cons p2 (.cons p199 (.cons p5573 .nil))) (by decide +kernel)
private theorem p124211039 : Nat.Prime 124211039 :=
  certified_prime (a:=17) (f:=[(2, 1), (7, 1), (8872217, 1)]) (.cons p2 (.cons p7 (.cons p8872217 .nil))) (by decide +kernel)
private theorem p248422079 : Nat.Prime 248422079 :=
  certified_prime (a:=11) (f:=[(2, 1), (124211039, 1)]) (.cons p2 (.cons p124211039 .nil)) (by decide +kernel)
private theorem p4471597423 : Nat.Prime 4471597423 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (248422079, 1)]) (.cons p2 (.cons p3 (.cons p248422079 .nil))) (by decide +kernel)
private theorem row16716 : Covered 16716 16717 :=
  one (certified_pair (j:=16716) (d:=525) p4471596373 p4471597423 (by decide +kernel))
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1214593 : Nat.Prime 1214593 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p3163 .nil))) (by decide +kernel)
private theorem p4472131427 : Nat.Prime 4472131427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (263, 1), (1214593, 1)]) (.cons p2 (.cons p7 (.cons p263 (.cons p1214593 .nil)))) (by decide +kernel)
private theorem p7069 : Nat.Prime 7069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p27950827 : Nat.Prime 27950827 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (659, 1), (7069, 1)]) (.cons p2 (.cons p3 (.cons p659 (.cons p7069 .nil)))) (by decide +kernel)
private theorem p4472132321 : Nat.Prime 4472132321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (27950827, 1)]) (.cons p2 (.cons p5 (.cons p27950827 .nil))) (by decide +kernel)
private theorem row16717 : Covered 16717 16718 :=
  one (certified_pair (j:=16717) (d:=447) p4472131427 p4472132321 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p14591 : Nat.Prime 14591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1459, 1)]) (.cons p2 (.cons p5 (.cons p1459 .nil))) (by decide +kernel)
private theorem p38317 : Nat.Prime 38317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4472666777 : Nat.Prime 4472666777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (14591, 1), (38317, 1)]) (.cons p2 (.cons p14591 (.cons p38317 .nil))) (by decide +kernel)
private theorem p21341 : Nat.Prime 21341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p42683 : Nat.Prime 42683 :=
  certified_prime (a:=2) (f:=[(2, 1), (21341, 1)]) (.cons p2 (.cons p21341 .nil)) (by decide +kernel)
private theorem p5719523 : Nat.Prime 5719523 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (42683, 1)]) (.cons p2 (.cons p67 (.cons p42683 .nil))) (by decide +kernel)
private theorem p4472666987 : Nat.Prime 4472666987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (23, 1), (5719523, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p5719523 .nil)))) (by decide +kernel)
private theorem row16718 : Covered 16718 16719 :=
  one (certified_pair (j:=16718) (d:=105) p4472666777 p4472666987 (by decide +kernel))
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p59141 : Nat.Prime 59141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (2957, 1)]) (.cons p2 (.cons p5 (.cons p2957 .nil))) (by decide +kernel)
private theorem p354847 : Nat.Prime 354847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59141, 1)]) (.cons p2 (.cons p3 (.cons p59141 .nil))) (by decide +kernel)
private theorem p4473201283 : Nat.Prime 4473201283 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (191, 1), (354847, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p191 (.cons p354847 .nil))))) (by decide +kernel)
private theorem p4473202561 : Nat.Prime 4473202561 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 7), (3, 1), (5, 1), (1483, 1), (1571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1483 (.cons p1571 .nil))))) (by decide +kernel)
private theorem row16719 : Covered 16719 16720 :=
  one (certified_pair (j:=16719) (d:=639) p4473201283 p4473202561 (by decide +kernel))
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p223129 : Nat.Prime 223129 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 3), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p4473736451 : Nat.Prime 4473736451 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 2), (401, 1), (223129, 1)]) (.cons p2 (.cons p5 (.cons p401 (.cons p223129 .nil)))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p47911 : Nat.Prime 47911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p4473737537 : Nat.Prime 4473737537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (1459, 1), (47911, 1)]) (.cons p2 (.cons p1459 (.cons p47911 .nil))) (by decide +kernel)
private theorem row16720 : Covered 16720 16721 :=
  one (certified_pair (j:=16720) (d:=543) p4473736451 p4473737537 (by decide +kernel))
private theorem p94219 : Nat.Prime 94219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p383 .nil)))) (by decide +kernel)
private theorem p69910499 : Nat.Prime 69910499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (94219, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p94219 .nil)))) (by decide +kernel)
private theorem p139820999 : Nat.Prime 139820999 :=
  certified_prime (a:=13) (f:=[(2, 1), (69910499, 1)]) (.cons p2 (.cons p69910499 .nil)) (by decide +kernel)
private theorem p4474271969 : Nat.Prime 4474271969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (139820999, 1)]) (.cons p2 (.cons p139820999 .nil)) (by decide +kernel)
private theorem p889871 : Nat.Prime 889871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (53, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p53 (.cons p73 .nil))))) (by decide +kernel)
private theorem p5339227 : Nat.Prime 5339227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (889871, 1)]) (.cons p2 (.cons p3 (.cons p889871 .nil))) (by decide +kernel)
private theorem p4474272227 : Nat.Prime 4474272227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (419, 1), (5339227, 1)]) (.cons p2 (.cons p419 (.cons p5339227 .nil))) (by decide +kernel)
private theorem row16721 : Covered 16721 16722 :=
  one (certified_pair (j:=16721) (d:=129) p4474271969 p4474272227 (by decide +kernel))
private theorem p79273 : Nat.Prime 79273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p951277 : Nat.Prime 951277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79273, 1)]) (.cons p2 (.cons p3 (.cons p79273 .nil))) (by decide +kernel)
private theorem p26635757 : Nat.Prime 26635757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (951277, 1)]) (.cons p2 (.cons p7 (.cons p951277 .nil))) (by decide +kernel)
private theorem p4474807177 : Nat.Prime 4474807177 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (26635757, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p26635757 .nil)))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4474807291 : Nat.Prime 4474807291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (73, 1), (193, 1), (3529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p193 (.cons p3529 .nil)))))) (by decide +kernel)
private theorem row16722 : Covered 16722 16723 :=
  one (certified_pair (j:=16722) (d:=57) p4474807177 p4474807291 (by decide +kernel))
private theorem p214439 : Nat.Prime 214439 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 2), (53, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4475341931 : Nat.Prime 4475341931 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (2087, 1), (214439, 1)]) (.cons p2 (.cons p5 (.cons p2087 (.cons p214439 .nil)))) (by decide +kernel)
private theorem p4475342873 : Nat.Prime 4475342873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (11, 1), (13, 1), (29, 1), (2753, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p29 (.cons p2753 .nil)))))) (by decide +kernel)
private theorem row16723 : Covered 16723 16724 :=
  one (certified_pair (j:=16723) (d:=471) p4475341931 p4475342873 (by decide +kernel))
private theorem p724721 : Nat.Prime 724721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (9059, 1)]) (.cons p2 (.cons p5 (.cons p9059 .nil))) (by decide +kernel)
private theorem p4475876897 : Nat.Prime 4475876897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (193, 1), (724721, 1)]) (.cons p2 (.cons p193 (.cons p724721 .nil))) (by decide +kernel)
private theorem p6640769 : Nat.Prime 6640769 :=
  certified_prime (a:=3) (f:=[(2, 7), (29, 1), (1789, 1)]) (.cons p2 (.cons p29 (.cons p1789 .nil))) (by decide +kernel)
private theorem p4475878307 : Nat.Prime 4475878307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (337, 1), (6640769, 1)]) (.cons p2 (.cons p337 (.cons p6640769 .nil))) (by decide +kernel)
private theorem row16724 : Covered 16724 16725 :=
  one (certified_pair (j:=16724) (d:=705) p4475876897 p4475878307 (by decide +kernel))
private theorem p22901 : Nat.Prime 22901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (229, 1)]) (.cons p2 (.cons p5 (.cons p229 .nil))) (by decide +kernel)
private theorem p4476412669 : Nat.Prime 4476412669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (179, 1), (22901, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p179 (.cons p22901 .nil)))))) (by decide +kernel)
private theorem p378523 : Nat.Prime 378523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1237 .nil)))) (by decide +kernel)
private theorem p4476412999 : Nat.Prime 4476412999 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (73, 1), (378523, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p378523 .nil)))) (by decide +kernel)
private theorem row16725 : Covered 16725 16726 :=
  one (certified_pair (j:=16725) (d:=165) p4476412669 p4476412999 (by decide +kernel))
private theorem p117814409 : Nat.Prime 117814409 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (73, 1), (3011, 1)]) (.cons p2 (.cons p67 (.cons p73 (.cons p3011 .nil)))) (by decide +kernel)
private theorem p4476947543 : Nat.Prime 4476947543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (117814409, 1)]) (.cons p2 (.cons p19 (.cons p117814409 .nil))) (by decide +kernel)
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p3179651 : Nat.Prime 3179651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (19, 1), (3347, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p3347 .nil)))) (by decide +kernel)
private theorem p101748833 : Nat.Prime 101748833 :=
  certified_prime (a:=3) (f:=[(2, 5), (3179651, 1)]) (.cons p2 (.cons p3179651 .nil)) (by decide +kernel)
private theorem p4476948653 : Nat.Prime 4476948653 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (101748833, 1)]) (.cons p2 (.cons p11 (.cons p101748833 .nil))) (by decide +kernel)
private theorem row16726 : Covered 16726 16727 :=
  one (certified_pair (j:=16726) (d:=555) p4476947543 p4476948653 (by decide +kernel))
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p287867 : Nat.Prime 287867 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (4643, 1)]) (.cons p2 (.cons p31 (.cons p4643 .nil))) (by decide +kernel)
private theorem p4477483319 : Nat.Prime 4477483319 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (101, 1), (287867, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p101 (.cons p287867 .nil))))) (by decide +kernel)
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p29339 : Nat.Prime 29339 :=
  certified_prime (a:=2) (f:=[(2, 1), (14669, 1)]) (.cons p2 (.cons p14669 .nil)) (by decide +kernel)
private theorem p38153 : Nat.Prime 38153 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p4477483469 : Nat.Prime 4477483469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29339, 1), (38153, 1)]) (.cons p2 (.cons p29339 (.cons p38153 .nil))) (by decide +kernel)
private theorem row16727 : Covered 16727 16728 :=
  one (certified_pair (j:=16727) (d:=75) p4477483319 p4477483469 (by decide +kernel))
private theorem p870871 : Nat.Prime 870871 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p29 .nil))))))) (by decide +kernel)
private theorem p4478018683 : Nat.Prime 4478018683 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (857, 1), (870871, 1)]) (.cons p2 (.cons p3 (.cons p857 (.cons p870871 .nil)))) (by decide +kernel)
private theorem p8093 : Nat.Prime 8093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p4478018761 : Nat.Prime 4478018761 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (29, 1), (53, 1), (8093, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p53 (.cons p8093 .nil)))))) (by decide +kernel)
private theorem row16728 : Covered 16728 16729 :=
  one (certified_pair (j:=16728) (d:=39) p4478018683 p4478018761 (by decide +kernel))
private theorem p31989667 : Nat.Prime 31989667 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2243, 1), (2377, 1)]) (.cons p2 (.cons p3 (.cons p2243 (.cons p2377 .nil)))) (by decide +kernel)
private theorem p2239276691 : Nat.Prime 2239276691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (31989667, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31989667 .nil)))) (by decide +kernel)
private theorem p4478553383 : Nat.Prime 4478553383 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2239276691, 1)]) (.cons p2 (.cons p2239276691 .nil)) (by decide +kernel)
private theorem p31989677 : Nat.Prime 31989677 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (131, 1), (1489, 1)]) (.cons p2 (.cons p41 (.cons p131 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p4478554781 : Nat.Prime 4478554781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (31989677, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31989677 .nil)))) (by decide +kernel)
private theorem row16729 : Covered 16729 16730 :=
  one (certified_pair (j:=16729) (d:=699) p4478553383 p4478554781 (by decide +kernel))
private theorem p4064509 : Nat.Prime 4064509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (127, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 .nil)))) (by decide +kernel)
private theorem p4479088919 : Nat.Prime 4479088919 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (19, 1), (29, 1), (4064509, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p4064509 .nil)))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4479090029 : Nat.Prime 4479090029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (2741, 1), (3433, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p2741 (.cons p3433 .nil))))) (by decide +kernel)
private theorem row16730 : Covered 16730 16731 :=
  one (certified_pair (j:=16730) (d:=555) p4479088919 p4479090029 (by decide +kernel))
private theorem p357569 : Nat.Prime 357569 :=
  certified_prime (a:=3) (f:=[(2, 6), (37, 1), (151, 1)]) (.cons p2 (.cons p37 (.cons p151 .nil))) (by decide +kernel)
private theorem p746604073 : Nat.Prime 746604073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (29, 1), (357569, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p357569 .nil)))) (by decide +kernel)
private theorem p4479624439 : Nat.Prime 4479624439 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (746604073, 1)]) (.cons p2 (.cons p3 (.cons p746604073 .nil))) (by decide +kernel)
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p1166569 : Nat.Prime 1166569 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (3739, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3739 .nil)))) (by decide +kernel)
private theorem p11665691 : Nat.Prime 11665691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1166569, 1)]) (.cons p2 (.cons p5 (.cons p1166569 .nil))) (by decide +kernel)
private theorem p373302113 : Nat.Prime 373302113 :=
  certified_prime (a:=3) (f:=[(2, 5), (11665691, 1)]) (.cons p2 (.cons p11665691 .nil)) (by decide +kernel)
private theorem p4479625357 : Nat.Prime 4479625357 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (373302113, 1)]) (.cons p2 (.cons p3 (.cons p373302113 .nil))) (by decide +kernel)
private theorem row16731 : Covered 16731 16732 :=
  one (certified_pair (j:=16731) (d:=459) p4479624439 p4479625357 (by decide +kernel))
private theorem p4647469 : Nat.Prime 4647469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (61, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p907 .nil))))) (by decide +kernel)
private theorem p4480160117 : Nat.Prime 4480160117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (241, 1), (4647469, 1)]) (.cons p2 (.cons p241 (.cons p4647469 .nil))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p262151 : Nat.Prime 262151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (7, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p107 .nil)))) (by decide +kernel)
private theorem p4480160591 : Nat.Prime 4480160591 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (1709, 1), (262151, 1)]) (.cons p2 (.cons p5 (.cons p1709 (.cons p262151 .nil)))) (by decide +kernel)
private theorem row16732 : Covered 16732 16733 :=
  one (certified_pair (j:=16732) (d:=237) p4480160117 p4480160591 (by decide +kernel))
private theorem p2025631 : Nat.Prime 2025631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (71, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p317 .nil))))) (by decide +kernel)
private theorem p4480695773 : Nat.Prime 4480695773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (2025631, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p2025631 .nil)))) (by decide +kernel)
private theorem p448069591 : Nat.Prime 448069591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (19, 2), (4597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p4597 .nil))))) (by decide +kernel)
private theorem p4480695911 : Nat.Prime 4480695911 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (448069591, 1)]) (.cons p2 (.cons p5 (.cons p448069591 .nil))) (by decide +kernel)
private theorem row16733 : Covered 16733 16734 :=
  one (certified_pair (j:=16733) (d:=69) p4480695773 p4480695911 (by decide +kernel))
private theorem p46309 : Nat.Prime 46309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p227 .nil)))) (by decide +kernel)
private theorem p2963777 : Nat.Prime 2963777 :=
  certified_prime (a:=3) (f:=[(2, 6), (46309, 1)]) (.cons p2 (.cons p46309 .nil)) (by decide +kernel)
private theorem p106695973 : Nat.Prime 106695973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (2963777, 1)]) (.cons p2 (.cons p3 (.cons p2963777 .nil))) (by decide +kernel)
private theorem p4481230867 : Nat.Prime 4481230867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (106695973, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p106695973 .nil)))) (by decide +kernel)
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p93358997 : Nat.Prime 93358997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3847, 1), (6067, 1)]) (.cons p2 (.cons p3847 (.cons p6067 .nil))) (by decide +kernel)
private theorem p4481231857 : Nat.Prime 4481231857 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 1), (93358997, 1)]) (.cons p2 (.cons p3 (.cons p93358997 .nil))) (by decide +kernel)
private theorem row16734 : Covered 16734 16735 :=
  one (certified_pair (j:=16734) (d:=495) p4481230867 p4481231857 (by decide +kernel))
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p35993 : Nat.Prime 35993 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (409, 1)]) (.cons p2 (.cons p11 (.cons p409 .nil))) (by decide +kernel)
private theorem p71987 : Nat.Prime 71987 :=
  certified_prime (a:=2) (f:=[(2, 1), (35993, 1)]) (.cons p2 (.cons p35993 .nil)) (by decide +kernel)
private theorem p4481766647 : Nat.Prime 4481766647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (4447, 1), (71987, 1)]) (.cons p2 (.cons p7 (.cons p4447 (.cons p71987 .nil)))) (by decide +kernel)
private theorem p20371669 : Nat.Prime 20371669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1193, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1193 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p4481767181 : Nat.Prime 4481767181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (20371669, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p20371669 .nil)))) (by decide +kernel)
private theorem row16735 : Covered 16735 16736 :=
  one (certified_pair (j:=16735) (d:=267) p4481766647 p4481767181 (by decide +kernel))
private theorem p52697 : Nat.Prime 52697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (941, 1)]) (.cons p2 (.cons p7 (.cons p941 .nil))) (by decide +kernel)
private theorem p4482301427 : Nat.Prime 4482301427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 1), (599, 1), (52697, 1)]) (.cons p2 (.cons p71 (.cons p599 (.cons p52697 .nil)))) (by decide +kernel)
private theorem p43319 : Nat.Prime 43319 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 2), (179, 1)]) (.cons p2 (.cons p11 (.cons p179 .nil))) (by decide +kernel)
private theorem p4482303569 : Nat.Prime 4482303569 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (29, 1), (223, 1), (43319, 1)]) (.cons p2 (.cons p29 (.cons p223 (.cons p43319 .nil)))) (by decide +kernel)
private theorem row16736 : Covered 16736 16737 :=
  one (certified_pair (j:=16736) (d:=1071) p4482301427 p4482303569 (by decide +kernel))
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p4482837811 : Nat.Prime 4482837811 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (277, 1), (5449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p277 (.cons p5449 .nil)))))) (by decide +kernel)
private theorem p702199 : Nat.Prime 702199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (5573, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5573 .nil)))) (by decide +kernel)
private theorem p4482838417 : Nat.Prime 4482838417 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (702199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p702199 .nil))))) (by decide +kernel)
private theorem row16737 : Covered 16737 16738 :=
  one (certified_pair (j:=16737) (d:=303) p4482837811 p4482838417 (by decide +kernel))
private theorem p3919033 : Nat.Prime 3919033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (53, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p79 .nil))))) (by decide +kernel)
private theorem p4483373753 : Nat.Prime 4483373753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (3919033, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p3919033 .nil)))) (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p87583 : Nat.Prime 87583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p4483373771 : Nat.Prime 4483373771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (5119, 1), (87583, 1)]) (.cons p2 (.cons p5 (.cons p5119 (.cons p87583 .nil)))) (by decide +kernel)
private theorem row16738 : Covered 16738 16739 :=
  one (certified_pair (j:=16738) (d:=9) p4483373753 p4483373771 (by decide +kernel))
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p4483908683 : Nat.Prime 4483908683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (103, 1), (587, 1), (3371, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p587 (.cons p3371 .nil))))) (by decide +kernel)
private theorem p4483910201 : Nat.Prime 4483910201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (11, 1), (491, 1), (593, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p491 (.cons p593 .nil)))))) (by decide +kernel)
private theorem row16739 : Covered 16739 16740 :=
  one (certified_pair (j:=16739) (d:=759) p4483908683 p4483910201 (by decide +kernel))
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p15881 : Nat.Prime 15881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p397 .nil))) (by decide +kernel)
private theorem p4484445019 : Nat.Prime 4484445019 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (2477, 1), (15881, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2477 (.cons p15881 .nil))))) (by decide +kernel)
private theorem p5050051 : Nat.Prime 5050051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (131, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p257 .nil))))) (by decide +kernel)
private theorem p4484445289 : Nat.Prime 4484445289 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (37, 1), (5050051, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p5050051 .nil)))) (by decide +kernel)
private theorem row16740 : Covered 16740 16741 :=
  one (certified_pair (j:=16740) (d:=135) p4484445019 p4484445289 (by decide +kernel))
private theorem p116113 : Nat.Prime 116113 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (41, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p59 .nil)))) (by decide +kernel)
private theorem p4484980739 : Nat.Prime 4484980739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (89, 1), (116113, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p89 (.cons p116113 .nil))))) (by decide +kernel)
private theorem p4484981057 : Nat.Prime 4484981057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (137, 1), (149, 1), (3433, 1)]) (.cons p2 (.cons p137 (.cons p149 (.cons p3433 .nil)))) (by decide +kernel)
private theorem row16741 : Covered 16741 16742 :=
  one (certified_pair (j:=16741) (d:=159) p4484980739 p4484981057 (by decide +kernel))
private theorem p59019953 : Nat.Prime 59019953 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (79, 1), (881, 1)]) (.cons p2 (.cons p53 (.cons p79 (.cons p881 .nil)))) (by decide +kernel)
private theorem p118039907 : Nat.Prime 118039907 :=
  certified_prime (a:=2) (f:=[(2, 1), (59019953, 1)]) (.cons p2 (.cons p59019953 .nil)) (by decide +kernel)
private theorem p4485516467 : Nat.Prime 4485516467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (118039907, 1)]) (.cons p2 (.cons p19 (.cons p118039907 .nil))) (by decide +kernel)
private theorem p331769 : Nat.Prime 331769 :=
  certified_prime (a:=3) (f:=[(2, 3), (113, 1), (367, 1)]) (.cons p2 (.cons p113 (.cons p367 .nil))) (by decide +kernel)
private theorem p4485516881 : Nat.Prime 4485516881 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (13, 2), (331769, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p331769 .nil)))) (by decide +kernel)
private theorem row16742 : Covered 16742 16743 :=
  one (certified_pair (j:=16742) (d:=207) p4485516467 p4485516881 (by decide +kernel))
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p810049 : Nat.Prime 810049 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (4219, 1)]) (.cons p2 (.cons p3 (.cons p4219 .nil))) (by decide +kernel)
private theorem p4486051363 : Nat.Prime 4486051363 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (3, 1), (13, 1), (71, 1), (810049, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 (.cons p810049 .nil))))) (by decide +kernel)
private theorem p89009 : Nat.Prime 89009 :=
  certified_prime (a:=3) (f:=[(2, 4), (5563, 1)]) (.cons p2 (.cons p5563 .nil)) (by decide +kernel)
private theorem p4486053601 : Nat.Prime 4486053601 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 5), (3, 2), (5, 2), (7, 1), (89009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89009 .nil))))) (by decide +kernel)
private theorem row16743 : Covered 16743 16744 :=
  one (certified_pair (j:=16743) (d:=1119) p4486051363 p4486053601 (by decide +kernel))
private theorem p4486587737 : Nat.Prime 4486587737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (37, 1), (661, 1), (997, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p661 (.cons p997 .nil))))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p30730061 : Nat.Prime 30730061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (719, 1), (2137, 1)]) (.cons p2 (.cons p5 (.cons p719 (.cons p2137 .nil)))) (by decide +kernel)
private theorem p4486588907 : Nat.Prime 4486588907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (73, 1), (30730061, 1)]) (.cons p2 (.cons p73 (.cons p30730061 .nil))) (by decide +kernel)
private theorem row16744 : Covered 16744 16745 :=
  one (certified_pair (j:=16744) (d:=585) p4486587737 p4486588907 (by decide +kernel))
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p19001 : Nat.Prime 19001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p320508869 : Nat.Prime 320508869 :=
  certified_prime (a:=2) (f:=[(2, 2), (4217, 1), (19001, 1)]) (.cons p2 (.cons p4217 (.cons p19001 .nil))) (by decide +kernel)
private theorem p4487124167 : Nat.Prime 4487124167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (320508869, 1)]) (.cons p2 (.cons p7 (.cons p320508869 .nil))) (by decide +kernel)
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p224356211 : Nat.Prime 224356211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (353, 1), (4889, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p353 (.cons p4889 .nil))))) (by decide +kernel)
private theorem p4487124221 : Nat.Prime 4487124221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (224356211, 1)]) (.cons p2 (.cons p5 (.cons p224356211 .nil))) (by decide +kernel)
private theorem row16745 : Covered 16745 16746 :=
  one (certified_pair (j:=16745) (d:=27) p4487124167 p4487124221 (by decide +kernel))
private theorem p284173 : Nat.Prime 284173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p199 .nil))))) (by decide +kernel)
private theorem p106849049 : Nat.Prime 106849049 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (284173, 1)]) (.cons p2 (.cons p47 (.cons p284173 .nil))) (by decide +kernel)
private theorem p4487660059 : Nat.Prime 4487660059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (106849049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p106849049 .nil)))) (by decide +kernel)
private theorem p21193 : Nat.Prime 21193 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p4487660137 : Nat.Prime 4487660137 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 3), (3, 2), (17, 1), (173, 1), (21193, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p173 (.cons p21193 .nil))))) (by decide +kernel)
private theorem row16746 : Covered 16746 16747 :=
  one (certified_pair (j:=16746) (d:=39) p4487660059 p4487660137 (by decide +kernel))
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p42859 : Nat.Prime 42859 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (2381, 1)]) (.cons p2 (.cons p3 (.cons p2381 .nil))) (by decide +kernel)
private theorem p3000131 : Nat.Prime 3000131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (42859, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p42859 .nil)))) (by decide +kernel)
private theorem p4488195977 : Nat.Prime 4488195977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (3000131, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p3000131 .nil)))) (by decide +kernel)
private theorem p185309 : Nat.Prime 185309 :=
  certified_prime (a:=2) (f:=[(2, 2), (46327, 1)]) (.cons p2 (.cons p46327 .nil)) (by decide +kernel)
private theorem p370619 : Nat.Prime 370619 :=
  certified_prime (a:=2) (f:=[(2, 1), (185309, 1)]) (.cons p2 (.cons p185309 .nil)) (by decide +kernel)
private theorem p4488196091 : Nat.Prime 4488196091 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (173, 1), (370619, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p173 (.cons p370619 .nil))))) (by decide +kernel)
private theorem row16747 : Covered 16747 16748 :=
  one (certified_pair (j:=16747) (d:=57) p4488195977 p4488196091 (by decide +kernel))
private theorem p59062261 : Nat.Prime 59062261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (103, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p103 (.cons p503 .nil)))))) (by decide +kernel)
private theorem p4488731837 : Nat.Prime 4488731837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (59062261, 1)]) (.cons p2 (.cons p19 (.cons p59062261 .nil))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p2244366083 : Nat.Prime 2244366083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 2), (179, 1), (1693, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p179 (.cons p1693 .nil))))) (by decide +kernel)
private theorem p4488732167 : Nat.Prime 4488732167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2244366083, 1)]) (.cons p2 (.cons p2244366083 .nil)) (by decide +kernel)
private theorem row16748 : Covered 16748 16749 :=
  one (certified_pair (j:=16748) (d:=165) p4488731837 p4488732167 (by decide +kernel))
private theorem p10688731 : Nat.Prime 10688731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (27407, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p27407 .nil))))) (by decide +kernel)
private theorem p4489267021 : Nat.Prime 4489267021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (10688731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p10688731 .nil))))) (by decide +kernel)
private theorem p13033 : Nat.Prime 13033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p4489268983 : Nat.Prime 4489268983 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (307, 1), (13033, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p307 (.cons p13033 .nil)))))) (by decide +kernel)
private theorem row16749 : Covered 16749 16750 :=
  one (certified_pair (j:=16749) (d:=981) p4489267021 p4489268983 (by decide +kernel))
private theorem p333071 : Nat.Prime 333071 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (1753, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1753 .nil)))) (by decide +kernel)
private theorem p666143 : Nat.Prime 666143 :=
  certified_prime (a:=5) (f:=[(2, 1), (333071, 1)]) (.cons p2 (.cons p333071 .nil)) (by decide +kernel)
private theorem p4489803821 : Nat.Prime 4489803821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (337, 1), (666143, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p666143 .nil)))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p2244902123 : Nat.Prime 2244902123 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (1109, 1), (2053, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p1109 (.cons p2053 .nil))))) (by decide +kernel)
private theorem p4489804247 : Nat.Prime 4489804247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2244902123, 1)]) (.cons p2 (.cons p2244902123 .nil)) (by decide +kernel)
private theorem row16750 : Covered 16750 16751 :=
  one (certified_pair (j:=16750) (d:=213) p4489803821 p4489804247 (by decide +kernel))
private theorem p56629 : Nat.Prime 56629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4490339927 : Nat.Prime 4490339927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41, 1), (967, 1), (56629, 1)]) (.cons p2 (.cons p41 (.cons p967 (.cons p56629 .nil)))) (by decide +kernel)
private theorem p16755001 : Nat.Prime 16755001 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 4), (1117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p4490340269 : Nat.Prime 4490340269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (16755001, 1)]) (.cons p2 (.cons p67 (.cons p16755001 .nil))) (by decide +kernel)
private theorem row16751 : Covered 16751 16752 :=
  one (certified_pair (j:=16751) (d:=171) p4490339927 p4490340269 (by decide +kernel))
private theorem p4490876161 : Nat.Prime 4490876161 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 8), (3, 2), (5, 1), (349, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 (.cons p1117 .nil))))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4490876227 : Nat.Prime 4490876227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (47, 1), (179, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p47 (.cons p179 (.cons p2069 .nil)))))) (by decide +kernel)
private theorem row16752 : Covered 16752 16753 :=
  one (certified_pair (j:=16752) (d:=33) p4490876161 p4490876227 (by decide +kernel))
private theorem p10567 : Nat.Prime 10567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (587, 1)]) (.cons p2 (.cons p3 (.cons p587 .nil))) (by decide +kernel)
private theorem p317011 : Nat.Prime 317011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (10567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10567 .nil)))) (by decide +kernel)
private theorem p14582507 : Nat.Prime 14582507 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (317011, 1)]) (.cons p2 (.cons p23 (.cons p317011 .nil))) (by decide +kernel)
private theorem p4491412157 : Nat.Prime 4491412157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (14582507, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p14582507 .nil)))) (by decide +kernel)
private theorem p4979393 : Nat.Prime 4979393 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 2), (643, 1)]) (.cons p2 (.cons p11 (.cons p643 .nil))) (by decide +kernel)
private theorem p4491412487 : Nat.Prime 4491412487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (41, 1), (4979393, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p4979393 .nil)))) (by decide +kernel)
private theorem row16753 : Covered 16753 16754 :=
  one (certified_pair (j:=16753) (d:=165) p4491412157 p4491412487 (by decide +kernel))
private theorem p20353 : Nat.Prime 20353 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p4491947807 : Nat.Prime 4491947807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (163, 1), (677, 1), (20353, 1)]) (.cons p2 (.cons p163 (.cons p677 (.cons p20353 .nil)))) (by decide +kernel)
private theorem p1511423 : Nat.Prime 1511423 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p29 (.cons p103 .nil))))) (by decide +kernel)
private theorem p4491949157 : Nat.Prime 4491949157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (743, 1), (1511423, 1)]) (.cons p2 (.cons p743 (.cons p1511423 .nil))) (by decide +kernel)
private theorem row16754 : Covered 16754 16755 :=
  one (certified_pair (j:=16754) (d:=675) p4491947807 p4491949157 (by decide +kernel))
private theorem p4492484599 : Nat.Prime 4492484599 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (31, 1), (43, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p31 (.cons p43 (.cons p2767 .nil))))))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p17041 : Nat.Prime 17041 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4492484749 : Nat.Prime 4492484749 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 3), (2441, 1), (17041, 1)]) (.cons p2 (.cons p3 (.cons p2441 (.cons p17041 .nil)))) (by decide +kernel)
private theorem row16755 : Covered 16755 16756 :=
  one (certified_pair (j:=16755) (d:=75) p4492484599 p4492484749 (by decide +kernel))
private theorem p8377 : Nat.Prime 8377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p30358249 : Nat.Prime 30358249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (151, 1), (8377, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p8377 .nil)))) (by decide +kernel)
private theorem p4493020853 : Nat.Prime 4493020853 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (37, 1), (30358249, 1)]) (.cons p2 (.cons p37 (.cons p30358249 .nil))) (by decide +kernel)
private theorem p1397953 : Nat.Prime 1397953 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p4493020943 : Nat.Prime 4493020943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1607, 1), (1397953, 1)]) (.cons p2 (.cons p1607 (.cons p1397953 .nil))) (by decide +kernel)
private theorem row16756 : Covered 16756 16757 :=
  one (certified_pair (j:=16756) (d:=45) p4493020853 p4493020943 (by decide +kernel))
private theorem p3907441 : Nat.Prime 3907441 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 6), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4493557151 : Nat.Prime 4493557151 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 2), (23, 1), (3907441, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p3907441 .nil)))) (by decide +kernel)
private theorem p4493557157 : Nat.Prime 4493557157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 4), (277, 2)]) (.cons p2 (.cons p11 (.cons p277 .nil))) (by decide +kernel)
private theorem row16757 : Covered 16757 16758 :=
  one (certified_pair (j:=16757) (d:=3) p4493557151 p4493557157 (by decide +kernel))
private theorem p7129 : Nat.Prime 7129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p249671839 : Nat.Prime 249671839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (449, 1), (7129, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p449 (.cons p7129 .nil))))) (by decide +kernel)
private theorem p4494093103 : Nat.Prime 4494093103 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (249671839, 1)]) (.cons p2 (.cons p3 (.cons p249671839 .nil))) (by decide +kernel)
private theorem p35281 : Nat.Prime 35281 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4494093781 : Nat.Prime 4494093781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (193, 1), (35281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p193 (.cons p35281 .nil)))))) (by decide +kernel)
private theorem row16758 : Covered 16758 16759 :=
  one (certified_pair (j:=16758) (d:=339) p4494093103 p4494093781 (by decide +kernel))
private theorem p974551 : Nat.Prime 974551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (73, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p89 .nil))))) (by decide +kernel)
private theorem p4494629213 : Nat.Prime 4494629213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1153, 1), (974551, 1)]) (.cons p2 (.cons p1153 (.cons p974551 .nil))) (by decide +kernel)
private theorem p15401 : Nat.Prime 15401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1971329 : Nat.Prime 1971329 :=
  certified_prime (a:=3) (f:=[(2, 7), (15401, 1)]) (.cons p2 (.cons p15401 .nil)) (by decide +kernel)
private theorem p23655949 : Nat.Prime 23655949 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (1971329, 1)]) (.cons p2 (.cons p3 (.cons p1971329 .nil))) (by decide +kernel)
private theorem p4494630311 : Nat.Prime 4494630311 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 1), (19, 1), (23655949, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23655949 .nil)))) (by decide +kernel)
private theorem row16759 : Covered 16759 16760 :=
  one (certified_pair (j:=16759) (d:=549) p4494629213 p4494630311 (by decide +kernel))
private theorem p568289 : Nat.Prime 568289 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (43, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p59 .nil)))) (by decide +kernel)
private theorem p4495165991 : Nat.Prime 4495165991 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (113, 1), (568289, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p113 (.cons p568289 .nil))))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p71293 : Nat.Prime 71293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p457 .nil)))) (by decide +kernel)
private theorem p4495166237 : Nat.Prime 4495166237 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (1433, 1), (71293, 1)]) (.cons p2 (.cons p11 (.cons p1433 (.cons p71293 .nil)))) (by decide +kernel)
private theorem row16760 : Covered 16760 16761 :=
  one (certified_pair (j:=16760) (d:=123) p4495165991 p4495166237 (by decide +kernel))
private theorem p6043 : Nat.Prime 6043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4495701937 : Nat.Prime 4495701937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (1409, 1), (6043, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1409 (.cons p6043 .nil))))) (by decide +kernel)
private theorem p4495703059 : Nat.Prime 4495703059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 3), (11, 1), (53, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p53 (.cons p1249 .nil)))))) (by decide +kernel)
private theorem row16761 : Covered 16761 16762 :=
  one (certified_pair (j:=16761) (d:=561) p4495701937 p4495703059 (by decide +kernel))
private theorem p26161 : Nat.Prime 26161 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p42967 : Nat.Prime 42967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p4496238749 : Nat.Prime 4496238749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (26161, 1), (42967, 1)]) (.cons p2 (.cons p26161 (.cons p42967 .nil))) (by decide +kernel)
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2005459 : Nat.Prime 2005459 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (3673, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p3673 .nil))))) (by decide +kernel)
private theorem p4496239079 : Nat.Prime 4496239079 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (19, 1), (59, 1), (2005459, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p2005459 .nil)))) (by decide +kernel)
private theorem row16762 : Covered 16762 16763 :=
  one (certified_pair (j:=16762) (d:=165) p4496238749 p4496239079 (by decide +kernel))
private theorem p10093 : Nat.Prime 10093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p4496774663 : Nat.Prime 4496774663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (89, 1), (2503, 1), (10093, 1)]) (.cons p2 (.cons p89 (.cons p2503 (.cons p10093 .nil)))) (by decide +kernel)
private theorem p44549 : Nat.Prime 44549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4496776061 : Nat.Prime 4496776061 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (103, 1), (44549, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 (.cons p44549 .nil))))) (by decide +kernel)
private theorem row16763 : Covered 16763 16764 :=
  one (certified_pair (j:=16763) (d:=699) p4496774663 p4496776061 (by decide +kernel))
private theorem p75347 : Nat.Prime 75347 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (373, 1)]) (.cons p2 (.cons p101 (.cons p373 .nil))) (by decide +kernel)
private theorem p4497311737 : Nat.Prime 4497311737 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (829, 1), (75347, 1)]) (.cons p2 (.cons p3 (.cons p829 (.cons p75347 .nil)))) (by decide +kernel)
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p4497311947 : Nat.Prime 4497311947 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (4643, 1), (7019, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p4643 (.cons p7019 .nil))))) (by decide +kernel)
private theorem row16764 : Covered 16764 16765 :=
  one (certified_pair (j:=16764) (d:=105) p4497311737 p4497311947 (by decide +kernel))
private theorem p160603 : Nat.Prime 160603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p71 .nil))))) (by decide +kernel)
private theorem p4497847619 : Nat.Prime 4497847619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (67, 1), (160603, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p67 (.cons p160603 .nil))))) (by decide +kernel)
private theorem p763901 : Nat.Prime 763901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7639, 1)]) (.cons p2 (.cons p5 (.cons p7639 .nil))) (by decide +kernel)
private theorem p4497849089 : Nat.Prime 4497849089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (23, 1), (763901, 1)]) (.cons p2 (.cons p23 (.cons p763901 .nil))) (by decide +kernel)
private theorem row16765 : Covered 16765 16766 :=
  one (certified_pair (j:=16765) (d:=735) p4497847619 p4497849089 (by decide +kernel))
private theorem p562298111 : Nat.Prime 562298111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (29, 1), (359, 1), (491, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p359 (.cons p491 .nil)))))) (by decide +kernel)
private theorem p4498384889 : Nat.Prime 4498384889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (562298111, 1)]) (.cons p2 (.cons p562298111 .nil)) (by decide +kernel)
private theorem p10009 : Nat.Prime 10009 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p56179 : Nat.Prime 56179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3121, 1)]) (.cons p2 (.cons p3 (.cons p3121 .nil))) (by decide +kernel)
private theorem p224717 : Nat.Prime 224717 :=
  certified_prime (a:=2) (f:=[(2, 2), (56179, 1)]) (.cons p2 (.cons p56179 .nil)) (by decide +kernel)
private theorem p4498384907 : Nat.Prime 4498384907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (10009, 1), (224717, 1)]) (.cons p2 (.cons p10009 (.cons p224717 .nil))) (by decide +kernel)
private theorem row16766 : Covered 16766 16767 :=
  one (certified_pair (j:=16766) (d:=9) p4498384889 p4498384907 (by decide +kernel))
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p199739 : Nat.Prime 199739 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (1297, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1297 .nil)))) (by decide +kernel)
private theorem p4498921237 : Nat.Prime 4498921237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1877, 1), (199739, 1)]) (.cons p2 (.cons p3 (.cons p1877 (.cons p199739 .nil)))) (by decide +kernel)
private theorem p16662673 : Nat.Prime 16662673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (13, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p4498921711 : Nat.Prime 4498921711 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (16662673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16662673 .nil)))) (by decide +kernel)
private theorem row16767 : Covered 16767 16768 :=
  one (certified_pair (j:=16767) (d:=237) p4498921237 p4498921711 (by decide +kernel))
private theorem p55819 : Nat.Prime 55819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p443 .nil)))) (by decide +kernel)
private theorem p4499457953 : Nat.Prime 4499457953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 1), (229, 1), (55819, 1)]) (.cons p2 (.cons p11 (.cons p229 (.cons p55819 .nil)))) (by decide +kernel)
private theorem p29863 : Nat.Prime 29863 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4499458211 : Nat.Prime 4499458211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (61, 1), (29863, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p61 (.cons p29863 .nil)))))) (by decide +kernel)
private theorem row16768 : Covered 16768 16769 :=
  one (certified_pair (j:=16768) (d:=129) p4499457953 p4499458211 (by decide +kernel))
private theorem p4499994437 : Nat.Prime 4499994437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (1657, 1), (4217, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p1657 (.cons p4217 .nil))))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p4499995007 : Nat.Prime 4499995007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (101, 1), (1181, 1), (1451, 1)]) (.cons p2 (.cons p13 (.cons p101 (.cons p1181 (.cons p1451 .nil))))) (by decide +kernel)
private theorem row16769 : Covered 16769 16770 :=
  one (certified_pair (j:=16769) (d:=285) p4499994437 p4499995007 (by decide +kernel))
private theorem p4500530821 : Nat.Prime 4500530821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (2237, 1), (11177, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2237 (.cons p11177 .nil))))) (by decide +kernel)
private theorem p7829 : Nat.Prime 7829 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (103, 1)]) (.cons p2 (.cons p19 (.cons p103 .nil))) (by decide +kernel)
private theorem p13687 : Nat.Prime 13687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p2281 .nil))) (by decide +kernel)
private theorem p4500531967 : Nat.Prime 4500531967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (7829, 1), (13687, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7829 (.cons p13687 .nil))))) (by decide +kernel)
private theorem row16770 : Covered 16770 16771 :=
  one (certified_pair (j:=16770) (d:=573) p4500530821 p4500531967 (by decide +kernel))
private theorem p89123 : Nat.Prime 89123 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4051, 1)]) (.cons p2 (.cons p11 (.cons p4051 .nil))) (by decide +kernel)
private theorem p4501067993 : Nat.Prime 4501067993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (59, 1), (107, 1), (89123, 1)]) (.cons p2 (.cons p59 (.cons p107 (.cons p89123 .nil)))) (by decide +kernel)
private theorem p252869 : Nat.Prime 252869 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (821, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p821 .nil)))) (by decide +kernel)
private theorem p2250534101 : Nat.Prime 2250534101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (89, 1), (252869, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p252869 .nil)))) (by decide +kernel)
private theorem p4501068203 : Nat.Prime 4501068203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2250534101, 1)]) (.cons p2 (.cons p2250534101 .nil)) (by decide +kernel)
private theorem row16771 : Covered 16771 16772 :=
  one (certified_pair (j:=16771) (d:=105) p4501067993 p4501068203 (by decide +kernel))
private theorem p193451 : Nat.Prime 193451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (53, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p73 .nil)))) (by decide +kernel)
private theorem p4501604771 : Nat.Prime 4501604771 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (179, 1), (193451, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p179 (.cons p193451 .nil))))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p359783 : Nat.Prime 359783 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (3049, 1)]) (.cons p2 (.cons p59 (.cons p3049 .nil))) (by decide +kernel)
private theorem p4501604897 : Nat.Prime 4501604897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (17, 1), (23, 1), (359783, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p359783 .nil)))) (by decide +kernel)
private theorem row16772 : Covered 16772 16773 :=
  one (certified_pair (j:=16772) (d:=63) p4501604771 p4501604897 (by decide +kernel))
private theorem p186239 : Nat.Prime 186239 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 2), (19, 1), (29, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4502141587 : Nat.Prime 4502141587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (79, 1), (186239, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 (.cons p186239 .nil))))) (by decide +kernel)
private theorem p13399231 : Nat.Prime 13399231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (17, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p43 (.cons p47 .nil))))))) (by decide +kernel)
private theorem p4502141617 : Nat.Prime 4502141617 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (13399231, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13399231 .nil)))) (by decide +kernel)
private theorem row16773 : Covered 16773 16774 :=
  one (certified_pair (j:=16773) (d:=15) p4502141587 p4502141617 (by decide +kernel))
private theorem p151381 : Nat.Prime 151381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p7871813 : Nat.Prime 7871813 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151381, 1)]) (.cons p2 (.cons p13 (.cons p151381 .nil))) (by decide +kernel)
private theorem p4502677037 : Nat.Prime 4502677037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (7871813, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p7871813 .nil)))) (by decide +kernel)
private theorem p3267547 : Nat.Prime 3267547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (89, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p89 (.cons p211 .nil))))) (by decide +kernel)
private theorem p4502679767 : Nat.Prime 4502679767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (53, 1), (3267547, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p3267547 .nil)))) (by decide +kernel)
private theorem row16774 : Covered 16774 16775 :=
  one (certified_pair (j:=16774) (d:=1365) p4502677037 p4502679767 (by decide +kernel))
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p14699 : Nat.Prime 14699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7349, 1)]) (.cons p2 (.cons p7349 .nil)) (by decide +kernel)
private theorem p4503215039 : Nat.Prime 4503215039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (79, 1), (277, 1), (14699, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p277 (.cons p14699 .nil))))) (by decide +kernel)
private theorem p20533 : Nat.Prime 20533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p54829 : Nat.Prime 54829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1523, 1)]) (.cons p2 (.cons p3 (.cons p1523 .nil))) (by decide +kernel)
private theorem p4503215429 : Nat.Prime 4503215429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (20533, 1), (54829, 1)]) (.cons p2 (.cons p20533 (.cons p54829 .nil))) (by decide +kernel)
private theorem row16775 : Covered 16775 16776 :=
  one (certified_pair (j:=16775) (d:=195) p4503215039 p4503215429 (by decide +kernel))
private theorem p5623 : Nat.Prime 5623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p33739 : Nat.Prime 33739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5623, 1)]) (.cons p2 (.cons p3 (.cons p5623 .nil))) (by decide +kernel)
private theorem p4503751633 : Nat.Prime 4503751633 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 4), (103, 1), (33739, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p33739 .nil)))) (by decide +kernel)
private theorem p2039743 : Nat.Prime 2039743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (1399, 1)]) (.cons p2 (.cons p3 (.cons p1399 .nil))) (by decide +kernel)
private theorem p375312713 : Nat.Prime 375312713 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (2039743, 1)]) (.cons p2 (.cons p23 (.cons p2039743 .nil))) (by decide +kernel)
private theorem p750625427 : Nat.Prime 750625427 :=
  certified_prime (a:=2) (f:=[(2, 1), (375312713, 1)]) (.cons p2 (.cons p375312713 .nil)) (by decide +kernel)
private theorem p4503752563 : Nat.Prime 4503752563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (750625427, 1)]) (.cons p2 (.cons p3 (.cons p750625427 .nil))) (by decide +kernel)
private theorem row16776 : Covered 16776 16777 :=
  one (certified_pair (j:=16776) (d:=465) p4503751633 p4503752563 (by decide +kernel))
private theorem p111217 : Nat.Prime 111217 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 .nil)))) (by decide +kernel)
private theorem p450428851 : Nat.Prime 450428851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 2), (111217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p111217 .nil)))) (by decide +kernel)
private theorem p4504288511 : Nat.Prime 4504288511 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (450428851, 1)]) (.cons p2 (.cons p5 (.cons p450428851 .nil))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p868883 : Nat.Prime 868883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (1171, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p1126072369 : Nat.Prime 1126072369 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 4), (868883, 1)]) (.cons p2 (.cons p3 (.cons p868883 .nil))) (by decide +kernel)
private theorem p4504289477 : Nat.Prime 4504289477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1126072369, 1)]) (.cons p2 (.cons p1126072369 .nil)) (by decide +kernel)
private theorem row16777 : Covered 16777 16778 :=
  one (certified_pair (j:=16777) (d:=483) p4504288511 p4504289477 (by decide +kernel))
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p930749 : Nat.Prime 930749 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (2557, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2557 .nil)))) (by decide +kernel)
private theorem p225241259 : Nat.Prime 225241259 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (930749, 1)]) (.cons p2 (.cons p11 (.cons p930749 .nil))) (by decide +kernel)
private theorem p4504825181 : Nat.Prime 4504825181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (225241259, 1)]) (.cons p2 (.cons p5 (.cons p225241259 .nil))) (by decide +kernel)
private theorem p22983809 : Nat.Prime 22983809 :=
  certified_prime (a:=3) (f:=[(2, 7), (23, 1), (37, 1), (211, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p211 .nil)))) (by decide +kernel)
private theorem p45967619 : Nat.Prime 45967619 :=
  certified_prime (a:=2) (f:=[(2, 1), (22983809, 1)]) (.cons p2 (.cons p22983809 .nil)) (by decide +kernel)
private theorem p4504826663 : Nat.Prime 4504826663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (45967619, 1)]) (.cons p2 (.cons p7 (.cons p45967619 .nil))) (by decide +kernel)
private theorem row16778 : Covered 16778 16779 :=
  one (certified_pair (j:=16778) (d:=741) p4504825181 p4504826663 (by decide +kernel))
private theorem p5333 : Nat.Prime 5333 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p106661 : Nat.Prime 106661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5333, 1)]) (.cons p2 (.cons p5 (.cons p5333 .nil))) (by decide +kernel)
private theorem p3413153 : Nat.Prime 3413153 :=
  certified_prime (a:=3) (f:=[(2, 5), (106661, 1)]) (.cons p2 (.cons p106661 .nil)) (by decide +kernel)
private theorem p6826307 : Nat.Prime 6826307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3413153, 1)]) (.cons p2 (.cons p3413153 .nil)) (by decide +kernel)
private theorem p4505362621 : Nat.Prime 4505362621 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (6826307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p6826307 .nil))))) (by decide +kernel)
private theorem p4505363143 : Nat.Prime 4505363143 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (67, 1), (151, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p67 (.cons p151 (.cons p461 .nil))))))) (by decide +kernel)
private theorem row16779 : Covered 16779 16780 :=
  one (certified_pair (j:=16779) (d:=261) p4505362621 p4505363143 (by decide +kernel))
private theorem p9473 : Nat.Prime 9473 :=
  certified_prime (a:=3) (f:=[(2, 8), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p18947 : Nat.Prime 18947 :=
  certified_prime (a:=2) (f:=[(2, 1), (9473, 1)]) (.cons p2 (.cons p9473 .nil)) (by decide +kernel)
private theorem p1126474939 : Nat.Prime 1126474939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (367, 1), (18947, 1)]) (.cons p2 (.cons p3 (.cons p367 (.cons p18947 .nil)))) (by decide +kernel)
private theorem p4505899757 : Nat.Prime 4505899757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1126474939, 1)]) (.cons p2 (.cons p1126474939 .nil)) (by decide +kernel)
private theorem p62219 : Nat.Prime 62219 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (2393, 1)]) (.cons p2 (.cons p13 (.cons p2393 .nil))) (by decide +kernel)
private theorem p450589999 : Nat.Prime 450589999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (71, 1), (62219, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 (.cons p62219 .nil))))) (by decide +kernel)
private theorem p4505899991 : Nat.Prime 4505899991 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (450589999, 1)]) (.cons p2 (.cons p5 (.cons p450589999 .nil))) (by decide +kernel)
private theorem row16780 : Covered 16780 16781 :=
  one (certified_pair (j:=16780) (d:=117) p4505899757 p4505899991 (by decide +kernel))
private theorem p4506436877 : Nat.Prime 4506436877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (73, 2), (163, 1), (1297, 1)]) (.cons p2 (.cons p73 (.cons p163 (.cons p1297 .nil)))) (by decide +kernel)
private theorem p11597 : Nat.Prime 11597 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (223, 1)]) (.cons p2 (.cons p13 (.cons p223 .nil))) (by decide +kernel)
private theorem p162359 : Nat.Prime 162359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11597, 1)]) (.cons p2 (.cons p7 (.cons p11597 .nil))) (by decide +kernel)
private theorem p8767387 : Nat.Prime 8767387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (162359, 1)]) (.cons p2 (.cons p3 (.cons p162359 .nil))) (by decide +kernel)
private theorem p4506436919 : Nat.Prime 4506436919 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (257, 1), (8767387, 1)]) (.cons p2 (.cons p257 (.cons p8767387 .nil))) (by decide +kernel)
private theorem row16781 : Covered 16781 16782 :=
  one (certified_pair (j:=16781) (d:=21) p4506436877 p4506436919 (by decide +kernel))
private theorem p4506973927 : Nat.Prime 4506973927 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (19, 1), (29, 1), (71, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p29 (.cons p71 (.cons p211 .nil)))))))) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p75116233 : Nat.Prime 75116233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (373, 1), (2797, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p2797 .nil)))) (by decide +kernel)
private theorem p4506973981 : Nat.Prime 4506973981 :=
  certified_prime_with_fuel (fuel:=33) (a:=18) (f:=[(2, 2), (3, 1), (5, 1), (75116233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p75116233 .nil)))) (by decide +kernel)
private theorem row16782 : Covered 16782 16783 :=
  one (certified_pair (j:=16782) (d:=27) p4506973927 p4506973981 (by decide +kernel))
private theorem p11988061 : Nat.Prime 11988061 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (17, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p23 (.cons p73 .nil))))))) (by decide +kernel)
private theorem p4507510937 : Nat.Prime 4507510937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (47, 1), (11988061, 1)]) (.cons p2 (.cons p47 (.cons p11988061 .nil))) (by decide +kernel)
private theorem p38199247 : Nat.Prime 38199247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (167, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p167 (.cons p569 .nil))))) (by decide +kernel)
private theorem p4507511147 : Nat.Prime 4507511147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (38199247, 1)]) (.cons p2 (.cons p59 (.cons p38199247 .nil))) (by decide +kernel)
private theorem row16783 : Covered 16783 16784 :=
  one (certified_pair (j:=16783) (d:=105) p4507510937 p4507511147 (by decide +kernel))
private theorem p14759 : Nat.Prime 14759 :=
  certified_prime (a:=17) (f:=[(2, 1), (47, 1), (157, 1)]) (.cons p2 (.cons p47 (.cons p157 .nil))) (by decide +kernel)
private theorem p4508047997 : Nat.Prime 4508047997 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (19, 1), (4019, 1), (14759, 1)]) (.cons p2 (.cons p19 (.cons p4019 (.cons p14759 .nil)))) (by decide +kernel)
private theorem p6688499 : Nat.Prime 6688499 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (233, 1), (463, 1)]) (.cons p2 (.cons p31 (.cons p233 (.cons p463 .nil)))) (by decide +kernel)
private theorem p4508048327 : Nat.Prime 4508048327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (337, 1), (6688499, 1)]) (.cons p2 (.cons p337 (.cons p6688499 .nil))) (by decide +kernel)
private theorem row16784 : Covered 16784 16785 :=
  one (certified_pair (j:=16784) (d:=165) p4508047997 p4508048327 (by decide +kernel))
private theorem p5009539 : Nat.Prime 5009539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (31, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p1171 .nil))))) (by decide +kernel)
private theorem p4508585101 : Nat.Prime 4508585101 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (5009539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5009539 .nil)))) (by decide +kernel)
private theorem p20599 : Nat.Prime 20599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3433, 1)]) (.cons p2 (.cons p3 (.cons p3433 .nil))) (by decide +kernel)
private theorem p36479 : Nat.Prime 36479 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4508585527 : Nat.Prime 4508585527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (20599, 1), (36479, 1)]) (.cons p2 (.cons p3 (.cons p20599 (.cons p36479 .nil)))) (by decide +kernel)
private theorem row16785 : Covered 16785 16786 :=
  one (certified_pair (j:=16785) (d:=213) p4508585101 p4508585527 (by decide +kernel))
private theorem p35323 : Nat.Prime 35323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4509122243 : Nat.Prime 4509122243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (83, 1), (769, 1), (35323, 1)]) (.cons p2 (.cons p83 (.cons p769 (.cons p35323 .nil)))) (by decide +kernel)
private theorem p13313 : Nat.Prime 13313 :=
  certified_prime (a:=3) (f:=[(2, 10), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p26627 : Nat.Prime 26627 :=
  certified_prime (a:=2) (f:=[(2, 1), (13313, 1)]) (.cons p2 (.cons p13313 .nil)) (by decide +kernel)
private theorem p70455043 : Nat.Prime 70455043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 2), (26627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p26627 .nil)))) (by decide +kernel)
private theorem p4509122753 : Nat.Prime 4509122753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (70455043, 1)]) (.cons p2 (.cons p70455043 .nil)) (by decide +kernel)
private theorem row16786 : Covered 16786 16787 :=
  one (certified_pair (j:=16786) (d:=255) p4509122243 p4509122753 (by decide +kernel))
private theorem p30703 : Nat.Prime 30703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p43 .nil))))) (by decide +kernel)
private theorem p1657963 : Nat.Prime 1657963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (30703, 1)]) (.cons p2 (.cons p3 (.cons p30703 .nil))) (by decide +kernel)
private theorem p563707421 : Nat.Prime 563707421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (1657963, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1657963 .nil)))) (by decide +kernel)
private theorem p4509659369 : Nat.Prime 4509659369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (563707421, 1)]) (.cons p2 (.cons p563707421 .nil)) (by decide +kernel)
private theorem p30773 : Nat.Prime 30773 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p4509660059 : Nat.Prime 4509660059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (1559, 1), (30773, 1)]) (.cons p2 (.cons p47 (.cons p1559 (.cons p30773 .nil)))) (by decide +kernel)
private theorem row16787 : Covered 16787 16788 :=
  one (certified_pair (j:=16787) (d:=345) p4509659369 p4509660059 (by decide +kernel))
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p63317 : Nat.Prime 63317 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1439, 1)]) (.cons p2 (.cons p11 (.cons p1439 .nil))) (by decide +kernel)
private theorem p14183009 : Nat.Prime 14183009 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (63317, 1)]) (.cons p2 (.cons p7 (.cons p63317 .nil))) (by decide +kernel)
private theorem p4510196863 : Nat.Prime 4510196863 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (14183009, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p14183009 .nil)))) (by decide +kernel)
private theorem p41761 : Nat.Prime 41761 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p501133 : Nat.Prime 501133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41761, 1)]) (.cons p2 (.cons p3 (.cons p41761 .nil))) (by decide +kernel)
private theorem p75169951 : Nat.Prime 75169951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (501133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p501133 .nil)))) (by decide +kernel)
private theorem p4510197061 : Nat.Prime 4510197061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (75169951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p75169951 .nil)))) (by decide +kernel)
private theorem row16788 : Covered 16788 16789 :=
  one (certified_pair (j:=16788) (d:=99) p4510196863 p4510197061 (by decide +kernel))
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p59729 : Nat.Prime 59729 :=
  certified_prime (a:=3) (f:=[(2, 4), (3733, 1)]) (.cons p2 (.cons p3733 .nil)) (by decide +kernel)
private theorem p56384177 : Nat.Prime 56384177 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 1), (59729, 1)]) (.cons p2 (.cons p59 (.cons p59729 .nil))) (by decide +kernel)
private theorem p4510734161 : Nat.Prime 4510734161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (56384177, 1)]) (.cons p2 (.cons p5 (.cons p56384177 .nil))) (by decide +kernel)
private theorem p88411 : Nat.Prime 88411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p421 .nil))))) (by decide +kernel)
private theorem p884111 : Nat.Prime 884111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (88411, 1)]) (.cons p2 (.cons p5 (.cons p88411 .nil))) (by decide +kernel)
private theorem p4510734323 : Nat.Prime 4510734323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2551, 1), (884111, 1)]) (.cons p2 (.cons p2551 (.cons p884111 .nil))) (by decide +kernel)
private theorem row16789 : Covered 16789 16790 :=
  one (certified_pair (j:=16789) (d:=81) p4510734161 p4510734323 (by decide +kernel))
private theorem p187907 : Nat.Prime 187907 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (1999, 1)]) (.cons p2 (.cons p47 (.cons p1999 .nil))) (by decide +kernel)
private theorem p4511271257 : Nat.Prime 4511271257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (3001, 1), (187907, 1)]) (.cons p2 (.cons p3001 (.cons p187907 .nil))) (by decide +kernel)
private theorem p109897 : Nat.Prime 109897 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (19, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p241 .nil)))) (by decide +kernel)
private theorem p4511271851 : Nat.Prime 4511271851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (821, 1), (109897, 1)]) (.cons p2 (.cons p5 (.cons p821 (.cons p109897 .nil)))) (by decide +kernel)
private theorem row16790 : Covered 16790 16791 :=
  one (certified_pair (j:=16790) (d:=297) p4511271257 p4511271851 (by decide +kernel))
private theorem p4511807329 : Nat.Prime 4511807329 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (23, 1), (251, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p251 (.cons p1163 .nil)))))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p4109117 : Nat.Prime 4109117 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1), (1987, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p1987 .nil)))) (by decide +kernel)
private theorem p4511810467 : Nat.Prime 4511810467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (61, 1), (4109117, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p4109117 .nil)))) (by decide +kernel)
private theorem row16791 : Covered 16791 16792 :=
  one (certified_pair (j:=16791) (d:=1569) p4511807329 p4511810467 (by decide +kernel))
private theorem p7717 : Nat.Prime 7717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p643 .nil))) (by decide +kernel)
private theorem p7309 : Nat.Prime 7309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p73091 : Nat.Prime 73091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7309, 1)]) (.cons p2 (.cons p5 (.cons p7309 .nil))) (by decide +kernel)
private theorem p4512345977 : Nat.Prime 4512345977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7717, 1), (73091, 1)]) (.cons p2 (.cons p7717 (.cons p73091 .nil))) (by decide +kernel)
private theorem p4380919 : Nat.Prime 4380919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (389, 1), (1877, 1)]) (.cons p2 (.cons p3 (.cons p389 (.cons p1877 .nil)))) (by decide +kernel)
private theorem p4512346571 : Nat.Prime 4512346571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (103, 1), (4380919, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p4380919 .nil)))) (by decide +kernel)
private theorem row16792 : Covered 16792 16793 :=
  one (certified_pair (j:=16792) (d:=297) p4512345977 p4512346571 (by decide +kernel))
private theorem p7853 : Nat.Prime 7853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1)]) (.cons p2 (.cons p13 (.cons p151 .nil))) (by decide +kernel)
private theorem p57467 : Nat.Prime 57467 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (487, 1)]) (.cons p2 (.cons p59 (.cons p487 .nil))) (by decide +kernel)
private theorem p4512883511 : Nat.Prime 4512883511 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (7853, 1), (57467, 1)]) (.cons p2 (.cons p5 (.cons p7853 (.cons p57467 .nil)))) (by decide +kernel)
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p25447 : Nat.Prime 25447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4241, 1)]) (.cons p2 (.cons p3 (.cons p4241 .nil))) (by decide +kernel)
private theorem p407153 : Nat.Prime 407153 :=
  certified_prime (a:=3) (f:=[(2, 4), (25447, 1)]) (.cons p2 (.cons p25447 .nil)) (by decide +kernel)
private theorem p4512883853 : Nat.Prime 4512883853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (163, 1), (407153, 1)]) (.cons p2 (.cons p17 (.cons p163 (.cons p407153 .nil)))) (by decide +kernel)
private theorem row16793 : Covered 16793 16794 :=
  one (certified_pair (j:=16793) (d:=171) p4512883511 p4512883853 (by decide +kernel))
private theorem p6541189 : Nat.Prime 6541189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (197, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p2767 .nil)))) (by decide +kernel)
private theorem p4513420411 : Nat.Prime 4513420411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (6541189, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p6541189 .nil))))) (by decide +kernel)
private theorem p64781 : Nat.Prime 64781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4513421833 : Nat.Prime 4513421833 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (2903, 1), (64781, 1)]) (.cons p2 (.cons p3 (.cons p2903 (.cons p64781 .nil)))) (by decide +kernel)
private theorem row16794 : Covered 16794 16795 :=
  one (certified_pair (j:=16794) (d:=711) p4513420411 p4513421833 (by decide +kernel))
private theorem p230257 : Nat.Prime 230257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p13354907 : Nat.Prime 13354907 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (230257, 1)]) (.cons p2 (.cons p29 (.cons p230257 .nil))) (by decide +kernel)
private theorem p4513958567 : Nat.Prime 4513958567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 2), (13354907, 1)]) (.cons p2 (.cons p13 (.cons p13354907 .nil))) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p86243 : Nat.Prime 86243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (31, 1), (107, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p107 .nil)))) (by decide +kernel)
private theorem p4513958621 : Nat.Prime 4513958621 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (2617, 1), (86243, 1)]) (.cons p2 (.cons p5 (.cons p2617 (.cons p86243 .nil)))) (by decide +kernel)
private theorem row16795 : Covered 16795 16796 :=
  one (certified_pair (j:=16795) (d:=27) p4513958567 p4513958621 (by decide +kernel))
private theorem p4514495753 : Nat.Prime 4514495753 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (13, 1), (23, 1), (619, 1), (3049, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p619 (.cons p3049 .nil))))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p98141227 : Nat.Prime 98141227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (79, 1), (6679, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p79 (.cons p6679 .nil))))) (by decide +kernel)
private theorem p4514496443 : Nat.Prime 4514496443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (98141227, 1)]) (.cons p2 (.cons p23 (.cons p98141227 .nil))) (by decide +kernel)
private theorem row16796 : Covered 16796 16797 :=
  one (certified_pair (j:=16796) (d:=345) p4514495753 p4514496443 (by decide +kernel))
private theorem p117763 : Nat.Prime 117763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p4515033421 : Nat.Prime 4515033421 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (71, 1), (117763, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p117763 .nil))))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p24763 : Nat.Prime 24763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p4127 .nil))) (by decide +kernel)
private theorem p99053 : Nat.Prime 99053 :=
  certified_prime (a:=2) (f:=[(2, 2), (24763, 1)]) (.cons p2 (.cons p24763 .nil)) (by decide +kernel)
private theorem p4515033847 : Nat.Prime 4515033847 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (107, 1), (99053, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p107 (.cons p99053 .nil))))) (by decide +kernel)
private theorem row16797 : Covered 16797 16798 :=
  one (certified_pair (j:=16797) (d:=213) p4515033421 p4515033847 (by decide +kernel))
private theorem p932969 : Nat.Prime 932969 :=
  certified_prime (a:=3) (f:=[(2, 3), (139, 1), (839, 1)]) (.cons p2 (.cons p139 (.cons p839 .nil))) (by decide +kernel)
private theorem p41050637 : Nat.Prime 41050637 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (932969, 1)]) (.cons p2 (.cons p11 (.cons p932969 .nil))) (by decide +kernel)
private theorem p4515570071 : Nat.Prime 4515570071 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 1), (5, 1), (11, 1), (41050637, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41050637 .nil)))) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p1128893083 : Nat.Prime 1128893083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (251, 1), (463, 1), (1619, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p463 (.cons p1619 .nil))))) (by decide +kernel)
private theorem p4515572333 : Nat.Prime 4515572333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1128893083, 1)]) (.cons p2 (.cons p1128893083 .nil)) (by decide +kernel)
private theorem row16798 : Covered 16798 16799 :=
  one (certified_pair (j:=16798) (d:=1131) p4515570071 p4515572333 (by decide +kernel))
private theorem p4516107767 : Nat.Prime 4516107767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (29, 2), (43, 1), (3673, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p43 (.cons p3673 .nil))))) (by decide +kernel)
private theorem p49811 : Nat.Prime 49811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p293 .nil)))) (by decide +kernel)
private theorem p99623 : Nat.Prime 99623 :=
  certified_prime (a:=5) (f:=[(2, 1), (49811, 1)]) (.cons p2 (.cons p49811 .nil)) (by decide +kernel)
private theorem p4516109837 : Nat.Prime 4516109837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (1619, 1), (99623, 1)]) (.cons p2 (.cons p7 (.cons p1619 (.cons p99623 .nil)))) (by decide +kernel)
private theorem row16799 : Covered 16799 16800 :=
  one (certified_pair (j:=16799) (d:=1035) p4516107767 p4516109837 (by decide +kernel))
private theorem p107971 : Nat.Prime 107971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (59, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p61 .nil))))) (by decide +kernel)
private theorem p1295653 : Nat.Prime 1295653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (107971, 1)]) (.cons p2 (.cons p3 (.cons p107971 .nil))) (by decide +kernel)
private theorem p4516646359 : Nat.Prime 4516646359 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (83, 1), (1295653, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p1295653 .nil))))) (by decide +kernel)
private theorem p1267297 : Nat.Prime 1267297 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (43, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p307 .nil)))) (by decide +kernel)
private theorem p4516646509 : Nat.Prime 4516646509 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 4), (11, 1), (1267297, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1267297 .nil)))) (by decide +kernel)
private theorem row16800 : Covered 16800 16801 :=
  one (certified_pair (j:=16800) (d:=75) p4516646359 p4516646509 (by decide +kernel))
private theorem p5897107 : Nat.Prime 5897107 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (19, 1), (43, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p401 .nil))))) (by decide +kernel)
private theorem p4517183963 : Nat.Prime 4517183963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (383, 1), (5897107, 1)]) (.cons p2 (.cons p383 (.cons p5897107 .nil))) (by decide +kernel)
private theorem p33289 : Nat.Prime 33289 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 .nil)))) (by decide +kernel)
private theorem p51331639 : Nat.Prime 51331639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (257, 1), (33289, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p33289 .nil)))) (by decide +kernel)
private theorem p4517184233 : Nat.Prime 4517184233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (51331639, 1)]) (.cons p2 (.cons p11 (.cons p51331639 .nil))) (by decide +kernel)
private theorem row16801 : Covered 16801 16802 :=
  one (certified_pair (j:=16801) (d:=135) p4517183963 p4517184233 (by decide +kernel))
private theorem p280673 : Nat.Prime 280673 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 2), (179, 1)]) (.cons p2 (.cons p7 (.cons p179 .nil))) (by decide +kernel)
private theorem p561347 : Nat.Prime 561347 :=
  certified_prime (a:=2) (f:=[(2, 1), (280673, 1)]) (.cons p2 (.cons p280673 .nil)) (by decide +kernel)
private theorem p4517720657 : Nat.Prime 4517720657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (503, 1), (561347, 1)]) (.cons p2 (.cons p503 (.cons p561347 .nil))) (by decide +kernel)
private theorem p9397 : Nat.Prime 9397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p319499 : Nat.Prime 319499 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (9397, 1)]) (.cons p2 (.cons p17 (.cons p9397 .nil))) (by decide +kernel)
private theorem p638999 : Nat.Prime 638999 :=
  certified_prime (a:=7) (f:=[(2, 1), (319499, 1)]) (.cons p2 (.cons p319499 .nil)) (by decide +kernel)
private theorem p4517722931 : Nat.Prime 4517722931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (101, 1), (638999, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p638999 .nil))))) (by decide +kernel)
private theorem row16802 : Covered 16802 16803 :=
  one (certified_pair (j:=16802) (d:=1137) p4517720657 p4517722931 (by decide +kernel))
private theorem p14767 : Nat.Prime 14767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p4518258991 : Nat.Prime 4518258991 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (31, 1), (47, 1), (14767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p47 (.cons p14767 .nil))))))) (by decide +kernel)
private theorem p8969 : Nat.Prime 8969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p17939 : Nat.Prime 17939 :=
  certified_prime (a:=2) (f:=[(2, 1), (8969, 1)]) (.cons p2 (.cons p8969 .nil)) (by decide +kernel)
private theorem p4518260053 : Nat.Prime 4518260053 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (139, 1), (151, 1), (17939, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p151 (.cons p17939 .nil))))) (by decide +kernel)
private theorem row16803 : Covered 16803 16804 :=
  one (certified_pair (j:=16803) (d:=531) p4518258991 p4518260053 (by decide +kernel))
private theorem p4518797273 : Nat.Prime 4518797273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 2), (37, 1), (71, 1), (1777, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p71 (.cons p1777 .nil))))) (by decide +kernel)
private theorem p64554247 : Nat.Prime 64554247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (83, 1), (4801, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p4801 .nil)))) (by decide +kernel)
private theorem p4518797291 : Nat.Prime 4518797291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (64554247, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p64554247 .nil)))) (by decide +kernel)
private theorem row16804 : Covered 16804 16805 :=
  one (certified_pair (j:=16804) (d:=9) p4518797273 p4518797291 (by decide +kernel))
private theorem p4519335011 : Nat.Prime 4519335011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (313, 1), (971, 1), (1487, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p971 (.cons p1487 .nil))))) (by decide +kernel)
private theorem p4519335137 : Nat.Prime 4519335137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (19, 1), (23, 1), (293, 1), (1103, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p293 (.cons p1103 .nil))))) (by decide +kernel)
private theorem row16805 : Covered 16805 16806 :=
  one (certified_pair (j:=16805) (d:=63) p4519335011 p4519335137 (by decide +kernel))
private theorem p241601 : Nat.Prime 241601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p4519871509 : Nat.Prime 4519871509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1559, 1), (241601, 1)]) (.cons p2 (.cons p3 (.cons p1559 (.cons p241601 .nil)))) (by decide +kernel)
private theorem p10837 : Nat.Prime 10837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4519874287 : Nat.Prime 4519874287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (17, 1), (29, 1), (47, 1), (10837, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p47 (.cons p10837 .nil)))))) (by decide +kernel)
private theorem row16806 : Covered 16806 16807 :=
  one (certified_pair (j:=16806) (d:=1389) p4519871509 p4519874287 (by decide +kernel))
private theorem p2260205333 : Nat.Prime 2260205333 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (1999, 1), (3671, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1999 (.cons p3671 .nil))))) (by decide +kernel)
private theorem p4520410667 : Nat.Prime 4520410667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2260205333, 1)]) (.cons p2 (.cons p2260205333 .nil)) (by decide +kernel)
private theorem p4520410841 : Nat.Prime 4520410841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (17, 2), (19, 1), (1871, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p19 (.cons p1871 .nil)))))) (by decide +kernel)
private theorem row16807 : Covered 16807 16808 :=
  one (certified_pair (j:=16807) (d:=87) p4520410667 p4520410841 (by decide +kernel))
private theorem p6827 : Nat.Prime 6827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3413, 1)]) (.cons p2 (.cons p3413 .nil)) (by decide +kernel)
private theorem p4520948633 : Nat.Prime 4520948633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (59, 1), (61, 1), (6827, 1)]) (.cons p2 (.cons p23 (.cons p59 (.cons p61 (.cons p6827 .nil))))) (by decide +kernel)
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p54371 : Nat.Prime 54371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (5437, 1)]) (.cons p2 (.cons p5 (.cons p5437 .nil))) (by decide +kernel)
private theorem p4520948651 : Nat.Prime 4520948651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (1663, 1), (54371, 1)]) (.cons p2 (.cons p5 (.cons p1663 (.cons p54371 .nil)))) (by decide +kernel)
private theorem row16808 : Covered 16808 16809 :=
  one (certified_pair (j:=16808) (d:=9) p4520948633 p4520948651 (by decide +kernel))
private theorem p14503 : Nat.Prime 14503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p145031 : Nat.Prime 145031 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (14503, 1)]) (.cons p2 (.cons p5 (.cons p14503 .nil))) (by decide +kernel)
private theorem p4521486457 : Nat.Prime 4521486457 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (433, 1), (145031, 1)]) (.cons p2 (.cons p3 (.cons p433 (.cons p145031 .nil)))) (by decide +kernel)
private theorem p5867 : Nat.Prime 5867 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p7 (.cons p419 .nil))) (by decide +kernel)
private theorem p4623197 : Nat.Prime 4623197 :=
  certified_prime (a:=2) (f:=[(2, 2), (197, 1), (5867, 1)]) (.cons p2 (.cons p197 (.cons p5867 .nil))) (by decide +kernel)
private theorem p4521486667 : Nat.Prime 4521486667 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (163, 1), (4623197, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p4623197 .nil)))) (by decide +kernel)
private theorem row16809 : Covered 16809 16810 :=
  one (certified_pair (j:=16809) (d:=105) p4521486457 p4521486667 (by decide +kernel))
private theorem p4522024307 : Nat.Prime 4522024307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (61, 1), (79, 1), (313, 1), (1499, 1)]) (.cons p2 (.cons p61 (.cons p79 (.cons p313 (.cons p1499 .nil))))) (by decide +kernel)
private theorem p16823 : Nat.Prime 16823 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (647, 1)]) (.cons p2 (.cons p13 (.cons p647 .nil))) (by decide +kernel)
private theorem p2018761 : Nat.Prime 2018761 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (16823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16823 .nil)))) (by decide +kernel)
private theorem p56525309 : Nat.Prime 56525309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2018761, 1)]) (.cons p2 (.cons p7 (.cons p2018761 .nil))) (by decide +kernel)
private theorem p4522024721 : Nat.Prime 4522024721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (56525309, 1)]) (.cons p2 (.cons p5 (.cons p56525309 .nil))) (by decide +kernel)
private theorem row16810 : Covered 16810 16811 :=
  one (certified_pair (j:=16810) (d:=207) p4522024307 p4522024721 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p18731 : Nat.Prime 18731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p1873 .nil))) (by decide +kernel)
private theorem p30181 : Nat.Prime 30181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 .nil)))) (by decide +kernel)
private theorem p4522562489 : Nat.Prime 4522562489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (18731, 1), (30181, 1)]) (.cons p2 (.cons p18731 (.cons p30181 .nil))) (by decide +kernel)
private theorem p34961 : Nat.Prime 34961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p699221 : Nat.Prime 699221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (34961, 1)]) (.cons p2 (.cons p5 (.cons p34961 .nil))) (by decide +kernel)
private theorem p4195327 : Nat.Prime 4195327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (699221, 1)]) (.cons p2 (.cons p3 (.cons p699221 .nil))) (by decide +kernel)
private theorem p4522562507 : Nat.Prime 4522562507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (4195327, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p4195327 .nil)))) (by decide +kernel)
private theorem row16811 : Covered 16811 16812 :=
  one (certified_pair (j:=16811) (d:=9) p4522562489 p4522562507 (by decide +kernel))
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p171329 : Nat.Prime 171329 :=
  certified_prime (a:=3) (f:=[(2, 6), (2677, 1)]) (.cons p2 (.cons p2677 .nil)) (by decide +kernel)
private theorem p342659 : Nat.Prime 342659 :=
  certified_prime (a:=2) (f:=[(2, 1), (171329, 1)]) (.cons p2 (.cons p171329 .nil)) (by decide +kernel)
private theorem p2741273 : Nat.Prime 2741273 :=
  certified_prime (a:=3) (f:=[(2, 3), (342659, 1)]) (.cons p2 (.cons p342659 .nil)) (by decide +kernel)
private theorem p4523100451 : Nat.Prime 4523100451 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (2741273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2741273 .nil))))) (by decide +kernel)
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p110083 : Nat.Prime 110083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2621, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2621 .nil)))) (by decide +kernel)
private theorem p440333 : Nat.Prime 440333 :=
  certified_prime (a:=2) (f:=[(2, 2), (110083, 1)]) (.cons p2 (.cons p110083 .nil)) (by decide +kernel)
private theorem p4523100577 : Nat.Prime 4523100577 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (107, 1), (440333, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p440333 .nil)))) (by decide +kernel)
private theorem row16812 : Covered 16812 16813 :=
  one (certified_pair (j:=16812) (d:=63) p4523100451 p4523100577 (by decide +kernel))
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p19667993 : Nat.Prime 19667993 :=
  certified_prime (a:=3) (f:=[(2, 3), (409, 1), (6011, 1)]) (.cons p2 (.cons p409 (.cons p6011 .nil))) (by decide +kernel)
private theorem p4523638391 : Nat.Prime 4523638391 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 1), (23, 1), (19667993, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p19667993 .nil)))) (by decide +kernel)
private theorem p4523638733 : Nat.Prime 4523638733 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (17, 1), (41, 1), (61, 1), (67, 1), (397, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p61 (.cons p67 (.cons p397 .nil)))))) (by decide +kernel)
private theorem row16813 : Covered 16813 16814 :=
  one (certified_pair (j:=16813) (d:=171) p4523638391 p4523638733 (by decide +kernel))
private theorem p10823389 : Nat.Prime 10823389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (37, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p1283 .nil))))) (by decide +kernel)
private theorem p4524176603 : Nat.Prime 4524176603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (10823389, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p10823389 .nil)))) (by decide +kernel)
private theorem p17837 : Nat.Prime 17837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p4524176681 : Nat.Prime 4524176681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (373, 1), (17837, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p373 (.cons p17837 .nil))))) (by decide +kernel)
private theorem row16814 : Covered 16814 16815 :=
  one (certified_pair (j:=16814) (d:=39) p4524176603 p4524176681 (by decide +kernel))
private theorem p4524714559 : Nat.Prime 4524714559 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (1117, 1), (2473, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1117 (.cons p2473 .nil)))))) (by decide +kernel)
private theorem p1526557 : Nat.Prime 1526557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (5531, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p5531 .nil)))) (by decide +kernel)
private theorem p4524714949 : Nat.Prime 4524714949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (19, 1), (1526557, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p1526557 .nil))))) (by decide +kernel)
private theorem row16815 : Covered 16815 16816 :=
  one (certified_pair (j:=16815) (d:=195) p4524714559 p4524714949 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p33629 : Nat.Prime 33629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1201, 1)]) (.cons p2 (.cons p7 (.cons p1201 .nil))) (by decide +kernel)
private theorem p33641 : Nat.Prime 33641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 2)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p4525252757 : Nat.Prime 4525252757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (33629, 1), (33641, 1)]) (.cons p2 (.cons p33629 (.cons p33641 .nil))) (by decide +kernel)
private theorem p46471 : Nat.Prime 46471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p4525253039 : Nat.Prime 4525253039 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (181, 1), (269, 1), (46471, 1)]) (.cons p2 (.cons p181 (.cons p269 (.cons p46471 .nil)))) (by decide +kernel)
private theorem row16816 : Covered 16816 16817 :=
  one (certified_pair (j:=16816) (d:=141) p4525252757 p4525253039 (by decide +kernel))
private theorem p37096643 : Nat.Prime 37096643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (661, 1), (2551, 1)]) (.cons p2 (.cons p11 (.cons p661 (.cons p2551 .nil)))) (by decide +kernel)
private theorem p4525790447 : Nat.Prime 4525790447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (61, 1), (37096643, 1)]) (.cons p2 (.cons p61 (.cons p37096643 .nil))) (by decide +kernel)
private theorem p13187 : Nat.Prime 13187 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p19 (.cons p347 .nil))) (by decide +kernel)
private theorem p342863 : Nat.Prime 342863 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (13187, 1)]) (.cons p2 (.cons p13 (.cons p13187 .nil))) (by decide +kernel)
private theorem p45257917 : Nat.Prime 45257917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (342863, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p342863 .nil)))) (by decide +kernel)
private theorem p4525791701 : Nat.Prime 4525791701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (45257917, 1)]) (.cons p2 (.cons p5 (.cons p45257917 .nil))) (by decide +kernel)
private theorem row16817 : Covered 16817 16818 :=
  one (certified_pair (j:=16817) (d:=627) p4525790447 p4525791701 (by decide +kernel))
private theorem p231053 : Nat.Prime 231053 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (1229, 1)]) (.cons p2 (.cons p47 (.cons p1229 .nil))) (by decide +kernel)
private theorem p4526328271 : Nat.Prime 4526328271 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (653, 1), (231053, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p653 (.cons p231053 .nil))))) (by decide +kernel)
private theorem p90001 : Nat.Prime 90001 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 4)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4526330293 : Nat.Prime 4526330293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (127, 1), (90001, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p127 (.cons p90001 .nil))))) (by decide +kernel)
private theorem row16818 : Covered 16818 16819 :=
  one (certified_pair (j:=16818) (d:=1011) p4526328271 p4526330293 (by decide +kernel))
private theorem p1131716801 : Nat.Prime 1131716801 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (673, 1), (1051, 1)]) (.cons p2 (.cons p5 (.cons p673 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p2263433603 : Nat.Prime 2263433603 :=
  certified_prime (a:=2) (f:=[(2, 1), (1131716801, 1)]) (.cons p2 (.cons p1131716801 .nil)) (by decide +kernel)
private theorem p4526867207 : Nat.Prime 4526867207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2263433603, 1)]) (.cons p2 (.cons p2263433603 .nil)) (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p1131716959 : Nat.Prime 1131716959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (107, 1), (349, 1), (5051, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p349 (.cons p5051 .nil))))) (by decide +kernel)
private theorem p4526867837 : Nat.Prime 4526867837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1131716959, 1)]) (.cons p2 (.cons p1131716959 .nil)) (by decide +kernel)
private theorem row16819 : Covered 16819 16820 :=
  one (certified_pair (j:=16819) (d:=315) p4526867207 p4526867837 (by decide +kernel))
private theorem p4729 : Nat.Prime 4729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p18917 : Nat.Prime 18917 :=
  certified_prime (a:=2) (f:=[(2, 2), (4729, 1)]) (.cons p2 (.cons p4729 .nil)) (by decide +kernel)
private theorem p4527405611 : Nat.Prime 4527405611 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (263, 1), (18917, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p263 (.cons p18917 .nil)))))) (by decide +kernel)
private theorem p9239 : Nat.Prime 9239 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p31 (.cons p149 .nil))) (by decide +kernel)
private theorem p13803067 : Nat.Prime 13803067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (83, 1), (9239, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p9239 .nil)))) (by decide +kernel)
private theorem p4527405977 : Nat.Prime 4527405977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (41, 1), (13803067, 1)]) (.cons p2 (.cons p41 (.cons p13803067 .nil))) (by decide +kernel)
private theorem row16820 : Covered 16820 16821 :=
  one (certified_pair (j:=16820) (d:=183) p4527405611 p4527405977 (by decide +kernel))
private theorem p9281 : Nat.Prime 9281 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p1225093 : Nat.Prime 1225093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (9281, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9281 .nil)))) (by decide +kernel)
private theorem p4527943729 : Nat.Prime 4527943729 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (1225093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1225093 .nil))))) (by decide +kernel)
private theorem p28439 : Nat.Prime 28439 :=
  certified_prime (a:=11) (f:=[(2, 1), (59, 1), (241, 1)]) (.cons p2 (.cons p59 (.cons p241 .nil))) (by decide +kernel)
private theorem p7052873 : Nat.Prime 7052873 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (28439, 1)]) (.cons p2 (.cons p31 (.cons p28439 .nil))) (by decide +kernel)
private theorem p4527944467 : Nat.Prime 4527944467 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (107, 1), (7052873, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p7052873 .nil)))) (by decide +kernel)
private theorem row16821 : Covered 16821 16822 :=
  one (certified_pair (j:=16821) (d:=369) p4527943729 p4527944467 (by decide +kernel))
private theorem p51460021 : Nat.Prime 51460021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (67, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p67 (.cons p251 .nil)))))) (by decide +kernel)
private theorem p4528481849 : Nat.Prime 4528481849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (51460021, 1)]) (.cons p2 (.cons p11 (.cons p51460021 .nil))) (by decide +kernel)
private theorem p2895449 : Nat.Prime 2895449 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (43, 1), (443, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p443 .nil)))) (by decide +kernel)
private theorem p5790899 : Nat.Prime 5790899 :=
  certified_prime (a:=2) (f:=[(2, 1), (2895449, 1)]) (.cons p2 (.cons p2895449 .nil)) (by decide +kernel)
private theorem p4528483019 : Nat.Prime 4528483019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (23, 1), (5790899, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p5790899 .nil)))) (by decide +kernel)
private theorem row16822 : Covered 16822 16823 :=
  one (certified_pair (j:=16822) (d:=585) p4528481849 p4528483019 (by decide +kernel))
private theorem p554891 : Nat.Prime 554891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (7927, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7927 .nil)))) (by decide +kernel)
private theorem p4529020343 : Nat.Prime 4529020343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (53, 1), (554891, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p53 (.cons p554891 .nil))))) (by decide +kernel)
private theorem p10391 : Nat.Prime 10391 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (1039, 1)]) (.cons p2 (.cons p5 (.cons p1039 .nil))) (by decide +kernel)
private theorem p4529021261 : Nat.Prime 4529021261 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (31, 1), (37, 1), (10391, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 (.cons p37 (.cons p10391 .nil)))))) (by decide +kernel)
private theorem row16823 : Covered 16823 16824 :=
  one (certified_pair (j:=16823) (d:=459) p4529020343 p4529021261 (by decide +kernel))
private theorem p4529559037 : Nat.Prime 4529559037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (167, 1), (337, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p167 (.cons p337 (.cons p353 .nil)))))) (by decide +kernel)
private theorem p44171 : Nat.Prime 44171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p631 .nil)))) (by decide +kernel)
private theorem p4529559367 : Nat.Prime 4529559367 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 5), (211, 1), (44171, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p44171 .nil)))) (by decide +kernel)
private theorem row16824 : Covered 16824 16825 :=
  one (certified_pair (j:=16824) (d:=165) p4529559037 p4529559367 (by decide +kernel))
private theorem p1153871 : Nat.Prime 1153871 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1), (6073, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p6073 .nil)))) (by decide +kernel)
private theorem p4530097547 : Nat.Prime 4530097547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (151, 1), (1153871, 1)]) (.cons p2 (.cons p13 (.cons p151 (.cons p1153871 .nil)))) (by decide +kernel)
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p32647 : Nat.Prime 32647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5441, 1)]) (.cons p2 (.cons p3 (.cons p5441 .nil))) (by decide +kernel)
private theorem p4530097721 : Nat.Prime 4530097721 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (3469, 1), (32647, 1)]) (.cons p2 (.cons p5 (.cons p3469 (.cons p32647 .nil)))) (by decide +kernel)
private theorem row16825 : Covered 16825 16826 :=
  one (certified_pair (j:=16825) (d:=87) p4530097547 p4530097721 (by decide +kernel))
private theorem p51137 : Nat.Prime 51137 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (47, 1)]) (.cons p2 (.cons p17 (.cons p47 .nil))) (by decide +kernel)
private theorem p4530635927 : Nat.Prime 4530635927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (1429, 1), (51137, 1)]) (.cons p2 (.cons p31 (.cons p1429 (.cons p51137 .nil)))) (by decide +kernel)
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p318431 : Nat.Prime 318431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (4549, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4549 .nil)))) (by decide +kernel)
private theorem p4530636269 : Nat.Prime 4530636269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3557, 1), (318431, 1)]) (.cons p2 (.cons p3557 (.cons p318431 .nil))) (by decide +kernel)
private theorem row16826 : Covered 16826 16827 :=
  one (certified_pair (j:=16826) (d:=171) p4530635927 p4530636269 (by decide +kernel))
private theorem p181537 : Nat.Prime 181537 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p61 .nil)))) (by decide +kernel)
private theorem p726149 : Nat.Prime 726149 :=
  certified_prime (a:=2) (f:=[(2, 2), (181537, 1)]) (.cons p2 (.cons p181537 .nil)) (by decide +kernel)
private theorem p1452299 : Nat.Prime 1452299 :=
  certified_prime (a:=2) (f:=[(2, 1), (726149, 1)]) (.cons p2 (.cons p726149 .nil)) (by decide +kernel)
private theorem p2904599 : Nat.Prime 2904599 :=
  certified_prime (a:=11) (f:=[(2, 1), (1452299, 1)]) (.cons p2 (.cons p1452299 .nil)) (by decide +kernel)
private theorem p755195741 : Nat.Prime 755195741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (2904599, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2904599 .nil)))) (by decide +kernel)
private theorem p4531174447 : Nat.Prime 4531174447 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (755195741, 1)]) (.cons p2 (.cons p3 (.cons p755195741 .nil))) (by decide +kernel)
private theorem p25173193 : Nat.Prime 25173193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (17, 1), (71, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p71 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p4531174741 : Nat.Prime 4531174741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (25173193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p25173193 .nil)))) (by decide +kernel)
private theorem row16827 : Covered 16827 16828 :=
  one (certified_pair (j:=16827) (d:=147) p4531174447 p4531174741 (by decide +kernel))
private theorem p9337 : Nat.Prime 9337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p389 .nil))) (by decide +kernel)
private theorem p4531712951 : Nat.Prime 4531712951 :=
  certified_prime_with_fuel (fuel:=33) (a:=41) (f:=[(2, 1), (5, 2), (17, 1), (571, 1), (9337, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p571 (.cons p9337 .nil))))) (by decide +kernel)
private theorem p16811 : Nat.Prime 16811 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (41, 2)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p806929 : Nat.Prime 806929 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (16811, 1)]) (.cons p2 (.cons p3 (.cons p16811 .nil))) (by decide +kernel)
private theorem p188821387 : Nat.Prime 188821387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (806929, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p806929 .nil)))) (by decide +kernel)
private theorem p1132928323 : Nat.Prime 1132928323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (188821387, 1)]) (.cons p2 (.cons p3 (.cons p188821387 .nil))) (by decide +kernel)
private theorem p4531713293 : Nat.Prime 4531713293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1132928323, 1)]) (.cons p2 (.cons p1132928323 .nil)) (by decide +kernel)
private theorem row16828 : Covered 16828 16829 :=
  one (certified_pair (j:=16828) (d:=171) p4531712951 p4531713293 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p23677 : Nat.Prime 23677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p1973 .nil))) (by decide +kernel)
private theorem p26660303 : Nat.Prime 26660303 :=
  certified_prime (a:=5) (f:=[(2, 1), (563, 1), (23677, 1)]) (.cons p2 (.cons p563 (.cons p23677 .nil))) (by decide +kernel)
private theorem p4532251511 : Nat.Prime 4532251511 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (26660303, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p26660303 .nil)))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p231379 : Nat.Prime 231379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (787, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p787 .nil)))) (by decide +kernel)
private theorem p4532251853 : Nat.Prime 4532251853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (83, 1), (231379, 1)]) (.cons p2 (.cons p59 (.cons p83 (.cons p231379 .nil)))) (by decide +kernel)
private theorem row16829 : Covered 16829 16830 :=
  one (certified_pair (j:=16829) (d:=171) p4532251511 p4532251853 (by decide +kernel))
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p22219559 : Nat.Prime 22219559 :=
  certified_prime (a:=13) (f:=[(2, 1), (1787, 1), (6217, 1)]) (.cons p2 (.cons p1787 (.cons p6217 .nil))) (by decide +kernel)
private theorem p4532790037 : Nat.Prime 4532790037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (22219559, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p22219559 .nil)))) (by decide +kernel)
private theorem p16788113 : Nat.Prime 16788113 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (17, 1), (31, 1), (181, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p31 (.cons p181 .nil))))) (by decide +kernel)
private theorem p4532790511 : Nat.Prime 4532790511 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (16788113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16788113 .nil)))) (by decide +kernel)
private theorem row16830 : Covered 16830 16831 :=
  one (certified_pair (j:=16830) (d:=237) p4532790037 p4532790511 (by decide +kernel))
private theorem p206060401 : Nat.Prime 206060401 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 2), (7, 1), (13, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p37 .nil))))))) (by decide +kernel)
private theorem p4533328823 : Nat.Prime 4533328823 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (206060401, 1)]) (.cons p2 (.cons p11 (.cons p206060401 .nil))) (by decide +kernel)
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p11903 : Nat.Prime 11903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p541 .nil))) (by decide +kernel)
private theorem p1133332243 : Nat.Prime 1133332243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2267, 1), (11903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2267 (.cons p11903 .nil))))) (by decide +kernel)
private theorem p4533328973 : Nat.Prime 4533328973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1133332243, 1)]) (.cons p2 (.cons p1133332243 .nil)) (by decide +kernel)
private theorem row16831 : Covered 16831 16832 :=
  one (certified_pair (j:=16831) (d:=75) p4533328823 p4533328973 (by decide +kernel))
private theorem p48247 : Nat.Prime 48247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p43 .nil))))) (by decide +kernel)
private theorem p55291063 : Nat.Prime 55291063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (191, 1), (48247, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p48247 .nil)))) (by decide +kernel)
private theorem p4533867167 : Nat.Prime 4533867167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41, 1), (55291063, 1)]) (.cons p2 (.cons p41 (.cons p55291063 .nil))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p4533867941 : Nat.Prime 4533867941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (73, 1), (271, 1), (1637, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 (.cons p271 (.cons p1637 .nil)))))) (by decide +kernel)
private theorem row16832 : Covered 16832 16833 :=
  one (certified_pair (j:=16832) (d:=387) p4533867167 p4533867941 (by decide +kernel))
private theorem p266291 : Nat.Prime 266291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (31, 1), (859, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p859 .nil)))) (by decide +kernel)
private theorem p1597747 : Nat.Prime 1597747 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (266291, 1)]) (.cons p2 (.cons p3 (.cons p266291 .nil))) (by decide +kernel)
private theorem p4534405987 : Nat.Prime 4534405987 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (43, 1), (1597747, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p1597747 .nil))))) (by decide +kernel)
private theorem p15744467 : Nat.Prime 15744467 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1), (61, 1), (181, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p61 (.cons p181 .nil))))) (by decide +kernel)
private theorem p4534406497 : Nat.Prime 4534406497 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (15744467, 1)]) (.cons p2 (.cons p3 (.cons p15744467 .nil))) (by decide +kernel)
private theorem row16833 : Covered 16833 16834 :=
  one (certified_pair (j:=16833) (d:=255) p4534405987 p4534406497 (by decide +kernel))
private theorem p361523 : Nat.Prime 361523 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p20245289 : Nat.Prime 20245289 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (361523, 1)]) (.cons p2 (.cons p7 (.cons p361523 .nil))) (by decide +kernel)
private theorem p4534944737 : Nat.Prime 4534944737 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (7, 1), (20245289, 1)]) (.cons p2 (.cons p7 (.cons p20245289 .nil))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4534945187 : Nat.Prime 4534945187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (773, 1), (1051, 1), (2791, 1)]) (.cons p2 (.cons p773 (.cons p1051 (.cons p2791 .nil)))) (by decide +kernel)
private theorem row16834 : Covered 16834 16835 :=
  one (certified_pair (j:=16834) (d:=225) p4534944737 p4534945187 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p146221 : Nat.Prime 146221 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (2437, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2437 .nil)))) (by decide +kernel)
private theorem p4535482979 : Nat.Prime 4535482979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (1193, 1), (146221, 1)]) (.cons p2 (.cons p13 (.cons p1193 (.cons p146221 .nil)))) (by decide +kernel)
private theorem p140053 : Nat.Prime 140053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p560213 : Nat.Prime 560213 :=
  certified_prime (a:=2) (f:=[(2, 2), (140053, 1)]) (.cons p2 (.cons p140053 .nil)) (by decide +kernel)
private theorem p4535484449 : Nat.Prime 4535484449 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 1), (23, 1), (560213, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p560213 .nil)))) (by decide +kernel)
private theorem row16835 : Covered 16835 16836 :=
  one (certified_pair (j:=16835) (d:=735) p4535482979 p4535484449 (by decide +kernel))
private theorem p14264219 : Nat.Prime 14264219 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (47, 1), (3529, 1)]) (.cons p2 (.cons p43 (.cons p47 (.cons p3529 .nil)))) (by decide +kernel)
private theorem p4536021643 : Nat.Prime 4536021643 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (53, 1), (14264219, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p14264219 .nil)))) (by decide +kernel)
private theorem p27000139 : Nat.Prime 27000139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (577, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p577 (.cons p709 .nil))))) (by decide +kernel)
private theorem p4536023353 : Nat.Prime 4536023353 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (27000139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p27000139 .nil)))) (by decide +kernel)
private theorem row16836 : Covered 16836 16837 :=
  one (certified_pair (j:=16836) (d:=855) p4536021643 p4536023353 (by decide +kernel))
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p1541999 : Nat.Prime 1541999 :=
  certified_prime (a:=7) (f:=[(2, 1), (113, 1), (6823, 1)]) (.cons p2 (.cons p113 (.cons p6823 .nil))) (by decide +kernel)
private theorem p4536561059 : Nat.Prime 4536561059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1471, 1), (1541999, 1)]) (.cons p2 (.cons p1471 (.cons p1541999 .nil))) (by decide +kernel)
private theorem p4536561569 : Nat.Prime 4536561569 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (11, 1), (389, 1), (4733, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p389 (.cons p4733 .nil))))) (by decide +kernel)
private theorem row16837 : Covered 16837 16838 :=
  one (certified_pair (j:=16837) (d:=255) p4536561059 p4536561569 (by decide +kernel))
private theorem p273517 : Nat.Prime 273517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p991 .nil)))) (by decide +kernel)
private theorem p4537099997 : Nat.Prime 4537099997 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (13, 1), (29, 1), (273517, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p29 (.cons p273517 .nil))))) (by decide +kernel)
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10854307 : Nat.Prime 10854307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (197, 1), (3061, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p3061 .nil)))) (by decide +kernel)
private theorem p4537100327 : Nat.Prime 4537100327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (10854307, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p10854307 .nil)))) (by decide +kernel)
private theorem row16838 : Covered 16838 16839 :=
  one (certified_pair (j:=16838) (d:=165) p4537099997 p4537100327 (by decide +kernel))
private theorem p1210037 : Nat.Prime 1210037 :=
  certified_prime (a:=2) (f:=[(2, 2), (229, 1), (1321, 1)]) (.cons p2 (.cons p229 (.cons p1321 .nil))) (by decide +kernel)
private theorem p4537638751 : Nat.Prime 4537638751 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 4), (1210037, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1210037 .nil)))) (by decide +kernel)
private theorem p21007589 : Nat.Prime 21007589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (401, 1), (1871, 1)]) (.cons p2 (.cons p7 (.cons p401 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p42015179 : Nat.Prime 42015179 :=
  certified_prime (a:=2) (f:=[(2, 1), (21007589, 1)]) (.cons p2 (.cons p21007589 .nil)) (by decide +kernel)
private theorem p4537639333 : Nat.Prime 4537639333 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 3), (42015179, 1)]) (.cons p2 (.cons p3 (.cons p42015179 .nil))) (by decide +kernel)
private theorem row16839 : Covered 16839 16840 :=
  one (certified_pair (j:=16839) (d:=291) p4537638751 p4537639333 (by decide +kernel))
private theorem p10408663 : Nat.Prime 10408663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 6), (11, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p4538177069 : Nat.Prime 4538177069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (109, 1), (10408663, 1)]) (.cons p2 (.cons p109 (.cons p10408663 .nil))) (by decide +kernel)
private theorem p2269089419 : Nat.Prime 2269089419 :=
  certified_prime (a:=2) (f:=[(2, 1), (521, 1), (787, 1), (2767, 1)]) (.cons p2 (.cons p521 (.cons p787 (.cons p2767 .nil)))) (by decide +kernel)
private theorem p4538178839 : Nat.Prime 4538178839 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (2269089419, 1)]) (.cons p2 (.cons p2269089419 .nil)) (by decide +kernel)
private theorem row16840 : Covered 16840 16841 :=
  one (certified_pair (j:=16840) (d:=885) p4538177069 p4538178839 (by decide +kernel))
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p8423 : Nat.Prime 8423 :=
  certified_prime (a:=5) (f:=[(2, 1), (4211, 1)]) (.cons p2 (.cons p4211 .nil)) (by decide +kernel)
private theorem p1134679177 : Nat.Prime 1134679177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (1871, 1), (8423, 1)]) (.cons p2 (.cons p3 (.cons p1871 (.cons p8423 .nil)))) (by decide +kernel)
private theorem p4538716709 : Nat.Prime 4538716709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1134679177, 1)]) (.cons p2 (.cons p1134679177 .nil)) (by decide +kernel)
private theorem p455603 : Nat.Prime 455603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (4649, 1)]) (.cons p2 (.cons p7 (.cons p4649 .nil))) (by decide +kernel)
private theorem p4538717087 : Nat.Prime 4538717087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (293, 1), (455603, 1)]) (.cons p2 (.cons p17 (.cons p293 (.cons p455603 .nil)))) (by decide +kernel)
private theorem row16841 : Covered 16841 16842 :=
  one (certified_pair (j:=16841) (d:=189) p4538716709 p4538717087 (by decide +kernel))
private theorem p99349 : Nat.Prime 99349 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (17, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p487 .nil)))) (by decide +kernel)
private theorem p4539255811 : Nat.Prime 4539255811 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (1523, 1), (99349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1523 (.cons p99349 .nil))))) (by decide +kernel)
private theorem p33871 : Nat.Prime 33871 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p4539255937 : Nat.Prime 4539255937 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 7), (3, 1), (349, 1), (33871, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p33871 .nil)))) (by decide +kernel)
private theorem row16842 : Covered 16842 16843 :=
  one (certified_pair (j:=16842) (d:=63) p4539255811 p4539255937 (by decide +kernel))
private theorem p1807243 : Nat.Prime 1807243 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (83, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 (.cons p191 .nil))))) (by decide +kernel)
private theorem p4539794417 : Nat.Prime 4539794417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (157, 1), (1807243, 1)]) (.cons p2 (.cons p157 (.cons p1807243 .nil))) (by decide +kernel)
private theorem p39239 : Nat.Prime 39239 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (853, 1)]) (.cons p2 (.cons p23 (.cons p853 .nil))) (by decide +kernel)
private theorem p2269897673 : Nat.Prime 2269897673 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1033, 1), (39239, 1)]) (.cons p2 (.cons p7 (.cons p1033 (.cons p39239 .nil)))) (by decide +kernel)
private theorem p4539795347 : Nat.Prime 4539795347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2269897673, 1)]) (.cons p2 (.cons p2269897673 .nil)) (by decide +kernel)
private theorem row16843 : Covered 16843 16844 :=
  one (certified_pair (j:=16843) (d:=465) p4539794417 p4539795347 (by decide +kernel))
private theorem p485909 : Nat.Prime 485909 :=
  certified_prime (a:=2) (f:=[(2, 2), (331, 1), (367, 1)]) (.cons p2 (.cons p331 (.cons p367 .nil))) (by decide +kernel)
private theorem p4540333697 : Nat.Prime 4540333697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (73, 1), (485909, 1)]) (.cons p2 (.cons p73 (.cons p485909 .nil))) (by decide +kernel)
private theorem p4540334147 : Nat.Prime 4540334147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (53, 1), (239, 1), (277, 1), (647, 1)]) (.cons p2 (.cons p53 (.cons p239 (.cons p277 (.cons p647 .nil))))) (by decide +kernel)
private theorem row16844 : Covered 16844 16845 :=
  one (certified_pair (j:=16844) (d:=225) p4540333697 p4540334147 (by decide +kernel))
private theorem p4540872961 : Nat.Prime 4540872961 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 8), (3, 5), (5, 1), (13, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p52313 : Nat.Prime 52313 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (503, 1)]) (.cons p2 (.cons p13 (.cons p503 .nil))) (by decide +kernel)
private theorem p4540873027 : Nat.Prime 4540873027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (37, 1), (52313, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p37 (.cons p52313 .nil)))))) (by decide +kernel)
private theorem row16845 : Covered 16845 16846 :=
  one (certified_pair (j:=16845) (d:=33) p4540872961 p4540873027 (by decide +kernel))
private theorem p2183371 : Nat.Prime 2183371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (37, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p281 .nil)))))) (by decide +kernel)
private theorem p21833711 : Nat.Prime 21833711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2183371, 1)]) (.cons p2 (.cons p5 (.cons p2183371 .nil))) (by decide +kernel)
private theorem p43667423 : Nat.Prime 43667423 :=
  certified_prime (a:=5) (f:=[(2, 1), (21833711, 1)]) (.cons p2 (.cons p21833711 .nil)) (by decide +kernel)
private theorem p4541411993 : Nat.Prime 4541411993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (43667423, 1)]) (.cons p2 (.cons p13 (.cons p43667423 .nil))) (by decide +kernel)
private theorem p1746697 : Nat.Prime 1746697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p281 .nil))))) (by decide +kernel)
private theorem p2270706101 : Nat.Prime 2270706101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (1746697, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1746697 .nil)))) (by decide +kernel)
private theorem p4541412203 : Nat.Prime 4541412203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2270706101, 1)]) (.cons p2 (.cons p2270706101 .nil)) (by decide +kernel)
private theorem row16846 : Covered 16846 16847 :=
  one (certified_pair (j:=16846) (d:=105) p4541411993 p4541412203 (by decide +kernel))
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p172619 : Nat.Prime 172619 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (5077, 1)]) (.cons p2 (.cons p17 (.cons p5077 .nil))) (by decide +kernel)
private theorem p4541951129 : Nat.Prime 4541951129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (23, 1), (172619, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23 (.cons p172619 .nil))))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p2270975669 : Nat.Prime 2270975669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (17, 1), (1289, 1), (1993, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p1289 (.cons p1993 .nil))))) (by decide +kernel)
private theorem p4541951339 : Nat.Prime 4541951339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2270975669, 1)]) (.cons p2 (.cons p2270975669 .nil)) (by decide +kernel)
private theorem row16847 : Covered 16847 16848 :=
  one (certified_pair (j:=16847) (d:=105) p4541951129 p4541951339 (by decide +kernel))
private theorem p852569 : Nat.Prime 852569 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (71, 1), (79, 1)]) (.cons p2 (.cons p19 (.cons p71 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1705139 : Nat.Prime 1705139 :=
  certified_prime (a:=2) (f:=[(2, 1), (852569, 1)]) (.cons p2 (.cons p852569 .nil)) (by decide +kernel)
private theorem p4542490297 : Nat.Prime 4542490297 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (37, 1), (1705139, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1705139 .nil)))) (by decide +kernel)
private theorem p11827 : Nat.Prime 11827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p64013 : Nat.Prime 64013 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1231, 1)]) (.cons p2 (.cons p13 (.cons p1231 .nil))) (by decide +kernel)
private theorem p4542490507 : Nat.Prime 4542490507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11827, 1), (64013, 1)]) (.cons p2 (.cons p3 (.cons p11827 (.cons p64013 .nil)))) (by decide +kernel)
private theorem row16848 : Covered 16848 16849 :=
  one (certified_pair (j:=16848) (d:=105) p4542490297 p4542490507 (by decide +kernel))
private theorem p17929 : Nat.Prime 17929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p25339 : Nat.Prime 25339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4543029311 : Nat.Prime 4543029311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (17929, 1), (25339, 1)]) (.cons p2 (.cons p5 (.cons p17929 (.cons p25339 .nil)))) (by decide +kernel)
private theorem p15649 : Nat.Prime 15649 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p72577 : Nat.Prime 72577 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4543029893 : Nat.Prime 4543029893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (15649, 1), (72577, 1)]) (.cons p2 (.cons p15649 (.cons p72577 .nil))) (by decide +kernel)
private theorem row16849 : Covered 16849 16850 :=
  one (certified_pair (j:=16849) (d:=291) p4543029311 p4543029893 (by decide +kernel))
private theorem p540901 : Nat.Prime 540901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p601 .nil)))) (by decide +kernel)
private theorem p16227031 : Nat.Prime 16227031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (540901, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p540901 .nil)))) (by decide +kernel)
private theorem p4543568681 : Nat.Prime 4543568681 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (16227031, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p16227031 .nil)))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1274851 : Nat.Prime 1274851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (2833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2833 .nil)))) (by decide +kernel)
private theorem p206525863 : Nat.Prime 206525863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (1274851, 1)]) (.cons p2 (.cons p3 (.cons p1274851 .nil))) (by decide +kernel)
private theorem p4543568987 : Nat.Prime 4543568987 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (206525863, 1)]) (.cons p2 (.cons p11 (.cons p206525863 .nil))) (by decide +kernel)
private theorem row16850 : Covered 16850 16851 :=
  one (certified_pair (j:=16850) (d:=153) p4543568681 p4543568987 (by decide +kernel))
private theorem p11519 : Nat.Prime 11519 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p4544107273 : Nat.Prime 4544107273 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5479, 1), (11519, 1)]) (.cons p2 (.cons p3 (.cons p5479 (.cons p11519 .nil)))) (by decide +kernel)
private theorem p18933787 : Nat.Prime 18933787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (631, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p631 (.cons p1667 .nil)))) (by decide +kernel)
private theorem p189337871 : Nat.Prime 189337871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (18933787, 1)]) (.cons p2 (.cons p5 (.cons p18933787 .nil))) (by decide +kernel)
private theorem p378675743 : Nat.Prime 378675743 :=
  certified_prime (a:=5) (f:=[(2, 1), (189337871, 1)]) (.cons p2 (.cons p189337871 .nil)) (by decide +kernel)
private theorem p757351487 : Nat.Prime 757351487 :=
  certified_prime (a:=5) (f:=[(2, 1), (378675743, 1)]) (.cons p2 (.cons p378675743 .nil)) (by decide +kernel)
private theorem p4544108923 : Nat.Prime 4544108923 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (757351487, 1)]) (.cons p2 (.cons p3 (.cons p757351487 .nil))) (by decide +kernel)
private theorem row16851 : Covered 16851 16852 :=
  one (certified_pair (j:=16851) (d:=825) p4544107273 p4544108923 (by decide +kernel))
private theorem p135661 : Nat.Prime 135661 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p1356611 : Nat.Prime 1356611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (135661, 1)]) (.cons p2 (.cons p5 (.cons p135661 .nil))) (by decide +kernel)
private theorem p4544646851 : Nat.Prime 4544646851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (67, 1), (1356611, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p1356611 .nil)))) (by decide +kernel)
private theorem p591751 : Nat.Prime 591751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 .nil)))) (by decide +kernel)
private theorem p17752531 : Nat.Prime 17752531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (591751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p591751 .nil)))) (by decide +kernel)
private theorem p4544647937 : Nat.Prime 4544647937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (17752531, 1)]) (.cons p2 (.cons p17752531 .nil)) (by decide +kernel)
private theorem row16852 : Covered 16852 16853 :=
  one (certified_pair (j:=16852) (d:=543) p4544646851 p4544647937 (by decide +kernel))
private theorem p50723 : Nat.Prime 50723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3623, 1)]) (.cons p2 (.cons p7 (.cons p3623 .nil))) (by decide +kernel)
private theorem p2272593293 : Nat.Prime 2272593293 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (487, 1), (50723, 1)]) (.cons p2 (.cons p23 (.cons p487 (.cons p50723 .nil)))) (by decide +kernel)
private theorem p4545186587 : Nat.Prime 4545186587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2272593293, 1)]) (.cons p2 (.cons p2272593293 .nil)) (by decide +kernel)
private theorem p53503 : Nat.Prime 53503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p241 .nil)))) (by decide +kernel)
private theorem p4545186857 : Nat.Prime 4545186857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (37, 1), (41, 1), (53503, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p41 (.cons p53503 .nil))))) (by decide +kernel)
private theorem row16853 : Covered 16853 16854 :=
  one (certified_pair (j:=16853) (d:=135) p4545186587 p4545186857 (by decide +kernel))
private theorem p4545725731 : Nat.Prime 4545725731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p53 (.cons p89 (.cons p353 .nil)))))))) (by decide +kernel)
private theorem p6379 : Nat.Prime 6379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p4545726433 : Nat.Prime 4545726433 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 1), (13, 1), (571, 1), (6379, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p571 (.cons p6379 .nil))))) (by decide +kernel)
private theorem row16854 : Covered 16854 16855 :=
  one (certified_pair (j:=16854) (d:=351) p4545725731 p4545726433 (by decide +kernel))
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p229981 : Nat.Prime 229981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (3833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3833 .nil)))) (by decide +kernel)
private theorem p4546264409 : Nat.Prime 4546264409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (353, 1), (229981, 1)]) (.cons p2 (.cons p7 (.cons p353 (.cons p229981 .nil)))) (by decide +kernel)
private theorem p99017 : Nat.Prime 99017 :=
  certified_prime (a:=3) (f:=[(2, 3), (12377, 1)]) (.cons p2 (.cons p12377 .nil)) (by decide +kernel)
private theorem p4546266539 : Nat.Prime 4546266539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (2087, 1), (99017, 1)]) (.cons p2 (.cons p11 (.cons p2087 (.cons p99017 .nil)))) (by decide +kernel)
private theorem row16855 : Covered 16855 16856 :=
  one (certified_pair (j:=16855) (d:=1065) p4546264409 p4546266539 (by decide +kernel))
private theorem p40596469 : Nat.Prime 40596469 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 2), (73, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 (.cons p383 .nil))))) (by decide +kernel)
private theorem p4546804529 : Nat.Prime 4546804529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (40596469, 1)]) (.cons p2 (.cons p7 (.cons p40596469 .nil))) (by decide +kernel)
private theorem p17839 : Nat.Prime 17839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (991, 1)]) (.cons p2 (.cons p3 (.cons p991 .nil))) (by decide +kernel)
private theorem p4816531 : Nat.Prime 4816531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (17839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17839 .nil)))) (by decide +kernel)
private theorem p2273402633 : Nat.Prime 2273402633 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (4816531, 1)]) (.cons p2 (.cons p59 (.cons p4816531 .nil))) (by decide +kernel)
private theorem p4546805267 : Nat.Prime 4546805267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2273402633, 1)]) (.cons p2 (.cons p2273402633 .nil)) (by decide +kernel)
private theorem row16856 : Covered 16856 16857 :=
  one (certified_pair (j:=16856) (d:=369) p4546804529 p4546805267 (by decide +kernel))
private theorem p10771 : Nat.Prime 10771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p359 .nil)))) (by decide +kernel)
private theorem p378945323 : Nat.Prime 378945323 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (359, 1), (10771, 1)]) (.cons p2 (.cons p7 (.cons p359 (.cons p10771 .nil)))) (by decide +kernel)
private theorem p4547343877 : Nat.Prime 4547343877 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (378945323, 1)]) (.cons p2 (.cons p3 (.cons p378945323 .nil))) (by decide +kernel)
private theorem p16417 : Nat.Prime 16417 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p4547344831 : Nat.Prime 4547344831 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1319, 1), (16417, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1319 (.cons p16417 .nil)))))) (by decide +kernel)
private theorem row16857 : Covered 16857 16858 :=
  one (certified_pair (j:=16857) (d:=477) p4547343877 p4547344831 (by decide +kernel))
private theorem p4547883803 : Nat.Prime 4547883803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (89, 1), (389, 1), (853, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p89 (.cons p389 (.cons p853 .nil)))))) (by decide +kernel)
private theorem p1006169 : Nat.Prime 1006169 :=
  certified_prime (a:=3) (f:=[(2, 3), (173, 1), (727, 1)]) (.cons p2 (.cons p173 (.cons p727 .nil))) (by decide +kernel)
private theorem p4547883881 : Nat.Prime 4547883881 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (113, 1), (1006169, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p1006169 .nil)))) (by decide +kernel)
private theorem row16858 : Covered 16858 16859 :=
  one (certified_pair (j:=16858) (d:=39) p4547883803 p4547883881 (by decide +kernel))
private theorem p8009 : Nat.Prime 8009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p11831 : Nat.Prime 11831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p23663 : Nat.Prime 23663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11831, 1)]) (.cons p2 (.cons p11831 .nil)) (by decide +kernel)
private theorem p283957 : Nat.Prime 283957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23663, 1)]) (.cons p2 (.cons p3 (.cons p23663 .nil))) (by decide +kernel)
private theorem p4548423227 : Nat.Prime 4548423227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (8009, 1), (283957, 1)]) (.cons p2 (.cons p8009 (.cons p283957 .nil))) (by decide +kernel)
private theorem p119771 : Nat.Prime 119771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p59 .nil))))) (by decide +kernel)
private theorem p4548423497 : Nat.Prime 4548423497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (47, 1), (101, 1), (119771, 1)]) (.cons p2 (.cons p47 (.cons p101 (.cons p119771 .nil)))) (by decide +kernel)
private theorem row16859 : Covered 16859 16860 :=
  one (certified_pair (j:=16859) (d:=135) p4548423227 p4548423497 (by decide +kernel))
private theorem p4548962137 : Nat.Prime 4548962137 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (41, 1), (193, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p193 (.cons p1409 .nil)))))) (by decide +kernel)
private theorem p2197567 : Nat.Prime 2197567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (107, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p163 .nil))))) (by decide +kernel)
private theorem p4548963691 : Nat.Prime 4548963691 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (2197567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p2197567 .nil))))) (by decide +kernel)
private theorem row16860 : Covered 16860 16861 :=
  one (certified_pair (j:=16860) (d:=777) p4548962137 p4548963691 (by decide +kernel))
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p33911 : Nat.Prime 33911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (3391, 1)]) (.cons p2 (.cons p5 (.cons p3391 .nil))) (by decide +kernel)
private theorem p2034661 : Nat.Prime 2034661 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (33911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p33911 .nil)))) (by decide +kernel)
private theorem p4549501997 : Nat.Prime 4549501997 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (13, 1), (43, 1), (2034661, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p2034661 .nil)))) (by decide +kernel)
private theorem p35969 : Nat.Prime 35969 :=
  certified_prime (a:=3) (f:=[(2, 7), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p2274751499 : Nat.Prime 2274751499 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (307, 1), (35969, 1)]) (.cons p2 (.cons p103 (.cons p307 (.cons p35969 .nil)))) (by decide +kernel)
private theorem p4549502999 : Nat.Prime 4549502999 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (2274751499, 1)]) (.cons p2 (.cons p2274751499 .nil)) (by decide +kernel)
private theorem row16861 : Covered 16861 16862 :=
  one (certified_pair (j:=16861) (d:=501) p4549501997 p4549502999 (by decide +kernel))
private theorem p22079 : Nat.Prime 22079 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p2826113 : Nat.Prime 2826113 :=
  certified_prime (a:=3) (f:=[(2, 7), (22079, 1)]) (.cons p2 (.cons p22079 .nil)) (by decide +kernel)
private theorem p4550041931 : Nat.Prime 4550041931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (2826113, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p2826113 .nil))))) (by decide +kernel)
private theorem p54541 : Nat.Prime 54541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p327247 : Nat.Prime 327247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (54541, 1)]) (.cons p2 (.cons p3 (.cons p54541 .nil))) (by decide +kernel)
private theorem p568755287 : Nat.Prime 568755287 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (79, 1), (327247, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p327247 .nil)))) (by decide +kernel)
private theorem p4550042297 : Nat.Prime 4550042297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (568755287, 1)]) (.cons p2 (.cons p568755287 .nil)) (by decide +kernel)
private theorem row16862 : Covered 16862 16863 :=
  one (certified_pair (j:=16862) (d:=183) p4550041931 p4550042297 (by decide +kernel))
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p168353 : Nat.Prime 168353 :=
  certified_prime (a:=3) (f:=[(2, 5), (5261, 1)]) (.cons p2 (.cons p5261 .nil)) (by decide +kernel)
private theorem p4550581591 : Nat.Prime 4550581591 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (53, 1), (168353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 (.cons p168353 .nil)))))) (by decide +kernel)
private theorem p6397 : Nat.Prime 6397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p383821 : Nat.Prime 383821 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (6397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6397 .nil)))) (by decide +kernel)
private theorem p29170397 : Nat.Prime 29170397 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (383821, 1)]) (.cons p2 (.cons p19 (.cons p383821 .nil))) (by decide +kernel)
private theorem p4550581933 : Nat.Prime 4550581933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (29170397, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29170397 .nil)))) (by decide +kernel)
private theorem row16863 : Covered 16863 16864 :=
  one (certified_pair (j:=16863) (d:=171) p4550581591 p4550581933 (by decide +kernel))
private theorem p9833 : Nat.Prime 9833 :=
  certified_prime (a:=3) (f:=[(2, 3), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p294991 : Nat.Prime 294991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (9833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9833 .nil)))) (by decide +kernel)
private theorem p325080083 : Nat.Prime 325080083 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (294991, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p294991 .nil)))) (by decide +kernel)
private theorem p4551121163 : Nat.Prime 4551121163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (325080083, 1)]) (.cons p2 (.cons p7 (.cons p325080083 .nil))) (by decide +kernel)
private theorem p2646001 : Nat.Prime 2646001 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 3), (5, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4551121721 : Nat.Prime 4551121721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (43, 1), (2646001, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p2646001 .nil)))) (by decide +kernel)
private theorem row16864 : Covered 16864 16865 :=
  one (certified_pair (j:=16864) (d:=279) p4551121163 p4551121721 (by decide +kernel))
private theorem p8849 : Nat.Prime 8849 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p51437 : Nat.Prime 51437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p167 .nil)))) (by decide +kernel)
private theorem p4551660131 : Nat.Prime 4551660131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (8849, 1), (51437, 1)]) (.cons p2 (.cons p5 (.cons p8849 (.cons p51437 .nil)))) (by decide +kernel)
private theorem p142239443 : Nat.Prime 142239443 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (43, 1), (59, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p59 (.cons p97 .nil))))) (by decide +kernel)
private theorem p4551662177 : Nat.Prime 4551662177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (142239443, 1)]) (.cons p2 (.cons p142239443 .nil)) (by decide +kernel)
private theorem row16865 : Covered 16865 16866 :=
  one (certified_pair (j:=16865) (d:=1023) p4551660131 p4551662177 (by decide +kernel))
private theorem p189675037 : Nat.Prime 189675037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (937, 1), (5623, 1)]) (.cons p2 (.cons p3 (.cons p937 (.cons p5623 .nil)))) (by decide +kernel)
private theorem p4552200889 : Nat.Prime 4552200889 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 3), (3, 1), (189675037, 1)]) (.cons p2 (.cons p3 (.cons p189675037 .nil))) (by decide +kernel)
private theorem p11933 : Nat.Prime 11933 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (157, 1)]) (.cons p2 (.cons p19 (.cons p157 .nil))) (by decide +kernel)
private theorem p68972741 : Nat.Prime 68972741 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (17, 2), (11933, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p11933 .nil)))) (by decide +kernel)
private theorem p4552200907 : Nat.Prime 4552200907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (68972741, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p68972741 .nil)))) (by decide +kernel)
private theorem row16866 : Covered 16866 16867 :=
  one (certified_pair (j:=16866) (d:=9) p4552200889 p4552200907 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p28403 : Nat.Prime 28403 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1291, 1)]) (.cons p2 (.cons p11 (.cons p1291 .nil))) (by decide +kernel)
private theorem p56807 : Nat.Prime 56807 :=
  certified_prime (a:=5) (f:=[(2, 1), (28403, 1)]) (.cons p2 (.cons p28403 .nil)) (by decide +kernel)
private theorem p4552740209 : Nat.Prime 4552740209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5009, 1), (56807, 1)]) (.cons p2 (.cons p5009 (.cons p56807 .nil))) (by decide +kernel)
private theorem p382519 : Nat.Prime 382519 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (79, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p269 .nil)))) (by decide +kernel)
private theorem p4552741139 : Nat.Prime 4552741139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (541, 1), (382519, 1)]) (.cons p2 (.cons p11 (.cons p541 (.cons p382519 .nil)))) (by decide +kernel)
private theorem row16867 : Covered 16867 16868 :=
  one (certified_pair (j:=16867) (d:=465) p4552740209 p4552741139 (by decide +kernel))
private theorem p965087 : Nat.Prime 965087 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (109, 1), (233, 1)]) (.cons p2 (.cons p19 (.cons p109 (.cons p233 .nil)))) (by decide +kernel)
private theorem p4553280467 : Nat.Prime 4553280467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (337, 1), (965087, 1)]) (.cons p2 (.cons p7 (.cons p337 (.cons p965087 .nil)))) (by decide +kernel)
private theorem p9180001 : Nat.Prime 9180001 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 3), (5, 4), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4553280497 : Nat.Prime 4553280497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (31, 1), (9180001, 1)]) (.cons p2 (.cons p31 (.cons p9180001 .nil))) (by decide +kernel)
private theorem row16868 : Covered 16868 16869 :=
  one (certified_pair (j:=16868) (d:=15) p4553280467 p4553280497 (by decide +kernel))
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p379485011 : Nat.Prime 379485011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (487, 1), (2687, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p487 (.cons p2687 .nil))))) (by decide +kernel)
private theorem p4553820133 : Nat.Prime 4553820133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (379485011, 1)]) (.cons p2 (.cons p3 (.cons p379485011 .nil))) (by decide +kernel)
private theorem p4102541 : Nat.Prime 4102541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (31, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 (.cons p509 .nil))))) (by decide +kernel)
private theorem p4553820511 : Nat.Prime 4553820511 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (4102541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p4102541 .nil))))) (by decide +kernel)
private theorem row16869 : Covered 16869 16870 :=
  one (certified_pair (j:=16869) (d:=189) p4553820133 p4553820511 (by decide +kernel))
private theorem p70201 : Nat.Prime 70201 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 3), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4554360077 : Nat.Prime 4554360077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (331, 1), (70201, 1)]) (.cons p2 (.cons p7 (.cons p331 (.cons p70201 .nil)))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p65843 : Nat.Prime 65843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4703, 1)]) (.cons p2 (.cons p7 (.cons p4703 .nil))) (by decide +kernel)
private theorem p4554360311 : Nat.Prime 4554360311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (6917, 1), (65843, 1)]) (.cons p2 (.cons p5 (.cons p6917 (.cons p65843 .nil)))) (by decide +kernel)
private theorem row16870 : Covered 16870 16871 :=
  one (certified_pair (j:=16870) (d:=117) p4554360077 p4554360311 (by decide +kernel))
private theorem p2291197 : Nat.Prime 2291197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (431, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p431 (.cons p443 .nil)))) (by decide +kernel)
private theorem p2277449819 : Nat.Prime 2277449819 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (71, 1), (2291197, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p2291197 .nil)))) (by decide +kernel)
private theorem p4554899639 : Nat.Prime 4554899639 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (2277449819, 1)]) (.cons p2 (.cons p2277449819 .nil)) (by decide +kernel)
private theorem p340121 : Nat.Prime 340121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (773, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p773 .nil)))) (by decide +kernel)
private theorem p36733069 : Nat.Prime 36733069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (340121, 1)]) (.cons p2 (.cons p3 (.cons p340121 .nil))) (by decide +kernel)
private theorem p4554900557 : Nat.Prime 4554900557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (36733069, 1)]) (.cons p2 (.cons p31 (.cons p36733069 .nil))) (by decide +kernel)
private theorem row16871 : Covered 16871 16872 :=
  one (certified_pair (j:=16871) (d:=459) p4554899639 p4554900557 (by decide +kernel))
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p33617 : Nat.Prime 33617 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (191, 1)]) (.cons p2 (.cons p11 (.cons p191 .nil))) (by decide +kernel)
private theorem p4555439671 : Nat.Prime 4555439671 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (4517, 1), (33617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4517 (.cons p33617 .nil))))) (by decide +kernel)
private theorem p2433461 : Nat.Prime 2433461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (281, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p281 (.cons p433 .nil)))) (by decide +kernel)
private theorem p4866923 : Nat.Prime 4866923 :=
  certified_prime (a:=2) (f:=[(2, 1), (2433461, 1)]) (.cons p2 (.cons p2433461 .nil)) (by decide +kernel)
private theorem p9733847 : Nat.Prime 9733847 :=
  certified_prime (a:=5) (f:=[(2, 1), (4866923, 1)]) (.cons p2 (.cons p4866923 .nil)) (by decide +kernel)
private theorem p4555440397 : Nat.Prime 4555440397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (9733847, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p9733847 .nil)))) (by decide +kernel)
private theorem row16872 : Covered 16872 16873 :=
  one (certified_pair (j:=16872) (d:=363) p4555439671 p4555440397 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4555979411 : Nat.Prime 4555979411 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (19, 1), (59, 1), (547, 1), (743, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p59 (.cons p547 (.cons p743 .nil)))))) (by decide +kernel)
private theorem p98257 : Nat.Prime 98257 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (23, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p89 .nil)))) (by decide +kernel)
private theorem p284748787 : Nat.Prime 284748787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (98257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p98257 .nil))))) (by decide +kernel)
private theorem p4555980593 : Nat.Prime 4555980593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (284748787, 1)]) (.cons p2 (.cons p284748787 .nil)) (by decide +kernel)
private theorem row16873 : Covered 16873 16874 :=
  one (certified_pair (j:=16873) (d:=591) p4555979411 p4555980593 (by decide +kernel))
private theorem p4556519921 : Nat.Prime 4556519921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (67, 1), (379, 1), (2243, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p379 (.cons p2243 .nil))))) (by decide +kernel)
private theorem p58537 : Nat.Prime 58537 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p2278260041 : Nat.Prime 2278260041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (139, 1), (58537, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p139 (.cons p58537 .nil))))) (by decide +kernel)
private theorem p4556520083 : Nat.Prime 4556520083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2278260041, 1)]) (.cons p2 (.cons p2278260041 .nil)) (by decide +kernel)
private theorem row16874 : Covered 16874 16875 :=
  one (certified_pair (j:=16874) (d:=81) p4556519921 p4556520083 (by decide +kernel))
private theorem p10331 : Nat.Prime 10331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p1033 .nil))) (by decide +kernel)
private theorem p20663 : Nat.Prime 20663 :=
  certified_prime (a:=5) (f:=[(2, 1), (10331, 1)]) (.cons p2 (.cons p10331 .nil)) (by decide +kernel)
private theorem p4557059347 : Nat.Prime 4557059347 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (89, 1), (20663, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p89 (.cons p20663 .nil)))))) (by decide +kernel)
private theorem p13553 : Nat.Prime 13553 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p4557060721 : Nat.Prime 4557060721 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (467, 1), (13553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p467 (.cons p13553 .nil))))) (by decide +kernel)
private theorem row16875 : Covered 16875 16876 :=
  one (certified_pair (j:=16875) (d:=687) p4557059347 p4557060721 (by decide +kernel))
private theorem p12799 : Nat.Prime 12799 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 4), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p153589 : Nat.Prime 153589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (12799, 1)]) (.cons p2 (.cons p3 (.cons p12799 .nil))) (by decide +kernel)
private theorem p4557599987 : Nat.Prime 4557599987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (401, 1), (153589, 1)]) (.cons p2 (.cons p37 (.cons p401 (.cons p153589 .nil)))) (by decide +kernel)
private theorem p183301 : Nat.Prime 183301 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 .nil))))) (by decide +kernel)
private theorem p1099807 : Nat.Prime 1099807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (183301, 1)]) (.cons p2 (.cons p3 (.cons p183301 .nil))) (by decide +kernel)
private theorem p4557600209 : Nat.Prime 4557600209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (37, 1), (1099807, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p1099807 .nil)))) (by decide +kernel)
private theorem row16876 : Covered 16876 16877 :=
  one (certified_pair (j:=16876) (d:=111) p4557599987 p4557600209 (by decide +kernel))
private theorem p12161 : Nat.Prime 12161 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p2578133 : Nat.Prime 2578133 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (12161, 1)]) (.cons p2 (.cons p53 (.cons p12161 .nil))) (by decide +kernel)
private theorem p5156267 : Nat.Prime 5156267 :=
  certified_prime (a:=2) (f:=[(2, 1), (2578133, 1)]) (.cons p2 (.cons p2578133 .nil)) (by decide +kernel)
private theorem p4558140029 : Nat.Prime 4558140029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (5156267, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p5156267 .nil)))) (by decide +kernel)
private theorem p2453251 : Nat.Prime 2453251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (3271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3271 .nil)))) (by decide +kernel)
private theorem p4558140359 : Nat.Prime 4558140359 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (929, 1), (2453251, 1)]) (.cons p2 (.cons p929 (.cons p2453251 .nil))) (by decide +kernel)
private theorem row16877 : Covered 16877 16878 :=
  one (certified_pair (j:=16877) (d:=165) p4558140029 p4558140359 (by decide +kernel))
private theorem p6947 : Nat.Prime 6947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p23 (.cons p151 .nil))) (by decide +kernel)
private theorem p1722857 : Nat.Prime 1722857 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (6947, 1)]) (.cons p2 (.cons p31 (.cons p6947 .nil))) (by decide +kernel)
private theorem p4558679623 : Nat.Prime 4558679623 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (1722857, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1722857 .nil)))) (by decide +kernel)
private theorem p67777 : Nat.Prime 67777 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p353 .nil))) (by decide +kernel)
private theorem p4558681021 : Nat.Prime 4558681021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (59, 1), (67777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p59 (.cons p67777 .nil)))))) (by decide +kernel)
private theorem row16878 : Covered 16878 16879 :=
  one (certified_pair (j:=16878) (d:=699) p4558679623 p4558681021 (by decide +kernel))
private theorem p4559220167 : Nat.Prime 4559220167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (241, 1), (317, 1), (563, 1)]) (.cons p2 (.cons p53 (.cons p241 (.cons p317 (.cons p563 .nil))))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p11813 : Nat.Prime 11813 :=
  certified_prime (a:=2) (f:=[(2, 2), (2953, 1)]) (.cons p2 (.cons p2953 .nil)) (by decide +kernel)
private theorem p70879 : Nat.Prime 70879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11813, 1)]) (.cons p2 (.cons p3 (.cons p11813 .nil))) (by decide +kernel)
private theorem p4559220797 : Nat.Prime 4559220797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (1237, 1), (70879, 1)]) (.cons p2 (.cons p13 (.cons p1237 (.cons p70879 .nil)))) (by decide +kernel)
private theorem row16879 : Covered 16879 16880 :=
  one (certified_pair (j:=16879) (d:=315) p4559220167 p4559220797 (by decide +kernel))
private theorem p4559760449 : Nat.Prime 4559760449 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (19, 1), (53, 1), (139, 1), (509, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p139 (.cons p509 .nil))))) (by decide +kernel)
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p4559760899 : Nat.Prime 4559760899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (5021, 1), (5897, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p5021 (.cons p5897 .nil))))) (by decide +kernel)
private theorem row16880 : Covered 16880 16881 :=
  one (certified_pair (j:=16880) (d:=225) p4559760449 p4559760899 (by decide +kernel))
private theorem p39043 : Nat.Prime 39043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p4560300487 : Nat.Prime 4560300487 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (103, 1), (39043, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p39043 .nil))))) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p380025109 : Nat.Prime 380025109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (617, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p617 (.cons p1901 .nil)))) (by decide +kernel)
private theorem p4560301309 : Nat.Prime 4560301309 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (380025109, 1)]) (.cons p2 (.cons p3 (.cons p380025109 .nil))) (by decide +kernel)
private theorem row16881 : Covered 16881 16882 :=
  one (certified_pair (j:=16881) (d:=411) p4560300487 p4560301309 (by decide +kernel))
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p185099 : Nat.Prime 185099 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (4871, 1)]) (.cons p2 (.cons p19 (.cons p4871 .nil))) (by decide +kernel)
private theorem p41462177 : Nat.Prime 41462177 :=
  certified_prime (a:=6) (f:=[(2, 5), (7, 1), (185099, 1)]) (.cons p2 (.cons p7 (.cons p185099 .nil))) (by decide +kernel)
private theorem p4560839471 : Nat.Prime 4560839471 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (41462177, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41462177 .nil)))) (by decide +kernel)
private theorem p785269 : Nat.Prime 785269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p661 .nil)))) (by decide +kernel)
private theorem p9423229 : Nat.Prime 9423229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (785269, 1)]) (.cons p2 (.cons p3 (.cons p785269 .nil))) (by decide +kernel)
private theorem p4560842837 : Nat.Prime 4560842837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (9423229, 1)]) (.cons p2 (.cons p11 (.cons p9423229 .nil))) (by decide +kernel)
private theorem row16882 : Covered 16882 16883 :=
  one (certified_pair (j:=16882) (d:=1683) p4560839471 p4560842837 (by decide +kernel))
private theorem p727261 : Nat.Prime 727261 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p20363309 : Nat.Prime 20363309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (727261, 1)]) (.cons p2 (.cons p7 (.cons p727261 .nil))) (by decide +kernel)
private theorem p40726619 : Nat.Prime 40726619 :=
  certified_prime (a:=2) (f:=[(2, 1), (20363309, 1)]) (.cons p2 (.cons p20363309 .nil)) (by decide +kernel)
private theorem p325812953 : Nat.Prime 325812953 :=
  certified_prime (a:=3) (f:=[(2, 3), (40726619, 1)]) (.cons p2 (.cons p40726619 .nil)) (by decide +kernel)
private theorem p4561381343 : Nat.Prime 4561381343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (325812953, 1)]) (.cons p2 (.cons p7 (.cons p325812953 .nil))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p13829 : Nat.Prime 13829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3457, 1)]) (.cons p2 (.cons p3457 .nil)) (by decide +kernel)
private theorem p193607 : Nat.Prime 193607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13829, 1)]) (.cons p2 (.cons p7 (.cons p13829 .nil))) (by decide +kernel)
private theorem p7357067 : Nat.Prime 7357067 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (193607, 1)]) (.cons p2 (.cons p19 (.cons p193607 .nil))) (by decide +kernel)
private theorem p4561381541 : Nat.Prime 4561381541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (7357067, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p7357067 .nil)))) (by decide +kernel)
private theorem row16883 : Covered 16883 16884 :=
  one (certified_pair (j:=16883) (d:=99) p4561381343 p4561381541 (by decide +kernel))
private theorem p29527 : Nat.Prime 29527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p4561921501 : Nat.Prime 4561921501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (103, 1), (29527, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p29527 .nil))))) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p329143 : Nat.Prime 329143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (4987, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4987 .nil)))) (by decide +kernel)
private theorem p108617191 : Nat.Prime 108617191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (329143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p329143 .nil))))) (by decide +kernel)
private theorem p4561922023 : Nat.Prime 4561922023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (108617191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p108617191 .nil)))) (by decide +kernel)
private theorem row16884 : Covered 16884 16885 :=
  one (certified_pair (j:=16884) (d:=261) p4561921501 p4561922023 (by decide +kernel))
private theorem p15731 : Nat.Prime 15731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4562461931 : Nat.Prime 4562461931 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (97, 1), (15731, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p97 (.cons p15731 .nil)))))) (by decide +kernel)
private theorem p55049 : Nat.Prime 55049 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (983, 1)]) (.cons p2 (.cons p7 (.cons p983 .nil))) (by decide +kernel)
private theorem p4073627 : Nat.Prime 4073627 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (55049, 1)]) (.cons p2 (.cons p37 (.cons p55049 .nil))) (by decide +kernel)
private theorem p81472541 : Nat.Prime 81472541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4073627, 1)]) (.cons p2 (.cons p5 (.cons p4073627 .nil))) (by decide +kernel)
private theorem p4562462297 : Nat.Prime 4562462297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (81472541, 1)]) (.cons p2 (.cons p7 (.cons p81472541 .nil))) (by decide +kernel)
private theorem row16885 : Covered 16885 16886 :=
  one (certified_pair (j:=16885) (d:=183) p4562461931 p4562462297 (by decide +kernel))
private theorem p1140750577 : Nat.Prime 1140750577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2), (19, 1), (67, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p67 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p4563002309 : Nat.Prime 4563002309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1140750577, 1)]) (.cons p2 (.cons p1140750577 .nil)) (by decide +kernel)
private theorem p4563002687 : Nat.Prime 4563002687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 2), (3733, 1), (5051, 1)]) (.cons p2 (.cons p11 (.cons p3733 (.cons p5051 .nil)))) (by decide +kernel)
private theorem row16886 : Covered 16886 16887 :=
  one (certified_pair (j:=16886) (d:=189) p4563002309 p4563002687 (by decide +kernel))
private theorem p48017 : Nat.Prime 48017 :=
  certified_prime (a:=3) (f:=[(2, 4), (3001, 1)]) (.cons p2 (.cons p3001 .nil)) (by decide +kernel)
private theorem p864307 : Nat.Prime 864307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (48017, 1)]) (.cons p2 (.cons p3 (.cons p48017 .nil))) (by decide +kernel)
private theorem p3457229 : Nat.Prime 3457229 :=
  certified_prime (a:=2) (f:=[(2, 2), (864307, 1)]) (.cons p2 (.cons p864307 .nil)) (by decide +kernel)
private theorem p4563542281 : Nat.Prime 4563542281 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (3457229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3457229 .nil))))) (by decide +kernel)
private theorem p188779 : Nat.Prime 188779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p431 .nil)))) (by decide +kernel)
private theorem p4563543547 : Nat.Prime 4563543547 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (79, 1), (188779, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 (.cons p188779 .nil))))) (by decide +kernel)
private theorem row16887 : Covered 16887 16888 :=
  one (certified_pair (j:=16887) (d:=633) p4563542281 p4563543547 (by decide +kernel))
private theorem p155569 : Nat.Prime 155569 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p463 .nil)))) (by decide +kernel)
private theorem p4564083323 : Nat.Prime 4564083323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (14669, 1), (155569, 1)]) (.cons p2 (.cons p14669 (.cons p155569 .nil))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p26021 : Nat.Prime 26021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1301, 1)]) (.cons p2 (.cons p5 (.cons p1301 .nil))) (by decide +kernel)
private theorem p4564083401 : Nat.Prime 4564083401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (877, 1), (26021, 1)]) (.cons p2 (.cons p5 (.cons p877 (.cons p26021 .nil)))) (by decide +kernel)
private theorem row16888 : Covered 16888 16889 :=
  one (certified_pair (j:=16888) (d:=39) p4564083323 p4564083401 (by decide +kernel))
private theorem p21977 : Nat.Prime 21977 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (67, 1)]) (.cons p2 (.cons p41 (.cons p67 .nil))) (by decide +kernel)
private theorem p73622951 : Nat.Prime 73622951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (67, 1), (21977, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p21977 .nil)))) (by decide +kernel)
private theorem p4564622963 : Nat.Prime 4564622963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (73622951, 1)]) (.cons p2 (.cons p31 (.cons p73622951 .nil))) (by decide +kernel)
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p14717 : Nat.Prime 14717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (283, 1)]) (.cons p2 (.cons p13 (.cons p283 .nil))) (by decide +kernel)
private theorem p4564624721 : Nat.Prime 4564624721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (3877, 1), (14717, 1)]) (.cons p2 (.cons p5 (.cons p3877 (.cons p14717 .nil)))) (by decide +kernel)
private theorem row16889 : Covered 16889 16890 :=
  one (certified_pair (j:=16889) (d:=879) p4564622963 p4564624721 (by decide +kernel))
private theorem p6863 : Nat.Prime 6863 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p47 (.cons p73 .nil))) (by decide +kernel)
private theorem p713753 : Nat.Prime 713753 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (6863, 1)]) (.cons p2 (.cons p13 (.cons p6863 .nil))) (by decide +kernel)
private theorem p4565164189 : Nat.Prime 4565164189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (41, 1), (713753, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p713753 .nil))))) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p12899 : Nat.Prime 12899 :=
  certified_prime (a:=2) (f:=[(2, 1), (6449, 1)]) (.cons p2 (.cons p6449 .nil)) (by decide +kernel)
private theorem p2244427 : Nat.Prime 2244427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (12899, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p12899 .nil)))) (by decide +kernel)
private theorem p4565164519 : Nat.Prime 4565164519 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (113, 1), (2244427, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p2244427 .nil)))) (by decide +kernel)
private theorem row16890 : Covered 16890 16891 :=
  one (certified_pair (j:=16890) (d:=165) p4565164189 p4565164519 (by decide +kernel))
private theorem p7156277 : Nat.Prime 7156277 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (139, 1), (211, 1)]) (.cons p2 (.cons p61 (.cons p139 (.cons p211 .nil)))) (by decide +kernel)
private theorem p4565704727 : Nat.Prime 4565704727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (29, 1), (7156277, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p7156277 .nil)))) (by decide +kernel)
private theorem p316097 : Nat.Prime 316097 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (449, 1)]) (.cons p2 (.cons p11 (.cons p449 .nil))) (by decide +kernel)
private theorem p4565705069 : Nat.Prime 4565705069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (157, 1), (316097, 1)]) (.cons p2 (.cons p23 (.cons p157 (.cons p316097 .nil)))) (by decide +kernel)
private theorem row16891 : Covered 16891 16892 :=
  one (certified_pair (j:=16891) (d:=171) p4565704727 p4565705069 (by decide +kernel))
private theorem p23339 : Nat.Prime 23339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1667, 1)]) (.cons p2 (.cons p7 (.cons p1667 .nil))) (by decide +kernel)
private theorem p280069 : Nat.Prime 280069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (23339, 1)]) (.cons p2 (.cons p3 (.cons p23339 .nil))) (by decide +kernel)
private theorem p2283122489 : Nat.Prime 2283122489 :=
  certified_prime (a:=3) (f:=[(2, 3), (1019, 1), (280069, 1)]) (.cons p2 (.cons p1019 (.cons p280069 .nil))) (by decide +kernel)
private theorem p4566244979 : Nat.Prime 4566244979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2283122489, 1)]) (.cons p2 (.cons p2283122489 .nil)) (by decide +kernel)
private theorem p4196917 : Nat.Prime 4196917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (73, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p16787669 : Nat.Prime 16787669 :=
  certified_prime (a:=2) (f:=[(2, 2), (4196917, 1)]) (.cons p2 (.cons p4196917 .nil)) (by decide +kernel)
private theorem p4566245969 : Nat.Prime 4566245969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (17, 1), (16787669, 1)]) (.cons p2 (.cons p17 (.cons p16787669 .nil))) (by decide +kernel)
private theorem row16892 : Covered 16892 16893 :=
  one (certified_pair (j:=16892) (d:=495) p4566244979 p4566245969 (by decide +kernel))
private theorem p64301 : Nat.Prime 64301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (643, 1)]) (.cons p2 (.cons p5 (.cons p643 .nil))) (by decide +kernel)
private theorem p4566785623 : Nat.Prime 4566785623 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (89, 1), (64301, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p89 (.cons p64301 .nil)))))) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p8117 : Nat.Prime 8117 :=
  certified_prime (a:=2) (f:=[(2, 2), (2029, 1)]) (.cons p2 (.cons p2029 .nil)) (by decide +kernel)
private theorem p9377 : Nat.Prime 9377 :=
  certified_prime (a:=3) (f:=[(2, 5), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p4566786541 : Nat.Prime 4566786541 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (8117, 1), (9377, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8117 (.cons p9377 .nil))))) (by decide +kernel)
private theorem row16893 : Covered 16893 16894 :=
  one (certified_pair (j:=16893) (d:=459) p4566785623 p4566786541 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4567326707 : Nat.Prime 4567326707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (2591, 1), (38321, 1)]) (.cons p2 (.cons p23 (.cons p2591 (.cons p38321 .nil)))) (by decide +kernel)
private theorem p63421 : Nat.Prime 63421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p151 .nil))))) (by decide +kernel)
private theorem p4567326737 : Nat.Prime 4567326737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (643, 1), (63421, 1)]) (.cons p2 (.cons p7 (.cons p643 (.cons p63421 .nil)))) (by decide +kernel)
private theorem row16894 : Covered 16894 16895 :=
  one (certified_pair (j:=16894) (d:=15) p4567326707 p4567326737 (by decide +kernel))
private theorem p20809 : Nat.Prime 20809 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4567866827 : Nat.Prime 4567866827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (2677, 1), (20809, 1)]) (.cons p2 (.cons p41 (.cons p2677 (.cons p20809 .nil)))) (by decide +kernel)
private theorem p2429717 : Nat.Prime 2429717 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (16417, 1)]) (.cons p2 (.cons p37 (.cons p16417 .nil))) (by decide +kernel)
private theorem p4567867961 : Nat.Prime 4567867961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (47, 1), (2429717, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p2429717 .nil)))) (by decide +kernel)
private theorem row16895 : Covered 16895 16896 :=
  one (certified_pair (j:=16895) (d:=567) p4567866827 p4567867961 (by decide +kernel))

theorem block16384 : Covered 16384 16896 :=
  (join (join (join (join (join (join (join (join (join row16384 row16385) (join row16386 row16387)) (join (join row16388 row16389) (join row16390 row16391))) (join (join (join row16392 row16393) (join row16394 row16395)) (join (join row16396 row16397) (join row16398 row16399)))) (join (join (join (join row16400 row16401) (join row16402 row16403)) (join (join row16404 row16405) (join row16406 row16407))) (join (join (join row16408 row16409) (join row16410 row16411)) (join (join row16412 row16413) (join row16414 row16415))))) (join (join (join (join (join row16416 row16417) (join row16418 row16419)) (join (join row16420 row16421) (join row16422 row16423))) (join (join (join row16424 row16425) (join row16426 row16427)) (join (join row16428 row16429) (join row16430 row16431)))) (join (join (join (join row16432 row16433) (join row16434 row16435)) (join (join row16436 row16437) (join row16438 row16439))) (join (join (join row16440 row16441) (join row16442 row16443)) (join (join row16444 row16445) (join row16446 row16447)))))) (join (join (join (join (join (join row16448 row16449) (join row16450 row16451)) (join (join row16452 row16453) (join row16454 row16455))) (join (join (join row16456 row16457) (join row16458 row16459)) (join (join row16460 row16461) (join row16462 row16463)))) (join (join (join (join row16464 row16465) (join row16466 row16467)) (join (join row16468 row16469) (join row16470 row16471))) (join (join (join row16472 row16473) (join row16474 row16475)) (join (join row16476 row16477) (join row16478 row16479))))) (join (join (join (join (join row16480 row16481) (join row16482 row16483)) (join (join row16484 row16485) (join row16486 row16487))) (join (join (join row16488 row16489) (join row16490 row16491)) (join (join row16492 row16493) (join row16494 row16495)))) (join (join (join (join row16496 row16497) (join row16498 row16499)) (join (join row16500 row16501) (join row16502 row16503))) (join (join (join row16504 row16505) (join row16506 row16507)) (join (join row16508 row16509) (join row16510 row16511))))))) (join (join (join (join (join (join (join row16512 row16513) (join row16514 row16515)) (join (join row16516 row16517) (join row16518 row16519))) (join (join (join row16520 row16521) (join row16522 row16523)) (join (join row16524 row16525) (join row16526 row16527)))) (join (join (join (join row16528 row16529) (join row16530 row16531)) (join (join row16532 row16533) (join row16534 row16535))) (join (join (join row16536 row16537) (join row16538 row16539)) (join (join row16540 row16541) (join row16542 row16543))))) (join (join (join (join (join row16544 row16545) (join row16546 row16547)) (join (join row16548 row16549) (join row16550 row16551))) (join (join (join row16552 row16553) (join row16554 row16555)) (join (join row16556 row16557) (join row16558 row16559)))) (join (join (join (join row16560 row16561) (join row16562 row16563)) (join (join row16564 row16565) (join row16566 row16567))) (join (join (join row16568 row16569) (join row16570 row16571)) (join (join row16572 row16573) (join row16574 row16575)))))) (join (join (join (join (join (join row16576 row16577) (join row16578 row16579)) (join (join row16580 row16581) (join row16582 row16583))) (join (join (join row16584 row16585) (join row16586 row16587)) (join (join row16588 row16589) (join row16590 row16591)))) (join (join (join (join row16592 row16593) (join row16594 row16595)) (join (join row16596 row16597) (join row16598 row16599))) (join (join (join row16600 row16601) (join row16602 row16603)) (join (join row16604 row16605) (join row16606 row16607))))) (join (join (join (join (join row16608 row16609) (join row16610 row16611)) (join (join row16612 row16613) (join row16614 row16615))) (join (join (join row16616 row16617) (join row16618 row16619)) (join (join row16620 row16621) (join row16622 row16623)))) (join (join (join (join row16624 row16625) (join row16626 row16627)) (join (join row16628 row16629) (join row16630 row16631))) (join (join (join row16632 row16633) (join row16634 row16635)) (join (join row16636 row16637) (join row16638 row16639)))))))) (join (join (join (join (join (join (join (join row16640 row16641) (join row16642 row16643)) (join (join row16644 row16645) (join row16646 row16647))) (join (join (join row16648 row16649) (join row16650 row16651)) (join (join row16652 row16653) (join row16654 row16655)))) (join (join (join (join row16656 row16657) (join row16658 row16659)) (join (join row16660 row16661) (join row16662 row16663))) (join (join (join row16664 row16665) (join row16666 row16667)) (join (join row16668 row16669) (join row16670 row16671))))) (join (join (join (join (join row16672 row16673) (join row16674 row16675)) (join (join row16676 row16677) (join row16678 row16679))) (join (join (join row16680 row16681) (join row16682 row16683)) (join (join row16684 row16685) (join row16686 row16687)))) (join (join (join (join row16688 row16689) (join row16690 row16691)) (join (join row16692 row16693) (join row16694 row16695))) (join (join (join row16696 row16697) (join row16698 row16699)) (join (join row16700 row16701) (join row16702 row16703)))))) (join (join (join (join (join (join row16704 row16705) (join row16706 row16707)) (join (join row16708 row16709) (join row16710 row16711))) (join (join (join row16712 row16713) (join row16714 row16715)) (join (join row16716 row16717) (join row16718 row16719)))) (join (join (join (join row16720 row16721) (join row16722 row16723)) (join (join row16724 row16725) (join row16726 row16727))) (join (join (join row16728 row16729) (join row16730 row16731)) (join (join row16732 row16733) (join row16734 row16735))))) (join (join (join (join (join row16736 row16737) (join row16738 row16739)) (join (join row16740 row16741) (join row16742 row16743))) (join (join (join row16744 row16745) (join row16746 row16747)) (join (join row16748 row16749) (join row16750 row16751)))) (join (join (join (join row16752 row16753) (join row16754 row16755)) (join (join row16756 row16757) (join row16758 row16759))) (join (join (join row16760 row16761) (join row16762 row16763)) (join (join row16764 row16765) (join row16766 row16767))))))) (join (join (join (join (join (join (join row16768 row16769) (join row16770 row16771)) (join (join row16772 row16773) (join row16774 row16775))) (join (join (join row16776 row16777) (join row16778 row16779)) (join (join row16780 row16781) (join row16782 row16783)))) (join (join (join (join row16784 row16785) (join row16786 row16787)) (join (join row16788 row16789) (join row16790 row16791))) (join (join (join row16792 row16793) (join row16794 row16795)) (join (join row16796 row16797) (join row16798 row16799))))) (join (join (join (join (join row16800 row16801) (join row16802 row16803)) (join (join row16804 row16805) (join row16806 row16807))) (join (join (join row16808 row16809) (join row16810 row16811)) (join (join row16812 row16813) (join row16814 row16815)))) (join (join (join (join row16816 row16817) (join row16818 row16819)) (join (join row16820 row16821) (join row16822 row16823))) (join (join (join row16824 row16825) (join row16826 row16827)) (join (join row16828 row16829) (join row16830 row16831)))))) (join (join (join (join (join (join row16832 row16833) (join row16834 row16835)) (join (join row16836 row16837) (join row16838 row16839))) (join (join (join row16840 row16841) (join row16842 row16843)) (join (join row16844 row16845) (join row16846 row16847)))) (join (join (join (join row16848 row16849) (join row16850 row16851)) (join (join row16852 row16853) (join row16854 row16855))) (join (join (join row16856 row16857) (join row16858 row16859)) (join (join row16860 row16861) (join row16862 row16863))))) (join (join (join (join (join row16864 row16865) (join row16866 row16867)) (join (join row16868 row16869) (join row16870 row16871))) (join (join (join row16872 row16873) (join row16874 row16875)) (join (join row16876 row16877) (join row16878 row16879)))) (join (join (join (join row16880 row16881) (join row16882 row16883)) (join (join row16884 row16885) (join row16886 row16887))) (join (join (join row16888 row16889) (join row16890 row16891)) (join (join row16892 row16893) (join row16894 row16895)))))))))

end Erdos470PrimePairs.Finite
