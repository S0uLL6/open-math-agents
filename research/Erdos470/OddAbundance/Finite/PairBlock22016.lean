module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p44029 : Nat.Prime 44029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1223, 1)]) (.cons p2 (.cons p3 (.cons p1223 .nil))) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p44041 : Nat.Prime 44041 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p367 .nil)))) (by decide +kernel)
private theorem p7756324757 : Nat.Prime 7756324757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (44029, 1), (44041, 1)]) (.cons p2 (.cons p44029 (.cons p44041 .nil))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p7756325039 : Nat.Prime 7756325039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (859, 1), (3449, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p859 (.cons p3449 .nil)))))) (by decide +kernel)
private theorem row22016 : Covered 22016 22017 :=
  one (certified_pair (j:=22016) (d:=141) p7756324757 p7756325039 (by decide +kernel))
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p31859 : Nat.Prime 31859 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (937, 1)]) (.cons p2 (.cons p17 (.cons p937 .nil))) (by decide +kernel)
private theorem p7757029321 : Nat.Prime 7757029321 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (2029, 1), (31859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2029 (.cons p31859 .nil))))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p4639 : Nat.Prime 4639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p278689 : Nat.Prime 278689 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (2903, 1)]) (.cons p2 (.cons p3 (.cons p2903 .nil))) (by decide +kernel)
private theorem p7757029627 : Nat.Prime 7757029627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (4639, 1), (278689, 1)]) (.cons p2 (.cons p3 (.cons p4639 (.cons p278689 .nil)))) (by decide +kernel)
private theorem row22017 : Covered 22017 22018 :=
  one (certified_pair (j:=22017) (d:=153) p7757029321 p7757029627 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p66877 : Nat.Prime 66877 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (5573, 1)]) (.cons p2 (.cons p3 (.cons p5573 .nil))) (by decide +kernel)
private theorem p6687701 : Nat.Prime 6687701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (66877, 1)]) (.cons p2 (.cons p5 (.cons p66877 .nil))) (by decide +kernel)
private theorem p13375403 : Nat.Prime 13375403 :=
  certified_prime (a:=2) (f:=[(2, 1), (6687701, 1)]) (.cons p2 (.cons p6687701 .nil)) (by decide +kernel)
private theorem p26750807 : Nat.Prime 26750807 :=
  certified_prime (a:=5) (f:=[(2, 1), (13375403, 1)]) (.cons p2 (.cons p13375403 .nil)) (by decide +kernel)
private theorem p7757734031 : Nat.Prime 7757734031 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 1), (5, 1), (29, 1), (26750807, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p26750807 .nil)))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p7177 : Nat.Prime 7177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p270229 : Nat.Prime 270229 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (7, 1), (3217, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3217 .nil)))) (by decide +kernel)
private theorem p7757734133 : Nat.Prime 7757734133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7177, 1), (270229, 1)]) (.cons p2 (.cons p7177 (.cons p270229 .nil))) (by decide +kernel)
private theorem row22018 : Covered 22018 22019 :=
  one (certified_pair (j:=22018) (d:=51) p7757734031 p7757734133 (by decide +kernel))
private theorem p11831 : Nat.Prime 11831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p12611 : Nat.Prime 12611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p7758438533 : Nat.Prime 7758438533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (11831, 1), (12611, 1)]) (.cons p2 (.cons p13 (.cons p11831 (.cons p12611 .nil)))) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p40833889 : Nat.Prime 40833889 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (19, 1), (61, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 (.cons p367 .nil))))) (by decide +kernel)
private theorem p7758438911 : Nat.Prime 7758438911 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (40833889, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p40833889 .nil)))) (by decide +kernel)
private theorem row22019 : Covered 22019 22020 :=
  one (certified_pair (j:=22019) (d:=189) p7758438533 p7758438911 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p729791 : Nat.Prime 729791 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (19, 1), (23, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p167 .nil))))) (by decide +kernel)
private theorem p1459583 : Nat.Prime 1459583 :=
  certified_prime (a:=5) (f:=[(2, 1), (729791, 1)]) (.cons p2 (.cons p729791 .nil)) (by decide +kernel)
private theorem p7759143229 : Nat.Prime 7759143229 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (443, 1), (1459583, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p1459583 .nil)))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p531521 : Nat.Prime 531521 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p151 .nil)))) (by decide +kernel)
private theorem p7759143559 : Nat.Prime 7759143559 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (811, 1), (531521, 1)]) (.cons p2 (.cons p3 (.cons p811 (.cons p531521 .nil)))) (by decide +kernel)
private theorem row22020 : Covered 22020 22021 :=
  one (certified_pair (j:=22020) (d:=165) p7759143229 p7759143559 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p648383 : Nat.Prime 648383 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (1597, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p28528853 : Nat.Prime 28528853 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (648383, 1)]) (.cons p2 (.cons p11 (.cons p648383 .nil))) (by decide +kernel)
private theorem p7759848017 : Nat.Prime 7759848017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (17, 1), (28528853, 1)]) (.cons p2 (.cons p17 (.cons p28528853 .nil))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p7907 : Nat.Prime 7907 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p59 (.cons p67 .nil))) (by decide +kernel)
private theorem p585119 : Nat.Prime 585119 :=
  certified_prime (a:=13) (f:=[(2, 1), (37, 1), (7907, 1)]) (.cons p2 (.cons p37 (.cons p7907 .nil))) (by decide +kernel)
private theorem p7759848179 : Nat.Prime 7759848179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (349, 1), (585119, 1)]) (.cons p2 (.cons p19 (.cons p349 (.cons p585119 .nil)))) (by decide +kernel)
private theorem row22021 : Covered 22021 22022 :=
  one (certified_pair (j:=22021) (d:=81) p7759848017 p7759848179 (by decide +kernel))
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p784211 : Nat.Prime 784211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (659, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p659 .nil))))) (by decide +kernel)
private theorem p7760552057 : Nat.Prime 7760552057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1237, 1), (784211, 1)]) (.cons p2 (.cons p1237 (.cons p784211 .nil))) (by decide +kernel)
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8839 : Nat.Prime 8839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p7760553611 : Nat.Prime 7760553611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (4621, 1), (8839, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p4621 (.cons p8839 .nil))))) (by decide +kernel)
private theorem row22022 : Covered 22022 22023 :=
  one (certified_pair (j:=22022) (d:=777) p7760552057 p7760553611 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p11977249 : Nat.Prime 11977249 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (17, 1), (41, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p179 .nil))))) (by decide +kernel)
private theorem p7761257353 : Nat.Prime 7761257353 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 4), (11977249, 1)]) (.cons p2 (.cons p3 (.cons p11977249 .nil))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p13627 : Nat.Prime 13627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p7761257851 : Nat.Prime 7761257851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (3797, 1), (13627, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3797 (.cons p13627 .nil))))) (by decide +kernel)
private theorem row22023 : Covered 22023 22024 :=
  one (certified_pair (j:=22023) (d:=249) p7761257353 p7761257851 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p23981 : Nat.Prime 23981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p47963 : Nat.Prime 47963 :=
  certified_prime (a:=2) (f:=[(2, 1), (23981, 1)]) (.cons p2 (.cons p23981 .nil)) (by decide +kernel)
private theorem p575557 : Nat.Prime 575557 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (47963, 1)]) (.cons p2 (.cons p3 (.cons p47963 .nil))) (by decide +kernel)
private theorem p7761961703 : Nat.Prime 7761961703 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (11, 1), (613, 1), (575557, 1)]) (.cons p2 (.cons p11 (.cons p613 (.cons p575557 .nil)))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1338269 : Nat.Prime 1338269 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (2131, 1)]) (.cons p2 (.cons p157 (.cons p2131 .nil))) (by decide +kernel)
private theorem p2676539 : Nat.Prime 2676539 :=
  certified_prime (a:=2) (f:=[(2, 1), (1338269, 1)]) (.cons p2 (.cons p1338269 .nil)) (by decide +kernel)
private theorem p7761963101 : Nat.Prime 7761963101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (29, 1), (2676539, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p2676539 .nil)))) (by decide +kernel)
private theorem row22024 : Covered 22024 22025 :=
  one (certified_pair (j:=22024) (d:=699) p7761961703 p7761963101 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p601291 : Nat.Prime 601291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (17, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p131 .nil))))) (by decide +kernel)
private theorem p7762666811 : Nat.Prime 7762666811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (1291, 1), (601291, 1)]) (.cons p2 (.cons p5 (.cons p1291 (.cons p601291 .nil)))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p264829 : Nat.Prime 264829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p761 .nil)))) (by decide +kernel)
private theorem p970333457 : Nat.Prime 970333457 :=
  certified_prime (a:=3) (f:=[(2, 4), (229, 1), (264829, 1)]) (.cons p2 (.cons p229 (.cons p264829 .nil))) (by decide +kernel)
private theorem p7762667657 : Nat.Prime 7762667657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (970333457, 1)]) (.cons p2 (.cons p970333457 .nil)) (by decide +kernel)
private theorem row22025 : Covered 22025 22026 :=
  one (certified_pair (j:=22025) (d:=423) p7762666811 p7762667657 (by decide +kernel))
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p107824609 : Nat.Prime 107824609 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 4), (17, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2447 .nil)))) (by decide +kernel)
private theorem p7763371849 : Nat.Prime 7763371849 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (107824609, 1)]) (.cons p2 (.cons p3 (.cons p107824609 .nil))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p13807 : Nat.Prime 13807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p7763372347 : Nat.Prime 7763372347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (3023, 1), (13807, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p3023 (.cons p13807 .nil))))) (by decide +kernel)
private theorem row22026 : Covered 22026 22027 :=
  one (certified_pair (j:=22026) (d:=249) p7763371849 p7763372347 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p43019 : Nat.Prime 43019 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (157, 1)]) (.cons p2 (.cons p137 (.cons p157 .nil))) (by decide +kernel)
private theorem p1032457 : Nat.Prime 1032457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43019, 1)]) (.cons p2 (.cons p3 (.cons p43019 .nil))) (by decide +kernel)
private theorem p97050959 : Nat.Prime 97050959 :=
  certified_prime (a:=11) (f:=[(2, 1), (47, 1), (1032457, 1)]) (.cons p2 (.cons p47 (.cons p1032457 .nil))) (by decide +kernel)
private theorem p7764076721 : Nat.Prime 7764076721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (97050959, 1)]) (.cons p2 (.cons p5 (.cons p97050959 .nil))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p7764077267 : Nat.Prime 7764077267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (283, 1), (409, 1), (3049, 1)]) (.cons p2 (.cons p11 (.cons p283 (.cons p409 (.cons p3049 .nil))))) (by decide +kernel)
private theorem row22027 : Covered 22027 22028 :=
  one (certified_pair (j:=22027) (d:=273) p7764076721 p7764077267 (by decide +kernel))
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p144241 : Nat.Prime 144241 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p601 .nil)))) (by decide +kernel)
private theorem p1941195379 : Nat.Prime 1941195379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2243, 1), (144241, 1)]) (.cons p2 (.cons p3 (.cons p2243 (.cons p144241 .nil)))) (by decide +kernel)
private theorem p7764781517 : Nat.Prime 7764781517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1941195379, 1)]) (.cons p2 (.cons p1941195379 .nil)) (by decide +kernel)
private theorem p18131 : Nat.Prime 18131 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p29190911 : Nat.Prime 29190911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (18131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p18131 .nil))))) (by decide +kernel)
private theorem p7764782327 : Nat.Prime 7764782327 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (7, 1), (19, 1), (29190911, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29190911 .nil)))) (by decide +kernel)
private theorem row22028 : Covered 22028 22029 :=
  one (certified_pair (j:=22028) (d:=405) p7764781517 p7764782327 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p32356189 : Nat.Prime 32356189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (79, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p79 (.cons p367 .nil))))) (by decide +kernel)
private theorem p7765485361 : Nat.Prime 7765485361 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (32356189, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p32356189 .nil)))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p83813 : Nat.Prime 83813 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (911, 1)]) (.cons p2 (.cons p23 (.cons p911 .nil))) (by decide +kernel)
private theorem p167627 : Nat.Prime 167627 :=
  certified_prime (a:=2) (f:=[(2, 1), (83813, 1)]) (.cons p2 (.cons p83813 .nil)) (by decide +kernel)
private theorem p7765488403 : Nat.Prime 7765488403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1103, 1), (167627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1103 (.cons p167627 .nil))))) (by decide +kernel)
private theorem row22029 : Covered 22029 22030 :=
  one (certified_pair (j:=22029) (d:=1521) p7765485361 p7765488403 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p189901 : Nat.Prime 189901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 .nil)))) (by decide +kernel)
private theorem p54691489 : Nat.Prime 54691489 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (189901, 1)]) (.cons p2 (.cons p3 (.cons p189901 .nil))) (by decide +kernel)
private theorem p7766191439 : Nat.Prime 7766191439 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (71, 1), (54691489, 1)]) (.cons p2 (.cons p71 (.cons p54691489 .nil))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p7766192309 : Nat.Prime 7766192309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (73, 1), (199, 1), (313, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p73 (.cons p199 (.cons p313 .nil)))))) (by decide +kernel)
private theorem row22030 : Covered 22030 22031 :=
  one (certified_pair (j:=22030) (d:=435) p7766191439 p7766192309 (by decide +kernel))
private theorem p10529 : Nat.Prime 10529 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p21059 : Nat.Prime 21059 :=
  certified_prime (a:=2) (f:=[(2, 1), (10529, 1)]) (.cons p2 (.cons p10529 .nil)) (by decide +kernel)
private theorem p52479029 : Nat.Prime 52479029 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (89, 1), (21059, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p21059 .nil)))) (by decide +kernel)
private theorem p104958059 : Nat.Prime 104958059 :=
  certified_prime (a:=2) (f:=[(2, 1), (52479029, 1)]) (.cons p2 (.cons p52479029 .nil)) (by decide +kernel)
private theorem p7766896367 : Nat.Prime 7766896367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (104958059, 1)]) (.cons p2 (.cons p37 (.cons p104958059 .nil))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p1941724357 : Nat.Prime 1941724357 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (467, 1), (2423, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p467 (.cons p2423 .nil)))))) (by decide +kernel)
private theorem p7766897429 : Nat.Prime 7766897429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1941724357, 1)]) (.cons p2 (.cons p1941724357 .nil)) (by decide +kernel)
private theorem row22031 : Covered 22031 22032 :=
  one (certified_pair (j:=22031) (d:=531) p7766896367 p7766897429 (by decide +kernel))
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p12781 : Nat.Prime 12781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p7767601627 : Nat.Prime 7767601627 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (199, 1), (509, 1), (12781, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p509 (.cons p12781 .nil))))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p21576673 : Nat.Prime 21576673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (13, 1), (17, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p113 .nil))))) (by decide +kernel)
private theorem p7767602281 : Nat.Prime 7767602281 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (21576673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21576673 .nil)))) (by decide +kernel)
private theorem row22032 : Covered 22032 22033 :=
  one (certified_pair (j:=22032) (d:=327) p7767601627 p7767602281 (by decide +kernel))
private theorem p66749 : Nat.Prime 66749 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p133499 : Nat.Prime 133499 :=
  certified_prime (a:=2) (f:=[(2, 1), (66749, 1)]) (.cons p2 (.cons p66749 .nil)) (by decide +kernel)
private theorem p7768306811 : Nat.Prime 7768306811 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (23, 2), (133499, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p133499 .nil))))) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5813 : Nat.Prime 5813 :=
  certified_prime (a:=2) (f:=[(2, 2), (1453, 1)]) (.cons p2 (.cons p1453 .nil)) (by decide +kernel)
private theorem p88276219 : Nat.Prime 88276219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2531, 1), (5813, 1)]) (.cons p2 (.cons p3 (.cons p2531 (.cons p5813 .nil)))) (by decide +kernel)
private theorem p7768307273 : Nat.Prime 7768307273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (88276219, 1)]) (.cons p2 (.cons p11 (.cons p88276219 .nil))) (by decide +kernel)
private theorem row22033 : Covered 22033 22034 :=
  one (certified_pair (j:=22033) (d:=231) p7768306811 p7768307273 (by decide +kernel))
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p23687 : Nat.Prime 23687 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (911, 1)]) (.cons p2 (.cons p13 (.cons p911 .nil))) (by decide +kernel)
private theorem p142123 : Nat.Prime 142123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23687, 1)]) (.cons p2 (.cons p3 (.cons p23687 .nil))) (by decide +kernel)
private theorem p7769011673 : Nat.Prime 7769011673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (6833, 1), (142123, 1)]) (.cons p2 (.cons p6833 (.cons p142123 .nil))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8233 : Nat.Prime 8233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p32933 : Nat.Prime 32933 :=
  certified_prime (a:=2) (f:=[(2, 2), (8233, 1)]) (.cons p2 (.cons p8233 .nil)) (by decide +kernel)
private theorem p65867 : Nat.Prime 65867 :=
  certified_prime (a:=2) (f:=[(2, 1), (32933, 1)]) (.cons p2 (.cons p32933 .nil)) (by decide +kernel)
private theorem p7769012651 : Nat.Prime 7769012651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (337, 1), (65867, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p337 (.cons p65867 .nil))))) (by decide +kernel)
private theorem row22034 : Covered 22034 22035 :=
  one (certified_pair (j:=22034) (d:=489) p7769011673 p7769012651 (by decide +kernel))
private theorem p2877673 : Nat.Prime 2877673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (2447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2447 .nil)))) (by decide +kernel)
private theorem p431650951 : Nat.Prime 431650951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (2877673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2877673 .nil)))) (by decide +kernel)
private theorem p7769717119 : Nat.Prime 7769717119 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (431650951, 1)]) (.cons p2 (.cons p3 (.cons p431650951 .nil))) (by decide +kernel)
private theorem p848593 : Nat.Prime 848593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (71, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p83 .nil)))) (by decide +kernel)
private theorem p7769717509 : Nat.Prime 7769717509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (109, 1), (848593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p848593 .nil))))) (by decide +kernel)
private theorem row22035 : Covered 22035 22036 :=
  one (certified_pair (j:=22035) (d:=195) p7769717119 p7769717509 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p555030173 : Nat.Prime 555030173 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1), (563, 1), (1277, 1)]) (.cons p2 (.cons p193 (.cons p563 (.cons p1277 .nil)))) (by decide +kernel)
private theorem p7770422423 : Nat.Prime 7770422423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (555030173, 1)]) (.cons p2 (.cons p7 (.cons p555030173 .nil))) (by decide +kernel)
private theorem p250853 : Nat.Prime 250853 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2), (31, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p176600513 : Nat.Prime 176600513 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (250853, 1)]) (.cons p2 (.cons p11 (.cons p250853 .nil))) (by decide +kernel)
private theorem p7770422573 : Nat.Prime 7770422573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (176600513, 1)]) (.cons p2 (.cons p11 (.cons p176600513 .nil))) (by decide +kernel)
private theorem row22036 : Covered 22036 22037 :=
  one (certified_pair (j:=22036) (d:=75) p7770422423 p7770422573 (by decide +kernel))
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p93083 : Nat.Prime 93083 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (4231, 1)]) (.cons p2 (.cons p11 (.cons p4231 .nil))) (by decide +kernel)
private theorem p7771127339 : Nat.Prime 7771127339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 3), (19, 1), (93083, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p93083 .nil)))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p3611119 : Nat.Prime 3611119 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (7, 1), (127, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p677 .nil))))) (by decide +kernel)
private theorem p7771128089 : Nat.Prime 7771128089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (269, 1), (3611119, 1)]) (.cons p2 (.cons p269 (.cons p3611119 .nil))) (by decide +kernel)
private theorem row22037 : Covered 22037 22038 :=
  one (certified_pair (j:=22037) (d:=375) p7771127339 p7771128089 (by decide +kernel))
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p91457 : Nat.Prime 91457 :=
  certified_prime (a:=3) (f:=[(2, 6), (1429, 1)]) (.cons p2 (.cons p1429 .nil)) (by decide +kernel)
private theorem p7771832947 : Nat.Prime 7771832947 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (4721, 1), (91457, 1)]) (.cons p2 (.cons p3 (.cons p4721 (.cons p91457 .nil)))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p251809 : Nat.Prime 251809 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (43, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p61 .nil)))) (by decide +kernel)
private theorem p7771832977 : Nat.Prime 7771832977 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (643, 1), (251809, 1)]) (.cons p2 (.cons p3 (.cons p643 (.cons p251809 .nil)))) (by decide +kernel)
private theorem row22038 : Covered 22038 22039 :=
  one (certified_pair (j:=22038) (d:=15) p7771832947 p7771832977 (by decide +kernel))
private theorem p37571 : Nat.Prime 37571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (17, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p51719 : Nat.Prime 51719 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (1361, 1)]) (.cons p2 (.cons p19 (.cons p1361 .nil))) (by decide +kernel)
private theorem p7772538197 : Nat.Prime 7772538197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37571, 1), (51719, 1)]) (.cons p2 (.cons p37571 (.cons p51719 .nil))) (by decide +kernel)
private theorem p11731 : Nat.Prime 11731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p23663 : Nat.Prime 23663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11831, 1)]) (.cons p2 (.cons p11831 .nil)) (by decide +kernel)
private theorem p3886269143 : Nat.Prime 3886269143 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11731, 1), (23663, 1)]) (.cons p2 (.cons p7 (.cons p11731 (.cons p23663 .nil)))) (by decide +kernel)
private theorem p7772538287 : Nat.Prime 7772538287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3886269143, 1)]) (.cons p2 (.cons p3886269143 .nil)) (by decide +kernel)
private theorem row22039 : Covered 22039 22040 :=
  one (certified_pair (j:=22039) (d:=45) p7772538197 p7772538287 (by decide +kernel))
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p19530761 : Nat.Prime 19530761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (11909, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p11909 .nil)))) (by decide +kernel)
private theorem p7773242879 : Nat.Prime 7773242879 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (199, 1), (19530761, 1)]) (.cons p2 (.cons p199 (.cons p19530761 .nil))) (by decide +kernel)
private theorem p4637 : Nat.Prime 4637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p61 .nil))) (by decide +kernel)
private theorem p8731 : Nat.Prime 8731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1943311057 : Nat.Prime 1943311057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (4637, 1), (8731, 1)]) (.cons p2 (.cons p3 (.cons p4637 (.cons p8731 .nil)))) (by decide +kernel)
private theorem p7773244229 : Nat.Prime 7773244229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1943311057, 1)]) (.cons p2 (.cons p1943311057 .nil)) (by decide +kernel)
private theorem row22040 : Covered 22040 22041 :=
  one (certified_pair (j:=22040) (d:=675) p7773242879 p7773244229 (by decide +kernel))
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p7187 : Nat.Prime 7187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3593, 1)]) (.cons p2 (.cons p3593 .nil)) (by decide +kernel)
private theorem p7773947917 : Nat.Prime 7773947917 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (79, 1), (163, 1), (7187, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p163 (.cons p7187 .nil)))))) (by decide +kernel)
private theorem p8461 : Nat.Prime 8461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p153133 : Nat.Prime 153133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1823 .nil)))) (by decide +kernel)
private theorem p7773949879 : Nat.Prime 7773949879 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (8461, 1), (153133, 1)]) (.cons p2 (.cons p3 (.cons p8461 (.cons p153133 .nil)))) (by decide +kernel)
private theorem row22041 : Covered 22041 22042 :=
  one (certified_pair (j:=22041) (d:=981) p7773947917 p7773949879 (by decide +kernel))
private theorem p16333 : Nat.Prime 16333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p751319 : Nat.Prime 751319 :=
  certified_prime (a:=14) (f:=[(2, 1), (23, 1), (16333, 1)]) (.cons p2 (.cons p23 (.cons p16333 .nil))) (by decide +kernel)
private theorem p1502639 : Nat.Prime 1502639 :=
  certified_prime (a:=13) (f:=[(2, 1), (751319, 1)]) (.cons p2 (.cons p751319 .nil)) (by decide +kernel)
private theorem p7774654187 : Nat.Prime 7774654187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (199, 1), (1502639, 1)]) (.cons p2 (.cons p13 (.cons p199 (.cons p1502639 .nil)))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p38329 : Nat.Prime 38329 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p1597 .nil))) (by decide +kernel)
private theorem p7774654361 : Nat.Prime 7774654361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (461, 1), (38329, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p461 (.cons p38329 .nil))))) (by decide +kernel)
private theorem row22042 : Covered 22042 22043 :=
  one (certified_pair (j:=22042) (d:=87) p7774654187 p7774654361 (by decide +kernel))
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p10559 : Nat.Prime 10559 :=
  certified_prime (a:=23) (f:=[(2, 1), (5279, 1)]) (.cons p2 (.cons p5279 .nil)) (by decide +kernel)
private theorem p1034783 : Nat.Prime 1034783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (10559, 1)]) (.cons p2 (.cons p7 (.cons p10559 .nil))) (by decide +kernel)
private theorem p7775359463 : Nat.Prime 7775359463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (17, 2), (1034783, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p1034783 .nil)))) (by decide +kernel)
private theorem p126223 : Nat.Prime 126223 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (109, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p193 .nil)))) (by decide +kernel)
private theorem p504893 : Nat.Prime 504893 :=
  certified_prime (a:=2) (f:=[(2, 2), (126223, 1)]) (.cons p2 (.cons p126223 .nil)) (by decide +kernel)
private theorem p1009787 : Nat.Prime 1009787 :=
  certified_prime (a:=2) (f:=[(2, 1), (504893, 1)]) (.cons p2 (.cons p504893 .nil)) (by decide +kernel)
private theorem p7775359901 : Nat.Prime 7775359901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (1009787, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1009787 .nil))))) (by decide +kernel)
private theorem row22043 : Covered 22043 22044 :=
  one (certified_pair (j:=22043) (d:=219) p7775359463 p7775359901 (by decide +kernel))
private theorem p13367 : Nat.Prime 13367 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (163, 1)]) (.cons p2 (.cons p41 (.cons p163 .nil))) (by decide +kernel)
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p24239 : Nat.Prime 24239 :=
  certified_prime (a:=13) (f:=[(2, 1), (12119, 1)]) (.cons p2 (.cons p12119 .nil)) (by decide +kernel)
private theorem p7776065113 : Nat.Prime 7776065113 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (13367, 1), (24239, 1)]) (.cons p2 (.cons p3 (.cons p13367 (.cons p24239 .nil)))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7776065131 : Nat.Prime 7776065131 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (1567, 1), (3121, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p1567 (.cons p3121 .nil)))))) (by decide +kernel)
private theorem row22044 : Covered 22044 22045 :=
  one (certified_pair (j:=22044) (d:=9) p7776065113 p7776065131 (by decide +kernel))
private theorem p7237 : Nat.Prime 7237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p28949 : Nat.Prime 28949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7237, 1)]) (.cons p2 (.cons p7237 .nil)) (by decide +kernel)
private theorem p57899 : Nat.Prime 57899 :=
  certified_prime (a:=2) (f:=[(2, 1), (28949, 1)]) (.cons p2 (.cons p28949 .nil)) (by decide +kernel)
private theorem p1042183 : Nat.Prime 1042183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (57899, 1)]) (.cons p2 (.cons p3 (.cons p57899 .nil))) (by decide +kernel)
private theorem p7776769547 : Nat.Prime 7776769547 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (13, 1), (41, 1), (1042183, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p41 (.cons p1042183 .nil))))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1606771 : Nat.Prime 1606771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p541 .nil))))) (by decide +kernel)
private theorem p7776771641 : Nat.Prime 7776771641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 2), (1606771, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1606771 .nil)))) (by decide +kernel)
private theorem row22045 : Covered 22045 22046 :=
  one (certified_pair (j:=22045) (d:=1047) p7776769547 p7776771641 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p7777475963 : Nat.Prime 7777475963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (43, 1), (2039, 1), (2609, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p2039 (.cons p2609 .nil))))) (by decide +kernel)
private theorem p241117 : Nat.Prime 241117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1446703 : Nat.Prime 1446703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (241117, 1)]) (.cons p2 (.cons p3 (.cons p241117 .nil))) (by decide +kernel)
private theorem p8680219 : Nat.Prime 8680219 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (1446703, 1)]) (.cons p2 (.cons p3 (.cons p1446703 .nil))) (by decide +kernel)
private theorem p972184529 : Nat.Prime 972184529 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (8680219, 1)]) (.cons p2 (.cons p7 (.cons p8680219 .nil))) (by decide +kernel)
private theorem p7777476233 : Nat.Prime 7777476233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (972184529, 1)]) (.cons p2 (.cons p972184529 .nil)) (by decide +kernel)
private theorem row22046 : Covered 22046 22047 :=
  one (certified_pair (j:=22046) (d:=135) p7777475963 p7777476233 (by decide +kernel))
private theorem p7778181457 : Nat.Prime 7778181457 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 2), (59, 1), (449, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p449 (.cons p2039 .nil))))) (by decide +kernel)
private theorem p7778181811 : Nat.Prime 7778181811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 2), (37, 1), (47, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p37 (.cons p47 (.cons p59 .nil)))))))) (by decide +kernel)
private theorem row22047 : Covered 22047 22048 :=
  one (certified_pair (j:=22047) (d:=177) p7778181457 p7778181811 (by decide +kernel))
private theorem p390781 : Nat.Prime 390781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p167 .nil))))) (by decide +kernel)
private theorem p7778886587 : Nat.Prime 7778886587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (269, 1), (390781, 1)]) (.cons p2 (.cons p37 (.cons p269 (.cons p390781 .nil)))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p12037 : Nat.Prime 12037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p120371 : Nat.Prime 120371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (12037, 1)]) (.cons p2 (.cons p5 (.cons p12037 .nil))) (by decide +kernel)
private theorem p240743 : Nat.Prime 240743 :=
  certified_prime (a:=5) (f:=[(2, 1), (120371, 1)]) (.cons p2 (.cons p120371 .nil)) (by decide +kernel)
private theorem p7778887817 : Nat.Prime 7778887817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (577, 1), (240743, 1)]) (.cons p2 (.cons p7 (.cons p577 (.cons p240743 .nil)))) (by decide +kernel)
private theorem row22048 : Covered 22048 22049 :=
  one (certified_pair (j:=22048) (d:=615) p7778886587 p7778887817 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p145451 : Nat.Prime 145451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (2909, 1)]) (.cons p2 (.cons p5 (.cons p2909 .nil))) (by decide +kernel)
private theorem p7779592187 : Nat.Prime 7779592187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (569, 1), (145451, 1)]) (.cons p2 (.cons p47 (.cons p569 (.cons p145451 .nil)))) (by decide +kernel)
private theorem p7937 : Nat.Prime 7937 :=
  certified_prime (a:=3) (f:=[(2, 8), (31, 1)]) (.cons p2 (.cons p31 .nil)) (by decide +kernel)
private theorem p7779593417 : Nat.Prime 7779593417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (761, 1), (7937, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p761 (.cons p7937 .nil))))) (by decide +kernel)
private theorem row22049 : Covered 22049 22050 :=
  one (certified_pair (j:=22049) (d:=615) p7779592187 p7779593417 (by decide +kernel))
private theorem p21863 : Nat.Prime 21863 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (643, 1)]) (.cons p2 (.cons p17 (.cons p643 .nil))) (by decide +kernel)
private theorem p7780298359 : Nat.Prime 7780298359 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (229, 1), (21863, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p229 (.cons p21863 .nil)))))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p24013267 : Nat.Prime 24013267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1117, 1), (3583, 1)]) (.cons p2 (.cons p3 (.cons p1117 (.cons p3583 .nil)))) (by decide +kernel)
private theorem p7780298509 : Nat.Prime 7780298509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (24013267, 1)]) (.cons p2 (.cons p3 (.cons p24013267 .nil))) (by decide +kernel)
private theorem row22050 : Covered 22050 22051 :=
  one (certified_pair (j:=22050) (d:=75) p7780298359 p7780298509 (by decide +kernel))
private theorem p54251 : Nat.Prime 54251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p71713 : Nat.Prime 71713 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p7781003927 : Nat.Prime 7781003927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (54251, 1), (71713, 1)]) (.cons p2 (.cons p54251 (.cons p71713 .nil))) (by decide +kernel)
private theorem p213623 : Nat.Prime 213623 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (61, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p103 .nil)))) (by decide +kernel)
private theorem p67077623 : Nat.Prime 67077623 :=
  certified_prime (a:=5) (f:=[(2, 1), (157, 1), (213623, 1)]) (.cons p2 (.cons p157 (.cons p213623 .nil))) (by decide +kernel)
private theorem p7781004269 : Nat.Prime 7781004269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (67077623, 1)]) (.cons p2 (.cons p29 (.cons p67077623 .nil))) (by decide +kernel)
private theorem row22051 : Covered 22051 22052 :=
  one (certified_pair (j:=22051) (d:=171) p7781003927 p7781004269 (by decide +kernel))
private theorem p117071 : Nat.Prime 117071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p509 .nil)))) (by decide +kernel)
private theorem p7781709371 : Nat.Prime 7781709371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 2), (23, 1), (117071, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p117071 .nil))))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p262187 : Nat.Prime 262187 :=
  certified_prime (a:=2) (f:=[(2, 1), (337, 1), (389, 1)]) (.cons p2 (.cons p337 (.cons p389 .nil))) (by decide +kernel)
private theorem p138959111 : Nat.Prime 138959111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (53, 1), (262187, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p262187 .nil)))) (by decide +kernel)
private theorem p7781710217 : Nat.Prime 7781710217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (138959111, 1)]) (.cons p2 (.cons p7 (.cons p138959111 .nil))) (by decide +kernel)
private theorem row22052 : Covered 22052 22053 :=
  one (certified_pair (j:=22052) (d:=423) p7781709371 p7781710217 (by decide +kernel))
private theorem p6361 : Nat.Prime 6361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p38167 : Nat.Prime 38167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6361, 1)]) (.cons p2 (.cons p3 (.cons p6361 .nil))) (by decide +kernel)
private theorem p687007 : Nat.Prime 687007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (38167, 1)]) (.cons p2 (.cons p3 (.cons p38167 .nil))) (by decide +kernel)
private theorem p7782415297 : Nat.Prime 7782415297 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 6), (3, 1), (59, 1), (687007, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p687007 .nil)))) (by decide +kernel)
private theorem p132071 : Nat.Prime 132071 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (47, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p281 .nil)))) (by decide +kernel)
private theorem p7782415747 : Nat.Prime 7782415747 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (61, 1), (132071, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p61 (.cons p132071 .nil)))))) (by decide +kernel)
private theorem row22053 : Covered 22053 22054 :=
  one (certified_pair (j:=22053) (d:=225) p7782415297 p7782415747 (by decide +kernel))
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p13681 : Nat.Prime 13681 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7783120901 : Nat.Prime 7783120901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (5689, 1), (13681, 1)]) (.cons p2 (.cons p5 (.cons p5689 (.cons p13681 .nil)))) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p7783121663 : Nat.Prime 7783121663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (2851, 1), (3491, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p2851 (.cons p3491 .nil))))) (by decide +kernel)
private theorem row22054 : Covered 22054 22055 :=
  one (certified_pair (j:=22054) (d:=381) p7783120901 p7783121663 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p44371 : Nat.Prime 44371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p7783827047 : Nat.Prime 7783827047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (239, 1), (367, 1), (44371, 1)]) (.cons p2 (.cons p239 (.cons p367 (.cons p44371 .nil)))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p22063 : Nat.Prime 22063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3677, 1)]) (.cons p2 (.cons p3 (.cons p3677 .nil))) (by decide +kernel)
private theorem p11119753 : Nat.Prime 11119753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (22063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p22063 .nil)))) (by decide +kernel)
private theorem p7783827101 : Nat.Prime 7783827101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11119753, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11119753 .nil)))) (by decide +kernel)
private theorem row22055 : Covered 22055 22056 :=
  one (certified_pair (j:=22055) (d:=27) p7783827047 p7783827101 (by decide +kernel))
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p162829 : Nat.Prime 162829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4523, 1)]) (.cons p2 (.cons p3 (.cons p4523 .nil))) (by decide +kernel)
private theorem p1953949 : Nat.Prime 1953949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (162829, 1)]) (.cons p2 (.cons p3 (.cons p162829 .nil))) (by decide +kernel)
private theorem p7784532817 : Nat.Prime 7784532817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (83, 1), (1953949, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p1953949 .nil)))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p7784532979 : Nat.Prime 7784532979 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (41, 1), (1151, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p1151 (.cons p1447 .nil)))))) (by decide +kernel)
private theorem row22056 : Covered 22056 22057 :=
  one (certified_pair (j:=22056) (d:=81) p7784532817 p7784532979 (by decide +kernel))
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p10639 : Nat.Prime 10639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p16631 : Nat.Prime 16631 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p1663 .nil))) (by decide +kernel)
private theorem p7785237197 : Nat.Prime 7785237197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (10639, 1), (16631, 1)]) (.cons p2 (.cons p11 (.cons p10639 (.cons p16631 .nil)))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p19219 : Nat.Prime 19219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3203, 1)]) (.cons p2 (.cons p3 (.cons p3203 .nil))) (by decide +kernel)
private theorem p999389 : Nat.Prime 999389 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19219, 1)]) (.cons p2 (.cons p13 (.cons p19219 .nil))) (by decide +kernel)
private theorem p7785240311 : Nat.Prime 7785240311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (41, 1), (999389, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p41 (.cons p999389 .nil))))) (by decide +kernel)
private theorem row22057 : Covered 22057 22058 :=
  one (certified_pair (j:=22057) (d:=1557) p7785237197 p7785240311 (by decide +kernel))
private theorem p348989 : Nat.Prime 348989 :=
  certified_prime (a:=3) (f:=[(2, 2), (43, 1), (2029, 1)]) (.cons p2 (.cons p43 (.cons p2029 .nil))) (by decide +kernel)
private theorem p7785944591 : Nat.Prime 7785944591 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (23, 1), (97, 1), (348989, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p97 (.cons p348989 .nil))))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p10867 : Nat.Prime 10867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p1811 .nil))) (by decide +kernel)
private theorem p179119 : Nat.Prime 179119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (31, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p107 .nil)))) (by decide +kernel)
private theorem p7785944693 : Nat.Prime 7785944693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (10867, 1), (179119, 1)]) (.cons p2 (.cons p10867 (.cons p179119 .nil))) (by decide +kernel)
private theorem row22058 : Covered 22058 22059 :=
  one (certified_pair (j:=22058) (d:=51) p7785944591 p7785944693 (by decide +kernel))
private theorem p72223 : Nat.Prime 72223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (12037, 1)]) (.cons p2 (.cons p3 (.cons p12037 .nil))) (by decide +kernel)
private theorem p7786650523 : Nat.Prime 7786650523 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (151, 1), (72223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p151 (.cons p72223 .nil)))))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p29033 : Nat.Prime 29033 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (191, 1)]) (.cons p2 (.cons p19 (.cons p191 .nil))) (by decide +kernel)
private theorem p7786650601 : Nat.Prime 7786650601 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (149, 1), (29033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p29033 .nil))))) (by decide +kernel)
private theorem row22059 : Covered 22059 22060 :=
  one (certified_pair (j:=22059) (d:=39) p7786650523 p7786650601 (by decide +kernel))
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p5802799 : Nat.Prime 5802799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (241, 1), (4013, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p4013 .nil)))) (by decide +kernel)
private theorem p7787356259 : Nat.Prime 7787356259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (61, 1), (5802799, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p5802799 .nil)))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p625591 : Nat.Prime 625591 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p331 .nil))))) (by decide +kernel)
private theorem p7787356769 : Nat.Prime 7787356769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (389, 1), (625591, 1)]) (.cons p2 (.cons p389 (.cons p625591 .nil))) (by decide +kernel)
private theorem row22060 : Covered 22060 22061 :=
  one (certified_pair (j:=22060) (d:=255) p7787356259 p7787356769 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p581459 : Nat.Prime 581459 :=
  certified_prime (a:=2) (f:=[(2, 1), (307, 1), (947, 1)]) (.cons p2 (.cons p307 (.cons p947 .nil))) (by decide +kernel)
private theorem p7788061847 : Nat.Prime 7788061847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (181, 1), (581459, 1)]) (.cons p2 (.cons p37 (.cons p181 (.cons p581459 .nil)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p13381 : Nat.Prime 13381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p24251 : Nat.Prime 24251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p1947015787 : Nat.Prime 1947015787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13381, 1), (24251, 1)]) (.cons p2 (.cons p3 (.cons p13381 (.cons p24251 .nil)))) (by decide +kernel)
private theorem p7788063149 : Nat.Prime 7788063149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1947015787, 1)]) (.cons p2 (.cons p1947015787 .nil)) (by decide +kernel)
private theorem row22061 : Covered 22061 22062 :=
  one (certified_pair (j:=22061) (d:=651) p7788061847 p7788063149 (by decide +kernel))
private theorem p51925121 : Nat.Prime 51925121 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (13, 1), (79, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p7788768151 : Nat.Prime 7788768151 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (51925121, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p51925121 .nil)))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p7788768877 : Nat.Prime 7788768877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1), (449, 1), (3623, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p449 (.cons p3623 .nil)))))) (by decide +kernel)
private theorem row22062 : Covered 22062 22063 :=
  one (certified_pair (j:=22062) (d:=363) p7788768151 p7788768877 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p47491 : Nat.Prime 47491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p7789473821 : Nat.Prime 7789473821 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (5, 1), (59, 1), (139, 1), (47491, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p139 (.cons p47491 .nil))))) (by decide +kernel)
private theorem p14813 : Nat.Prime 14813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 2)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p37561 : Nat.Prime 37561 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 .nil)))) (by decide +kernel)
private theorem p7789475303 : Nat.Prime 7789475303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (14813, 1), (37561, 1)]) (.cons p2 (.cons p7 (.cons p14813 (.cons p37561 .nil)))) (by decide +kernel)
private theorem row22063 : Covered 22063 22064 :=
  one (certified_pair (j:=22063) (d:=741) p7789473821 p7789475303 (by decide +kernel))
private theorem p25969 : Nat.Prime 25969 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p7790180621 : Nat.Prime 7790180621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (283, 1), (25969, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p283 (.cons p25969 .nil))))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p354099121 : Nat.Prime 354099121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (59, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p59 (.cons p1471 .nil)))))) (by decide +kernel)
private theorem p7790180663 : Nat.Prime 7790180663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (354099121, 1)]) (.cons p2 (.cons p11 (.cons p354099121 .nil))) (by decide +kernel)
private theorem row22064 : Covered 22064 22065 :=
  one (certified_pair (j:=22064) (d:=21) p7790180621 p7790180663 (by decide +kernel))
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p7790886277 : Nat.Prime 7790886277 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (17, 2), (607, 1), (3701, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p607 (.cons p3701 .nil))))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p270799 : Nat.Prime 270799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (373, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p373 .nil)))) (by decide +kernel)
private theorem p7790887231 : Nat.Prime 7790887231 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (137, 1), (270799, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p137 (.cons p270799 .nil)))))) (by decide +kernel)
private theorem row22065 : Covered 22065 22066 :=
  one (certified_pair (j:=22065) (d:=477) p7790886277 p7790887231 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p7791591299 : Nat.Prime 7791591299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (233, 1), (367, 1), (1571, 1)]) (.cons p2 (.cons p29 (.cons p233 (.cons p367 (.cons p1571 .nil))))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p7791594497 : Nat.Prime 7791594497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 10), (7, 1), (17, 1), (43, 1), (1487, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p43 (.cons p1487 .nil))))) (by decide +kernel)
private theorem row22066 : Covered 22066 22067 :=
  one (certified_pair (j:=22066) (d:=1599) p7791591299 p7791594497 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p21559 : Nat.Prime 21559 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p3593 .nil))) (by decide +kernel)
private theorem p646771 : Nat.Prime 646771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (21559, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21559 .nil)))) (by decide +kernel)
private theorem p3880627 : Nat.Prime 3880627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (646771, 1)]) (.cons p2 (.cons p3 (.cons p646771 .nil))) (by decide +kernel)
private theorem p7792299017 : Nat.Prime 7792299017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (251, 1), (3880627, 1)]) (.cons p2 (.cons p251 (.cons p3880627 .nil))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p7792299131 : Nat.Prime 7792299131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (29, 1), (151, 1), (2311, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p151 (.cons p2311 .nil))))))) (by decide +kernel)
private theorem row22067 : Covered 22067 22068 :=
  one (certified_pair (j:=22067) (d:=57) p7792299017 p7792299131 (by decide +kernel))
private theorem p315251 : Nat.Prime 315251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (13, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p64941707 : Nat.Prime 64941707 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (315251, 1)]) (.cons p2 (.cons p103 (.cons p315251 .nil))) (by decide +kernel)
private theorem p7793004841 : Nat.Prime 7793004841 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (64941707, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p64941707 .nil)))) (by decide +kernel)
private theorem p5824369 : Nat.Prime 5824369 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (11, 1), (3677, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3677 .nil)))) (by decide +kernel)
private theorem p7793005723 : Nat.Prime 7793005723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (223, 1), (5824369, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p5824369 .nil)))) (by decide +kernel)
private theorem row22068 : Covered 22068 22069 :=
  one (certified_pair (j:=22068) (d:=441) p7793004841 p7793005723 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p7793711201 : Nat.Prime 7793711201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 2), (11, 1), (17, 1), (59, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p59 (.cons p883 .nil)))))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p435257 : Nat.Prime 435257 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (1327, 1)]) (.cons p2 (.cons p41 (.cons p1327 .nil))) (by decide +kernel)
private theorem p7793711843 : Nat.Prime 7793711843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (1279, 1), (435257, 1)]) (.cons p2 (.cons p7 (.cons p1279 (.cons p435257 .nil)))) (by decide +kernel)
private theorem row22069 : Covered 22069 22070 :=
  one (certified_pair (j:=22069) (d:=321) p7793711201 p7793711843 (by decide +kernel))
private theorem p5477 : Nat.Prime 5477 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8573 : Nat.Prime 8573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2143, 1)]) (.cons p2 (.cons p2143 .nil)) (by decide +kernel)
private theorem p7794417287 : Nat.Prime 7794417287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (5477, 1), (8573, 1)]) (.cons p2 (.cons p83 (.cons p5477 (.cons p8573 .nil)))) (by decide +kernel)
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p27947 : Nat.Prime 27947 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (157, 1)]) (.cons p2 (.cons p89 (.cons p157 .nil))) (by decide +kernel)
private theorem p7794418301 : Nat.Prime 7794418301 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (2789, 1), (27947, 1)]) (.cons p2 (.cons p5 (.cons p2789 (.cons p27947 .nil)))) (by decide +kernel)
private theorem row22070 : Covered 22070 22071 :=
  one (certified_pair (j:=22070) (d:=507) p7794417287 p7794418301 (by decide +kernel))
private theorem p36088537 : Nat.Prime 36088537 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (11, 1), (223, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p223 (.cons p613 .nil))))) (by decide +kernel)
private theorem p7795123993 : Nat.Prime 7795123993 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (36088537, 1)]) (.cons p2 (.cons p3 (.cons p36088537 .nil))) (by decide +kernel)
private theorem p84319 : Nat.Prime 84319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p47 .nil))))) (by decide +kernel)
private theorem p6070969 : Nat.Prime 6070969 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (84319, 1)]) (.cons p2 (.cons p3 (.cons p84319 .nil))) (by decide +kernel)
private theorem p1299187367 : Nat.Prime 1299187367 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (6070969, 1)]) (.cons p2 (.cons p107 (.cons p6070969 .nil))) (by decide +kernel)
private theorem p7795124203 : Nat.Prime 7795124203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1299187367, 1)]) (.cons p2 (.cons p3 (.cons p1299187367 .nil))) (by decide +kernel)
private theorem row22071 : Covered 22071 22072 :=
  one (certified_pair (j:=22071) (d:=105) p7795123993 p7795124203 (by decide +kernel))
private theorem p7795830407 : Nat.Prime 7795830407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 3), (191, 1), (1327, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p191 (.cons p1327 .nil))))) (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p305479 : Nat.Prime 305479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5657, 1)]) (.cons p2 (.cons p3 (.cons p5657 .nil))) (by decide +kernel)
private theorem p1221917 : Nat.Prime 1221917 :=
  certified_prime (a:=2) (f:=[(2, 2), (305479, 1)]) (.cons p2 (.cons p305479 .nil)) (by decide +kernel)
private theorem p7795830461 : Nat.Prime 7795830461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (29, 1), (1221917, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p1221917 .nil))))) (by decide +kernel)
private theorem row22072 : Covered 22072 22073 :=
  one (certified_pair (j:=22072) (d:=27) p7795830407 p7795830461 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p9859 : Nat.Prime 9859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p7796536637 : Nat.Prime 7796536637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (463, 1), (9859, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p463 (.cons p9859 .nil))))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p21859 : Nat.Prime 21859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3643, 1)]) (.cons p2 (.cons p3 (.cons p3643 .nil))) (by decide +kernel)
private theorem p7796536967 : Nat.Prime 7796536967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (139, 1), (1283, 1), (21859, 1)]) (.cons p2 (.cons p139 (.cons p1283 (.cons p21859 .nil)))) (by decide +kernel)
private theorem row22073 : Covered 22073 22074 :=
  one (certified_pair (j:=22073) (d:=165) p7796536637 p7796536967 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p14713 : Nat.Prime 14713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p613 .nil))) (by decide +kernel)
private theorem p20627627 : Nat.Prime 20627627 :=
  certified_prime (a:=2) (f:=[(2, 1), (701, 1), (14713, 1)]) (.cons p2 (.cons p701 (.cons p14713 .nil))) (by decide +kernel)
private theorem p7797243007 : Nat.Prime 7797243007 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (20627627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p20627627 .nil)))) (by decide +kernel)
private theorem p51349 : Nat.Prime 51349 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (11, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p389 .nil)))) (by decide +kernel)
private theorem p17561359 : Nat.Prime 17561359 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (19, 1), (51349, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p51349 .nil)))) (by decide +kernel)
private theorem p7797243397 : Nat.Prime 7797243397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (17561359, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p17561359 .nil)))) (by decide +kernel)
private theorem row22074 : Covered 22074 22075 :=
  one (certified_pair (j:=22074) (d:=195) p7797243007 p7797243397 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p138007 : Nat.Prime 138007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p41 .nil))))) (by decide +kernel)
private theorem p3864197 : Nat.Prime 3864197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (138007, 1)]) (.cons p2 (.cons p7 (.cons p138007 .nil))) (by decide +kernel)
private theorem p7797949547 : Nat.Prime 7797949547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1009, 1), (3864197, 1)]) (.cons p2 (.cons p1009 (.cons p3864197 .nil))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p29587 : Nat.Prime 29587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4931, 1)]) (.cons p2 (.cons p3 (.cons p4931 .nil))) (by decide +kernel)
private theorem p7797949721 : Nat.Prime 7797949721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (599, 1), (29587, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p599 (.cons p29587 .nil))))) (by decide +kernel)
private theorem row22075 : Covered 22075 22076 :=
  one (certified_pair (j:=22075) (d:=87) p7797949547 p7797949721 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p12281 : Nat.Prime 12281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p307 .nil))) (by decide +kernel)
private theorem p7798656059 : Nat.Prime 7798656059 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (17, 1), (19, 1), (983, 1), (12281, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p983 (.cons p12281 .nil))))) (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p8943413 : Nat.Prime 8943413 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (41, 1), (2371, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p2371 .nil)))) (by decide +kernel)
private theorem p7798656137 : Nat.Prime 7798656137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (109, 1), (8943413, 1)]) (.cons p2 (.cons p109 (.cons p8943413 .nil))) (by decide +kernel)
private theorem row22076 : Covered 22076 22077 :=
  one (certified_pair (j:=22076) (d:=39) p7798656059 p7798656137 (by decide +kernel))
private theorem p10847 : Nat.Prime 10847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p19973 : Nat.Prime 19973 :=
  certified_prime (a:=2) (f:=[(2, 2), (4993, 1)]) (.cons p2 (.cons p4993 .nil)) (by decide +kernel)
private theorem p119839 : Nat.Prime 119839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19973, 1)]) (.cons p2 (.cons p3 (.cons p19973 .nil))) (by decide +kernel)
private theorem p7799361799 : Nat.Prime 7799361799 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (10847, 1), (119839, 1)]) (.cons p2 (.cons p3 (.cons p10847 (.cons p119839 .nil)))) (by decide +kernel)
private theorem p9419521 : Nat.Prime 9419521 :=
  certified_prime (a:=14) (f:=[(2, 8), (3, 1), (5, 1), (11, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p223 .nil))))) (by decide +kernel)
private theorem p7799363389 : Nat.Prime 7799363389 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (23, 1), (9419521, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p9419521 .nil)))) (by decide +kernel)
private theorem row22077 : Covered 22077 22078 :=
  one (certified_pair (j:=22077) (d:=795) p7799361799 p7799363389 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p78157 : Nat.Prime 78157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p390003431 : Nat.Prime 390003431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (499, 1), (78157, 1)]) (.cons p2 (.cons p5 (.cons p499 (.cons p78157 .nil)))) (by decide +kernel)
private theorem p7800068621 : Nat.Prime 7800068621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (390003431, 1)]) (.cons p2 (.cons p5 (.cons p390003431 .nil))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p181981 : Nat.Prime 181981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p7800069623 : Nat.Prime 7800069623 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (739, 1), (181981, 1)]) (.cons p2 (.cons p29 (.cons p739 (.cons p181981 .nil)))) (by decide +kernel)
private theorem row22078 : Covered 22078 22079 :=
  one (certified_pair (j:=22078) (d:=501) p7800068621 p7800069623 (by decide +kernel))
private theorem p22189 : Nat.Prime 22189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 2)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p754427 : Nat.Prime 754427 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (22189, 1)]) (.cons p2 (.cons p17 (.cons p22189 .nil))) (by decide +kernel)
private theorem p7800775181 : Nat.Prime 7800775181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (47, 1), (754427, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 (.cons p754427 .nil))))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p7816409 : Nat.Prime 7816409 :=
  certified_prime (a:=3) (f:=[(2, 3), (751, 1), (1301, 1)]) (.cons p2 (.cons p751 (.cons p1301 .nil))) (by decide +kernel)
private theorem p7800776183 : Nat.Prime 7800776183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (499, 1), (7816409, 1)]) (.cons p2 (.cons p499 (.cons p7816409 .nil))) (by decide +kernel)
private theorem row22079 : Covered 22079 22080 :=
  one (certified_pair (j:=22079) (d:=501) p7800775181 p7800776183 (by decide +kernel))
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p207409 : Nat.Prime 207409 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (29, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p149 .nil)))) (by decide +kernel)
private theorem p7801482127 : Nat.Prime 7801482127 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (6269, 1), (207409, 1)]) (.cons p2 (.cons p3 (.cons p6269 (.cons p207409 .nil)))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p66373 : Nat.Prime 66373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5531, 1)]) (.cons p2 (.cons p3 (.cons p5531 .nil))) (by decide +kernel)
private theorem p7801482421 : Nat.Prime 7801482421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (653, 1), (66373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p653 (.cons p66373 .nil))))) (by decide +kernel)
private theorem row22080 : Covered 22080 22081 :=
  one (certified_pair (j:=22080) (d:=147) p7801482127 p7801482421 (by decide +kernel))
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p16391153 : Nat.Prime 16391153 :=
  certified_prime (a:=3) (f:=[(2, 4), (499, 1), (2053, 1)]) (.cons p2 (.cons p499 (.cons p2053 .nil))) (by decide +kernel)
private theorem p7802188829 : Nat.Prime 7802188829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (16391153, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p16391153 .nil)))) (by decide +kernel)
private theorem p41777 : Nat.Prime 41777 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (373, 1)]) (.cons p2 (.cons p7 (.cons p373 .nil))) (by decide +kernel)
private theorem p7802188967 : Nat.Prime 7802188967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (653, 1), (41777, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p653 (.cons p41777 .nil))))) (by decide +kernel)
private theorem row22081 : Covered 22081 22082 :=
  one (certified_pair (j:=22081) (d:=69) p7802188829 p7802188967 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p7802895239 : Nat.Prime 7802895239 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (31, 2), (41, 1), (83, 1), (1193, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p83 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p9802633 : Nat.Prime 9802633 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p37 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p7802895869 : Nat.Prime 7802895869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (199, 1), (9802633, 1)]) (.cons p2 (.cons p199 (.cons p9802633 .nil))) (by decide +kernel)
private theorem row22082 : Covered 22082 22083 :=
  one (certified_pair (j:=22082) (d:=315) p7802895239 p7802895869 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p22159 : Nat.Prime 22159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (1231, 1)]) (.cons p2 (.cons p3 (.cons p1231 .nil))) (by decide +kernel)
private theorem p29347 : Nat.Prime 29347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p73 .nil)))) (by decide +kernel)
private theorem p7803602077 : Nat.Prime 7803602077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (22159, 1), (29347, 1)]) (.cons p2 (.cons p3 (.cons p22159 (.cons p29347 .nil)))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p10573987 : Nat.Prime 10573987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (359, 1), (4909, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p4909 .nil)))) (by decide +kernel)
private theorem p7803602407 : Nat.Prime 7803602407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (41, 1), (10573987, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p10573987 .nil)))) (by decide +kernel)
private theorem row22083 : Covered 22083 22084 :=
  one (certified_pair (j:=22083) (d:=165) p7803602077 p7803602407 (by decide +kernel))
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p7835651 : Nat.Prime 7835651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (67, 1), (2339, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p2339 .nil)))) (by decide +kernel)
private theorem p47013907 : Nat.Prime 47013907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7835651, 1)]) (.cons p2 (.cons p3 (.cons p7835651 .nil))) (by decide +kernel)
private theorem p7804308563 : Nat.Prime 7804308563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (83, 1), (47013907, 1)]) (.cons p2 (.cons p83 (.cons p47013907 .nil))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p8291 : Nat.Prime 8291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p829 .nil))) (by decide +kernel)
private theorem p49747 : Nat.Prime 49747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8291, 1)]) (.cons p2 (.cons p3 (.cons p8291 .nil))) (by decide +kernel)
private theorem p7804309361 : Nat.Prime 7804309361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (53, 1), (49747, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p53 (.cons p49747 .nil))))) (by decide +kernel)
private theorem row22084 : Covered 22084 22085 :=
  one (certified_pair (j:=22084) (d:=399) p7804308563 p7804309361 (by decide +kernel))
private theorem p16729 : Nat.Prime 16729 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p116639 : Nat.Prime 116639 :=
  certified_prime (a:=19) (f:=[(2, 1), (29, 1), (2011, 1)]) (.cons p2 (.cons p29 (.cons p2011 .nil))) (by decide +kernel)
private theorem p3902507663 : Nat.Prime 3902507663 :=
  certified_prime (a:=5) (f:=[(2, 1), (16729, 1), (116639, 1)]) (.cons p2 (.cons p16729 (.cons p116639 .nil))) (by decide +kernel)
private theorem p7805015327 : Nat.Prime 7805015327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3902507663, 1)]) (.cons p2 (.cons p3902507663 .nil)) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p64451 : Nat.Prime 64451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1289, 1)]) (.cons p2 (.cons p5 (.cons p1289 .nil))) (by decide +kernel)
private theorem p7805016101 : Nat.Prime 7805016101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (173, 1), (64451, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p173 (.cons p64451 .nil))))) (by decide +kernel)
private theorem row22085 : Covered 22085 22086 :=
  one (certified_pair (j:=22085) (d:=387) p7805015327 p7805016101 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p15731 : Nat.Prime 15731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1300953701 : Nat.Prime 1300953701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (827, 1), (15731, 1)]) (.cons p2 (.cons p5 (.cons p827 (.cons p15731 .nil)))) (by decide +kernel)
private theorem p7805722207 : Nat.Prime 7805722207 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3, 1), (1300953701, 1)]) (.cons p2 (.cons p3 (.cons p1300953701 .nil))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p7805722789 : Nat.Prime 7805722789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 5), (17, 1), (227, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p227 (.cons p2081 .nil))))) (by decide +kernel)
private theorem row22086 : Covered 22086 22087 :=
  one (certified_pair (j:=22086) (d:=291) p7805722207 p7805722789 (by decide +kernel))
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p1397999 : Nat.Prime 1397999 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (61, 1), (1637, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p1637 .nil)))) (by decide +kernel)
private theorem p2795999 : Nat.Prime 2795999 :=
  certified_prime (a:=13) (f:=[(2, 1), (1397999, 1)]) (.cons p2 (.cons p1397999 .nil)) (by decide +kernel)
private theorem p7806429209 : Nat.Prime 7806429209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (349, 1), (2795999, 1)]) (.cons p2 (.cons p349 (.cons p2795999 .nil))) (by decide +kernel)
private theorem p538523 : Nat.Prime 538523 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 2), (509, 1)]) (.cons p2 (.cons p23 (.cons p509 .nil))) (by decide +kernel)
private theorem p975803677 : Nat.Prime 975803677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (151, 1), (538523, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p538523 .nil)))) (by decide +kernel)
private theorem p3903214709 : Nat.Prime 3903214709 :=
  certified_prime (a:=2) (f:=[(2, 2), (975803677, 1)]) (.cons p2 (.cons p975803677 .nil)) (by decide +kernel)
private theorem p7806429419 : Nat.Prime 7806429419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3903214709, 1)]) (.cons p2 (.cons p3903214709 .nil)) (by decide +kernel)
private theorem row22087 : Covered 22087 22088 :=
  one (certified_pair (j:=22087) (d:=105) p7806429209 p7806429419 (by decide +kernel))
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p8513 : Nat.Prime 8513 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p7807136093 : Nat.Prime 7807136093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (4679, 1), (8513, 1)]) (.cons p2 (.cons p7 (.cons p4679 (.cons p8513 .nil)))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p23017 : Nat.Prime 23017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p7807136231 : Nat.Prime 7807136231 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (107, 1), (317, 1), (23017, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p317 (.cons p23017 .nil))))) (by decide +kernel)
private theorem row22088 : Covered 22088 22089 :=
  one (certified_pair (j:=22088) (d:=69) p7807136093 p7807136231 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p100100537 : Nat.Prime 100100537 :=
  certified_prime (a:=3) (f:=[(2, 3), (1741, 1), (7187, 1)]) (.cons p2 (.cons p1741 (.cons p7187 .nil))) (by decide +kernel)
private theorem p7807841887 : Nat.Prime 7807841887 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (100100537, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p100100537 .nil)))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p7807844197 : Nat.Prime 7807844197 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (43, 1), (67, 1), (83, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p67 (.cons p83 (.cons p907 .nil)))))) (by decide +kernel)
private theorem row22089 : Covered 22089 22090 :=
  one (certified_pair (j:=22089) (d:=1155) p7807841887 p7807844197 (by decide +kernel))
private theorem p31121 : Nat.Prime 31121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p389 .nil))) (by decide +kernel)
private theorem p186727 : Nat.Prime 186727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31121, 1)]) (.cons p2 (.cons p3 (.cons p31121 .nil))) (by decide +kernel)
private theorem p7808549687 : Nat.Prime 7808549687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (103, 1), (186727, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p103 (.cons p186727 .nil))))) (by decide +kernel)
private theorem p18287 : Nat.Prime 18287 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (223, 1)]) (.cons p2 (.cons p41 (.cons p223 .nil))) (by decide +kernel)
private theorem p6400451 : Nat.Prime 6400451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (18287, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p18287 .nil)))) (by decide +kernel)
private theorem p7808550221 : Nat.Prime 7808550221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (61, 1), (6400451, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p6400451 .nil)))) (by decide +kernel)
private theorem row22090 : Covered 22090 22091 :=
  one (certified_pair (j:=22090) (d:=267) p7808549687 p7808550221 (by decide +kernel))
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p12929233 : Nat.Prime 12929233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (31, 1), (8689, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p8689 .nil)))) (by decide +kernel)
private theorem p7809256733 : Nat.Prime 7809256733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (151, 1), (12929233, 1)]) (.cons p2 (.cons p151 (.cons p12929233 .nil))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p15859 : Nat.Prime 15859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (881, 1)]) (.cons p2 (.cons p3 (.cons p881 .nil))) (by decide +kernel)
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p246209 : Nat.Prime 246209 :=
  certified_prime (a:=3) (f:=[(2, 6), (3847, 1)]) (.cons p2 (.cons p3847 .nil)) (by decide +kernel)
private theorem p7809257063 : Nat.Prime 7809257063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (15859, 1), (246209, 1)]) (.cons p2 (.cons p15859 (.cons p246209 .nil))) (by decide +kernel)
private theorem row22091 : Covered 22091 22092 :=
  one (certified_pair (j:=22091) (d:=165) p7809256733 p7809257063 (by decide +kernel))
private theorem p6412121 : Nat.Prime 6412121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (13, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p19 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p7809963379 : Nat.Prime 7809963379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (6412121, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p6412121 .nil))))) (by decide +kernel)
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p36457 : Nat.Prime 36457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7809964369 : Nat.Prime 7809964369 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 4), (3, 1), (4463, 1), (36457, 1)]) (.cons p2 (.cons p3 (.cons p4463 (.cons p36457 .nil)))) (by decide +kernel)
private theorem row22092 : Covered 22092 22093 :=
  one (certified_pair (j:=22092) (d:=495) p7809963379 p7809964369 (by decide +kernel))
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p11437 : Nat.Prime 11437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p953 .nil))) (by decide +kernel)
private theorem p7810670411 : Nat.Prime 7810670411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (2203, 1), (11437, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p2203 (.cons p11437 .nil))))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p10463 : Nat.Prime 10463 :=
  certified_prime (a:=5) (f:=[(2, 1), (5231, 1)]) (.cons p2 (.cons p5231 .nil)) (by decide +kernel)
private theorem p7810671353 : Nat.Prime 7810671353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (499, 1), (10463, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p499 (.cons p10463 .nil))))) (by decide +kernel)
private theorem row22093 : Covered 22093 22094 :=
  one (certified_pair (j:=22093) (d:=471) p7810670411 p7810671353 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p7811377883 : Nat.Prime 7811377883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 2), (29, 2), (5483, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p5483 .nil))))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p195284449 : Nat.Prime 195284449 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (491, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p491 (.cons p1381 .nil)))) (by decide +kernel)
private theorem p7811377961 : Nat.Prime 7811377961 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (195284449, 1)]) (.cons p2 (.cons p5 (.cons p195284449 .nil))) (by decide +kernel)
private theorem row22094 : Covered 22094 22095 :=
  one (certified_pair (j:=22094) (d:=39) p7811377883 p7811377961 (by decide +kernel))
private theorem p112291 : Nat.Prime 112291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p197 .nil))))) (by decide +kernel)
private theorem p7812084871 : Nat.Prime 7812084871 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (773, 1), (112291, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p773 (.cons p112291 .nil))))) (by decide +kernel)
private theorem p4789 : Nat.Prime 4789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p59182463 : Nat.Prime 59182463 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (167, 1), (4789, 1)]) (.cons p2 (.cons p37 (.cons p167 (.cons p4789 .nil)))) (by decide +kernel)
private theorem p7812085117 : Nat.Prime 7812085117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59182463, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59182463 .nil)))) (by decide +kernel)
private theorem row22095 : Covered 22095 22096 :=
  one (certified_pair (j:=22095) (d:=123) p7812084871 p7812085117 (by decide +kernel))
private theorem p494731 : Nat.Prime 494731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p239 .nil))))) (by decide +kernel)
private theorem p83114809 : Nat.Prime 83114809 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (494731, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p494731 .nil)))) (by decide +kernel)
private theorem p7812792047 : Nat.Prime 7812792047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (47, 1), (83114809, 1)]) (.cons p2 (.cons p47 (.cons p83114809 .nil))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p121687 : Nat.Prime 121687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p7812792149 : Nat.Prime 7812792149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (2293, 1), (121687, 1)]) (.cons p2 (.cons p7 (.cons p2293 (.cons p121687 .nil)))) (by decide +kernel)
private theorem row22096 : Covered 22096 22097 :=
  one (certified_pair (j:=22096) (d:=51) p7812792047 p7812792149 (by decide +kernel))
private theorem p453851 : Nat.Prime 453851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p313 .nil)))) (by decide +kernel)
private theorem p7813498817 : Nat.Prime 7813498817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (269, 1), (453851, 1)]) (.cons p2 (.cons p269 (.cons p453851 .nil))) (by decide +kernel)
private theorem p171161 : Nat.Prime 171161 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p389 .nil)))) (by decide +kernel)
private theorem p7813499651 : Nat.Prime 7813499651 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (83, 1), (171161, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p171161 .nil))))) (by decide +kernel)
private theorem row22097 : Covered 22097 22098 :=
  one (certified_pair (j:=22097) (d:=417) p7813498817 p7813499651 (by decide +kernel))
private theorem p133631 : Nat.Prime 133631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p83 .nil))))) (by decide +kernel)
private theorem p7814206357 : Nat.Prime 7814206357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (443, 1), (133631, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p443 (.cons p133631 .nil))))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p7451 : Nat.Prime 7451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p149 .nil))) (by decide +kernel)
private theorem p7814206447 : Nat.Prime 7814206447 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (1697, 1), (7451, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p1697 (.cons p7451 .nil))))) (by decide +kernel)
private theorem row22098 : Covered 22098 22099 :=
  one (certified_pair (j:=22098) (d:=45) p7814206357 p7814206447 (by decide +kernel))
private theorem p467399 : Nat.Prime 467399 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (59, 1), (233, 1)]) (.cons p2 (.cons p17 (.cons p59 (.cons p233 .nil)))) (by decide +kernel)
private theorem p3739193 : Nat.Prime 3739193 :=
  certified_prime (a:=3) (f:=[(2, 3), (467399, 1)]) (.cons p2 (.cons p467399 .nil)) (by decide +kernel)
private theorem p7814913371 : Nat.Prime 7814913371 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (3739193, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p3739193 .nil))))) (by decide +kernel)
private theorem p80513 : Nat.Prime 80513 :=
  certified_prime (a:=3) (f:=[(2, 7), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p7814913833 : Nat.Prime 7814913833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (1103, 1), (80513, 1)]) (.cons p2 (.cons p11 (.cons p1103 (.cons p80513 .nil)))) (by decide +kernel)
private theorem row22099 : Covered 22099 22100 :=
  one (certified_pair (j:=22099) (d:=231) p7814913371 p7814913833 (by decide +kernel))
private theorem p5169061 : Nat.Prime 5169061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (47, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 .nil))))) (by decide +kernel)
private theorem p1953905059 : Nat.Prime 1953905059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (5169061, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5169061 .nil)))) (by decide +kernel)
private theorem p7815620237 : Nat.Prime 7815620237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1953905059, 1)]) (.cons p2 (.cons p1953905059 .nil)) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p781562143 : Nat.Prime 781562143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (31, 1), (541, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p541 (.cons p863 .nil))))) (by decide +kernel)
private theorem p7815621431 : Nat.Prime 7815621431 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (781562143, 1)]) (.cons p2 (.cons p5 (.cons p781562143 .nil))) (by decide +kernel)
private theorem row22100 : Covered 22100 22101 :=
  one (certified_pair (j:=22100) (d:=597) p7815620237 p7815621431 (by decide +kernel))
private theorem p7369 : Nat.Prime 7369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p7816327777 : Nat.Prime 7816327777 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 5), (3, 2), (29, 1), (127, 1), (7369, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p127 (.cons p7369 .nil))))) (by decide +kernel)
private theorem p7816328419 : Nat.Prime 7816328419 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (197, 1), (241, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p197 (.cons p241 (.cons p1193 .nil)))))) (by decide +kernel)
private theorem row22101 : Covered 22101 22102 :=
  one (certified_pair (j:=22101) (d:=321) p7816327777 p7816328419 (by decide +kernel))
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p1902881 : Nat.Prime 1902881 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (1699, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1699 .nil)))) (by decide +kernel)
private theorem p49474907 : Nat.Prime 49474907 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1902881, 1)]) (.cons p2 (.cons p13 (.cons p1902881 .nil))) (by decide +kernel)
private theorem p7817035307 : Nat.Prime 7817035307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (79, 1), (49474907, 1)]) (.cons p2 (.cons p79 (.cons p49474907 .nil))) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p10285573 : Nat.Prime 10285573 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (67, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p1163 .nil))))) (by decide +kernel)
private theorem p7817035481 : Nat.Prime 7817035481 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (10285573, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p10285573 .nil)))) (by decide +kernel)
private theorem row22102 : Covered 22102 22103 :=
  one (certified_pair (j:=22102) (d:=87) p7817035307 p7817035481 (by decide +kernel))
private theorem p27920509 : Nat.Prime 27920509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (11, 2), (41, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p41 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p7817742521 : Nat.Prime 7817742521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (27920509, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p27920509 .nil)))) (by decide +kernel)
private theorem p789671 : Nat.Prime 789671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p389 .nil))))) (by decide +kernel)
private theorem p355351951 : Nat.Prime 355351951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (789671, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p789671 .nil)))) (by decide +kernel)
private theorem p7817742923 : Nat.Prime 7817742923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (355351951, 1)]) (.cons p2 (.cons p11 (.cons p355351951 .nil))) (by decide +kernel)
private theorem row22103 : Covered 22103 22104 :=
  one (certified_pair (j:=22103) (d:=201) p7817742521 p7817742923 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p1376003 : Nat.Prime 1376003 :=
  certified_prime (a:=2) (f:=[(2, 1), (397, 1), (1733, 1)]) (.cons p2 (.cons p397 (.cons p1733 .nil))) (by decide +kernel)
private theorem p7818449047 : Nat.Prime 7818449047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (947, 1), (1376003, 1)]) (.cons p2 (.cons p3 (.cons p947 (.cons p1376003 .nil)))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p24391 : Nat.Prime 24391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 .nil)))) (by decide +kernel)
private theorem p146347 : Nat.Prime 146347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (24391, 1)]) (.cons p2 (.cons p3 (.cons p24391 .nil))) (by decide +kernel)
private theorem p878083 : Nat.Prime 878083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (146347, 1)]) (.cons p2 (.cons p3 (.cons p146347 .nil))) (by decide +kernel)
private theorem p93076799 : Nat.Prime 93076799 :=
  certified_prime (a:=7) (f:=[(2, 1), (53, 1), (878083, 1)]) (.cons p2 (.cons p53 (.cons p878083 .nil))) (by decide +kernel)
private theorem p7818451117 : Nat.Prime 7818451117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (93076799, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p93076799 .nil)))) (by decide +kernel)
private theorem row22104 : Covered 22104 22105 :=
  one (certified_pair (j:=22104) (d:=1035) p7818449047 p7818451117 (by decide +kernel))
private theorem p7069 : Nat.Prime 7069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p28277 : Nat.Prime 28277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7069, 1)]) (.cons p2 (.cons p7069 .nil)) (by decide +kernel)
private theorem p17531741 : Nat.Prime 17531741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (28277, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p28277 .nil)))) (by decide +kernel)
private theorem p7819156487 : Nat.Prime 7819156487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (223, 1), (17531741, 1)]) (.cons p2 (.cons p223 (.cons p17531741 .nil))) (by decide +kernel)
private theorem p7819158461 : Nat.Prime 7819158461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (233, 1), (467, 1), (3593, 1)]) (.cons p2 (.cons p5 (.cons p233 (.cons p467 (.cons p3593 .nil))))) (by decide +kernel)
private theorem row22105 : Covered 22105 22106 :=
  one (certified_pair (j:=22105) (d:=987) p7819156487 p7819158461 (by decide +kernel))
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p7819864823 : Nat.Prime 7819864823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (11, 2), (433, 1), (1523, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p433 (.cons p1523 .nil))))) (by decide +kernel)
private theorem p1150657 : Nat.Prime 1150657 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (13, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p461 .nil)))) (by decide +kernel)
private theorem p7819864973 : Nat.Prime 7819864973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1699, 1), (1150657, 1)]) (.cons p2 (.cons p1699 (.cons p1150657 .nil))) (by decide +kernel)
private theorem row22106 : Covered 22106 22107 :=
  one (certified_pair (j:=22106) (d:=75) p7819864823 p7819864973 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p325857167 : Nat.Prime 325857167 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (383, 1), (14669, 1)]) (.cons p2 (.cons p29 (.cons p383 (.cons p14669 .nil)))) (by decide +kernel)
private theorem p7820572009 : Nat.Prime 7820572009 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (325857167, 1)]) (.cons p2 (.cons p3 (.cons p325857167 .nil))) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p94513 : Nat.Prime 94513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 .nil)))) (by decide +kernel)
private theorem p7820572699 : Nat.Prime 7820572699 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (4597, 1), (94513, 1)]) (.cons p2 (.cons p3 (.cons p4597 (.cons p94513 .nil)))) (by decide +kernel)
private theorem row22107 : Covered 22107 22108 :=
  one (certified_pair (j:=22107) (d:=345) p7820572009 p7820572699 (by decide +kernel))
private theorem p909451 : Nat.Prime 909451 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 2), (43, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p47 .nil))))) (by decide +kernel)
private theorem p9094511 : Nat.Prime 9094511 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (909451, 1)]) (.cons p2 (.cons p5 (.cons p909451 .nil))) (by decide +kernel)
private theorem p7821279461 : Nat.Prime 7821279461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (9094511, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p9094511 .nil)))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p621427 : Nat.Prime 621427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (31, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p257 .nil))))) (by decide +kernel)
private theorem p7821280223 : Nat.Prime 7821280223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (31, 1), (621427, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p31 (.cons p621427 .nil))))) (by decide +kernel)
private theorem row22108 : Covered 22108 22109 :=
  one (certified_pair (j:=22108) (d:=381) p7821279461 p7821280223 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p9091 : Nat.Prime 9091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p7821987311 : Nat.Prime 7821987311 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (139, 1), (619, 1), (9091, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p619 (.cons p9091 .nil))))) (by decide +kernel)
private theorem p9277 : Nat.Prime 9277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p55663 : Nat.Prime 55663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9277, 1)]) (.cons p2 (.cons p3 (.cons p9277 .nil))) (by decide +kernel)
private theorem p7821987413 : Nat.Prime 7821987413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (43, 2), (55663, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p55663 .nil)))) (by decide +kernel)
private theorem row22109 : Covered 22109 22110 :=
  one (certified_pair (j:=22109) (d:=51) p7821987311 p7821987413 (by decide +kernel))
private theorem p121883 : Nat.Prime 121883 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (409, 1)]) (.cons p2 (.cons p149 (.cons p409 .nil))) (by decide +kernel)
private theorem p7822694707 : Nat.Prime 7822694707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (563, 1), (121883, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p563 (.cons p121883 .nil))))) (by decide +kernel)
private theorem p98473 : Nat.Prime 98473 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p373 .nil)))) (by decide +kernel)
private theorem p7822695121 : Nat.Prime 7822695121 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (331, 1), (98473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 (.cons p98473 .nil))))) (by decide +kernel)
private theorem row22110 : Covered 22110 22111 :=
  one (certified_pair (j:=22110) (d:=207) p7822694707 p7822695121 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p7823401589 : Nat.Prime 7823401589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (383, 1), (1831, 1), (2789, 1)]) (.cons p2 (.cons p383 (.cons p1831 (.cons p2789 .nil)))) (by decide +kernel)
private theorem p323201 : Nat.Prime 323201 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p7823403407 : Nat.Prime 7823403407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (13, 1), (19, 1), (323201, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p323201 .nil))))) (by decide +kernel)
private theorem row22111 : Covered 22111 22112 :=
  one (certified_pair (j:=22111) (d:=909) p7823401589 p7823403407 (by decide +kernel))
private theorem p297359 : Nat.Prime 297359 :=
  certified_prime (a:=17) (f:=[(2, 1), (157, 1), (947, 1)]) (.cons p2 (.cons p157 (.cons p947 .nil))) (by decide +kernel)
private theorem p7824110009 : Nat.Prime 7824110009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (23, 1), (297359, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23 (.cons p297359 .nil))))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p35537 : Nat.Prime 35537 :=
  certified_prime (a:=3) (f:=[(2, 4), (2221, 1)]) (.cons p2 (.cons p2221 .nil)) (by decide +kernel)
private theorem p3912055109 : Nat.Prime 3912055109 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (73, 1), (35537, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p73 (.cons p35537 .nil))))) (by decide +kernel)
private theorem p7824110219 : Nat.Prime 7824110219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3912055109, 1)]) (.cons p2 (.cons p3912055109 .nil)) (by decide +kernel)
private theorem row22112 : Covered 22112 22113 :=
  one (certified_pair (j:=22112) (d:=105) p7824110009 p7824110219 (by decide +kernel))
private theorem p7824817597 : Nat.Prime 7824817597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (79, 1), (397, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 (.cons p397 (.cons p1223 .nil)))))) (by decide +kernel)
private theorem p145681 : Nat.Prime 145681 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p607 .nil)))) (by decide +kernel)
private theorem p217356053 : Nat.Prime 217356053 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1), (145681, 1)]) (.cons p2 (.cons p373 (.cons p145681 .nil))) (by decide +kernel)
private theorem p434712107 : Nat.Prime 434712107 :=
  certified_prime (a:=2) (f:=[(2, 1), (217356053, 1)]) (.cons p2 (.cons p217356053 .nil)) (by decide +kernel)
private theorem p7824817927 : Nat.Prime 7824817927 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (434712107, 1)]) (.cons p2 (.cons p3 (.cons p434712107 .nil))) (by decide +kernel)
private theorem row22113 : Covered 22113 22114 :=
  one (certified_pair (j:=22113) (d:=165) p7824817597 p7824817927 (by decide +kernel))
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p887449 : Nat.Prime 887449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (103, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p359 .nil)))) (by decide +kernel)
private theorem p7825525283 : Nat.Prime 7825525283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4409, 1), (887449, 1)]) (.cons p2 (.cons p4409 (.cons p887449 .nil))) (by decide +kernel)
private theorem p7577 : Nat.Prime 7577 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1)]) (.cons p2 (.cons p947 .nil)) (by decide +kernel)
private theorem p7825525601 : Nat.Prime 7825525601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 2), (1291, 1), (7577, 1)]) (.cons p2 (.cons p5 (.cons p1291 (.cons p7577 .nil)))) (by decide +kernel)
private theorem row22114 : Covered 22114 22115 :=
  one (certified_pair (j:=22114) (d:=159) p7825525283 p7825525601 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p251939 : Nat.Prime 251939 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (1223, 1)]) (.cons p2 (.cons p103 (.cons p1223 .nil))) (by decide +kernel)
private theorem p7826233097 : Nat.Prime 7826233097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (353, 1), (251939, 1)]) (.cons p2 (.cons p11 (.cons p353 (.cons p251939 .nil)))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p138763 : Nat.Prime 138763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p593 .nil)))) (by decide +kernel)
private theorem p782623321 : Nat.Prime 782623321 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (47, 1), (138763, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p138763 .nil))))) (by decide +kernel)
private theorem p7826233211 : Nat.Prime 7826233211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (782623321, 1)]) (.cons p2 (.cons p5 (.cons p782623321 .nil))) (by decide +kernel)
private theorem row22115 : Covered 22115 22116 :=
  one (certified_pair (j:=22115) (d:=57) p7826233097 p7826233211 (by decide +kernel))
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p113989 : Nat.Prime 113989 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p59 .nil))))) (by decide +kernel)
private theorem p7826940697 : Nat.Prime 7826940697 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (2861, 1), (113989, 1)]) (.cons p2 (.cons p3 (.cons p2861 (.cons p113989 .nil)))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p7826941099 : Nat.Prime 7826941099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (43, 1), (1873, 1), (5399, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1873 (.cons p5399 .nil))))) (by decide +kernel)
private theorem row22116 : Covered 22116 22117 :=
  one (certified_pair (j:=22116) (d:=201) p7826940697 p7826941099 (by decide +kernel))
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p11681 : Nat.Prime 11681 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p7827648359 : Nat.Prime 7827648359 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (103, 1), (3253, 1), (11681, 1)]) (.cons p2 (.cons p103 (.cons p3253 (.cons p11681 .nil)))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p7827648989 : Nat.Prime 7827648989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (137, 2), (2543, 1)]) (.cons p2 (.cons p41 (.cons p137 (.cons p2543 .nil)))) (by decide +kernel)
private theorem row22117 : Covered 22117 22118 :=
  one (certified_pair (j:=22117) (d:=315) p7827648359 p7827648989 (by decide +kernel))
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p91163 : Nat.Prime 91163 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2399, 1)]) (.cons p2 (.cons p19 (.cons p2399 .nil))) (by decide +kernel)
private theorem p1093957 : Nat.Prime 1093957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (91163, 1)]) (.cons p2 (.cons p3 (.cons p91163 .nil))) (by decide +kernel)
private theorem p7828356293 : Nat.Prime 7828356293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1789, 1), (1093957, 1)]) (.cons p2 (.cons p1789 (.cons p1093957 .nil))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p2776013 : Nat.Prime 2776013 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (6367, 1)]) (.cons p2 (.cons p109 (.cons p6367 .nil))) (by decide +kernel)
private theorem p782835667 : Nat.Prime 782835667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (2776013, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p2776013 .nil)))) (by decide +kernel)
private theorem p7828356671 : Nat.Prime 7828356671 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (782835667, 1)]) (.cons p2 (.cons p5 (.cons p782835667 .nil))) (by decide +kernel)
private theorem row22118 : Covered 22118 22119 :=
  one (certified_pair (j:=22118) (d:=189) p7828356293 p7828356671 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p43494799 : Nat.Prime 43494799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (379, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p379 (.cons p617 .nil))))) (by decide +kernel)
private theorem p7829063821 : Nat.Prime 7829063821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (43494799, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43494799 .nil)))) (by decide +kernel)
private theorem p24179 : Nat.Prime 24179 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5851319 : Nat.Prime 5851319 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 2), (24179, 1)]) (.cons p2 (.cons p11 (.cons p24179 .nil))) (by decide +kernel)
private theorem p7829064823 : Nat.Prime 7829064823 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (223, 1), (5851319, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p5851319 .nil)))) (by decide +kernel)
private theorem row22119 : Covered 22119 22120 :=
  one (certified_pair (j:=22119) (d:=501) p7829063821 p7829064823 (by decide +kernel))
private theorem p7057 : Nat.Prime 7057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p9936257 : Nat.Prime 9936257 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (7057, 1)]) (.cons p2 (.cons p11 (.cons p7057 .nil))) (by decide +kernel)
private theorem p7829770517 : Nat.Prime 7829770517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (197, 1), (9936257, 1)]) (.cons p2 (.cons p197 (.cons p9936257 .nil))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p21161551 : Nat.Prime 21161551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (71, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p1987 .nil))))) (by decide +kernel)
private theorem p7829773871 : Nat.Prime 7829773871 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (37, 1), (21161551, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p21161551 .nil)))) (by decide +kernel)
private theorem row22120 : Covered 22120 22121 :=
  one (certified_pair (j:=22120) (d:=1677) p7829770517 p7829773871 (by decide +kernel))
private theorem p21061 : Nat.Prime 21061 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 4), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p35593091 : Nat.Prime 35593091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 2), (21061, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p21061 .nil)))) (by decide +kernel)
private theorem p3915240011 : Nat.Prime 3915240011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (35593091, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p35593091 .nil)))) (by decide +kernel)
private theorem p7830480023 : Nat.Prime 7830480023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3915240011, 1)]) (.cons p2 (.cons p3915240011 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p5178889 : Nat.Prime 5178889 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 2), (11, 1), (13, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p503 .nil))))) (by decide +kernel)
private theorem p1957620043 : Nat.Prime 1957620043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (5178889, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5178889 .nil)))) (by decide +kernel)
private theorem p7830480173 : Nat.Prime 7830480173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1957620043, 1)]) (.cons p2 (.cons p1957620043 .nil)) (by decide +kernel)
private theorem row22121 : Covered 22121 22122 :=
  one (certified_pair (j:=22121) (d:=75) p7830480023 p7830480173 (by decide +kernel))
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p76776353 : Nat.Prime 76776353 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (107, 1), (1319, 1)]) (.cons p2 (.cons p17 (.cons p107 (.cons p1319 .nil)))) (by decide +kernel)
private theorem p7831188007 : Nat.Prime 7831188007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (76776353, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p76776353 .nil)))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p130519801 : Nat.Prime 130519801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (59, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p1229 .nil))))) (by decide +kernel)
private theorem p7831188061 : Nat.Prime 7831188061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (130519801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p130519801 .nil)))) (by decide +kernel)
private theorem row22122 : Covered 22122 22123 :=
  one (certified_pair (j:=22122) (d:=27) p7831188007 p7831188061 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p7831895861 : Nat.Prime 7831895861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (151, 1), (167, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p151 (.cons p167 (.cons p293 .nil)))))) (by decide +kernel)
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p74719 : Nat.Prime 74719 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p593 .nil)))) (by decide +kernel)
private theorem p7831896143 : Nat.Prime 7831896143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (7487, 1), (74719, 1)]) (.cons p2 (.cons p7 (.cons p7487 (.cons p74719 .nil)))) (by decide +kernel)
private theorem row22123 : Covered 22123 22124 :=
  one (certified_pair (j:=22123) (d:=141) p7831895861 p7831896143 (by decide +kernel))
private theorem p172867 : Nat.Prime 172867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p613 .nil)))) (by decide +kernel)
private theorem p7832603771 : Nat.Prime 7832603771 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (23, 1), (197, 1), (172867, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p197 (.cons p172867 .nil))))) (by decide +kernel)
private theorem p393361 : Nat.Prime 393361 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p149 .nil))))) (by decide +kernel)
private theorem p7832604233 : Nat.Prime 7832604233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (131, 1), (393361, 1)]) (.cons p2 (.cons p19 (.cons p131 (.cons p393361 .nil)))) (by decide +kernel)
private theorem row22124 : Covered 22124 22125 :=
  one (certified_pair (j:=22124) (d:=231) p7832603771 p7832604233 (by decide +kernel))
private theorem p5413 : Nat.Prime 5413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1093427 : Nat.Prime 1093427 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (5413, 1)]) (.cons p2 (.cons p101 (.cons p5413 .nil))) (by decide +kernel)
private theorem p7833311029 : Nat.Prime 7833311029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (199, 1), (1093427, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p1093427 .nil)))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p38653 : Nat.Prime 38653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3221, 1)]) (.cons p2 (.cons p3 (.cons p3221 .nil))) (by decide +kernel)
private theorem p154613 : Nat.Prime 154613 :=
  certified_prime (a:=2) (f:=[(2, 2), (38653, 1)]) (.cons p2 (.cons p38653 .nil)) (by decide +kernel)
private theorem p1305552173 : Nat.Prime 1305552173 :=
  certified_prime (a:=2) (f:=[(2, 2), (2111, 1), (154613, 1)]) (.cons p2 (.cons p2111 (.cons p154613 .nil))) (by decide +kernel)
private theorem p7833313039 : Nat.Prime 7833313039 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (1305552173, 1)]) (.cons p2 (.cons p3 (.cons p1305552173 .nil))) (by decide +kernel)
private theorem row22125 : Covered 22125 22126 :=
  one (certified_pair (j:=22125) (d:=1005) p7833311029 p7833313039 (by decide +kernel))
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p122147 : Nat.Prime 122147 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 1), (389, 1)]) (.cons p2 (.cons p157 (.cons p389 .nil))) (by decide +kernel)
private theorem p7834019993 : Nat.Prime 7834019993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (8017, 1), (122147, 1)]) (.cons p2 (.cons p8017 (.cons p122147 .nil))) (by decide +kernel)
private theorem p449353 : Nat.Prime 449353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (79, 2)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p7834020203 : Nat.Prime 7834020203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (379, 1), (449353, 1)]) (.cons p2 (.cons p23 (.cons p379 (.cons p449353 .nil)))) (by decide +kernel)
private theorem row22126 : Covered 22126 22127 :=
  one (certified_pair (j:=22126) (d:=105) p7834019993 p7834020203 (by decide +kernel))
private theorem p5651 : Nat.Prime 5651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p47197153 : Nat.Prime 47197153 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1), (5651, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p5651 .nil)))) (by decide +kernel)
private theorem p7834727399 : Nat.Prime 7834727399 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (83, 1), (47197153, 1)]) (.cons p2 (.cons p83 (.cons p47197153 .nil))) (by decide +kernel)
private theorem p272911 : Nat.Prime 272911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p827 .nil))))) (by decide +kernel)
private theorem p7834728989 : Nat.Prime 7834728989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7177, 1), (272911, 1)]) (.cons p2 (.cons p7177 (.cons p272911 .nil))) (by decide +kernel)
private theorem row22127 : Covered 22127 22128 :=
  one (certified_pair (j:=22127) (d:=795) p7834727399 p7834728989 (by decide +kernel))
private theorem p9203 : Nat.Prime 9203 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p43 (.cons p107 .nil))) (by decide +kernel)
private theorem p4748749 : Nat.Prime 4748749 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (43, 1), (9203, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p9203 .nil)))) (by decide +kernel)
private theorem p7835435851 : Nat.Prime 7835435851 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (4748749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p4748749 .nil))))) (by decide +kernel)
private theorem p98041 : Nat.Prime 98041 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p43 .nil))))) (by decide +kernel)
private theorem p108825511 : Nat.Prime 108825511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (98041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p98041 .nil))))) (by decide +kernel)
private theorem p7835436793 : Nat.Prime 7835436793 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (108825511, 1)]) (.cons p2 (.cons p3 (.cons p108825511 .nil))) (by decide +kernel)
private theorem row22128 : Covered 22128 22129 :=
  one (certified_pair (j:=22128) (d:=471) p7835435851 p7835436793 (by decide +kernel))
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p1959035951 : Nat.Prime 1959035951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (2663, 1), (14713, 1)]) (.cons p2 (.cons p5 (.cons p2663 (.cons p14713 .nil)))) (by decide +kernel)
private theorem p3918071903 : Nat.Prime 3918071903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1959035951, 1)]) (.cons p2 (.cons p1959035951 .nil)) (by decide +kernel)
private theorem p7836143807 : Nat.Prime 7836143807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3918071903, 1)]) (.cons p2 (.cons p3918071903 .nil)) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p147997 : Nat.Prime 147997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4111, 1)]) (.cons p2 (.cons p3 (.cons p4111 .nil))) (by decide +kernel)
private theorem p7836145157 : Nat.Prime 7836145157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (61, 1), (147997, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p61 (.cons p147997 .nil))))) (by decide +kernel)
private theorem row22129 : Covered 22129 22130 :=
  one (certified_pair (j:=22129) (d:=675) p7836143807 p7836145157 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p10733 : Nat.Prime 10733 :=
  certified_prime (a:=2) (f:=[(2, 2), (2683, 1)]) (.cons p2 (.cons p2683 .nil)) (by decide +kernel)
private theorem p4572259 : Nat.Prime 4572259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (10733, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p10733 .nil)))) (by decide +kernel)
private theorem p7836851927 : Nat.Prime 7836851927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (857, 1), (4572259, 1)]) (.cons p2 (.cons p857 (.cons p4572259 .nil))) (by decide +kernel)
private theorem p121577 : Nat.Prime 121577 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (13, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p7836853421 : Nat.Prime 7836853421 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (293, 1), (121577, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p293 (.cons p121577 .nil))))) (by decide +kernel)
private theorem row22130 : Covered 22130 22131 :=
  one (certified_pair (j:=22130) (d:=747) p7836851927 p7836853421 (by decide +kernel))
private theorem p7729349 : Nat.Prime 7729349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (97, 1), (1811, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p1811 .nil)))) (by decide +kernel)
private theorem p7837559887 : Nat.Prime 7837559887 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (7729349, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p7729349 .nil)))) (by decide +kernel)
private theorem p143419 : Nat.Prime 143419 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p53 .nil))))) (by decide +kernel)
private theorem p19791823 : Nat.Prime 19791823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (143419, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p143419 .nil)))) (by decide +kernel)
private theorem p7837561909 : Nat.Prime 7837561909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (19791823, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19791823 .nil)))) (by decide +kernel)
private theorem row22131 : Covered 22131 22132 :=
  one (certified_pair (j:=22131) (d:=1011) p7837559887 p7837561909 (by decide +kernel))
private theorem p17977681 : Nat.Prime 17977681 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (7, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p7838268917 : Nat.Prime 7838268917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (109, 1), (17977681, 1)]) (.cons p2 (.cons p109 (.cons p17977681 .nil))) (by decide +kernel)
private theorem p6586781 : Nat.Prime 6586781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (61, 1), (5399, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p5399 .nil)))) (by decide +kernel)
private theorem p7838269391 : Nat.Prime 7838269391 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (6586781, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p6586781 .nil))))) (by decide +kernel)
private theorem row22132 : Covered 22132 22133 :=
  one (certified_pair (j:=22132) (d:=237) p7838268917 p7838269391 (by decide +kernel))
private theorem p559926953 : Nat.Prime 559926953 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (103, 1), (167, 1), (313, 1)]) (.cons p2 (.cons p13 (.cons p103 (.cons p167 (.cons p313 .nil))))) (by decide +kernel)
private theorem p7838977343 : Nat.Prime 7838977343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (559926953, 1)]) (.cons p2 (.cons p7 (.cons p559926953 .nil))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p507049 : Nat.Prime 507049 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (37, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p571 .nil)))) (by decide +kernel)
private theorem p7838977541 : Nat.Prime 7838977541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (773, 1), (507049, 1)]) (.cons p2 (.cons p5 (.cons p773 (.cons p507049 .nil)))) (by decide +kernel)
private theorem row22133 : Covered 22133 22134 :=
  one (certified_pair (j:=22133) (d:=99) p7838977343 p7838977541 (by decide +kernel))
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p53279 : Nat.Prime 53279 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (1567, 1)]) (.cons p2 (.cons p17 (.cons p1567 .nil))) (by decide +kernel)
private theorem p7839685177 : Nat.Prime 7839685177 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (6131, 1), (53279, 1)]) (.cons p2 (.cons p3 (.cons p6131 (.cons p53279 .nil)))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p6389 : Nat.Prime 6389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1597, 1)]) (.cons p2 (.cons p1597 .nil)) (by decide +kernel)
private theorem p1306614391 : Nat.Prime 1306614391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (401, 1), (6389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p401 (.cons p6389 .nil)))))) (by decide +kernel)
private theorem p7839686347 : Nat.Prime 7839686347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1306614391, 1)]) (.cons p2 (.cons p3 (.cons p1306614391 .nil))) (by decide +kernel)
private theorem row22134 : Covered 22134 22135 :=
  one (certified_pair (j:=22134) (d:=585) p7839685177 p7839686347 (by decide +kernel))
private theorem p100559 : Nat.Prime 100559 :=
  certified_prime (a:=7) (f:=[(2, 1), (137, 1), (367, 1)]) (.cons p2 (.cons p137 (.cons p367 .nil))) (by decide +kernel)
private theorem p804473 : Nat.Prime 804473 :=
  certified_prime (a:=3) (f:=[(2, 3), (100559, 1)]) (.cons p2 (.cons p100559 .nil)) (by decide +kernel)
private theorem p7840393859 : Nat.Prime 7840393859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (443, 1), (804473, 1)]) (.cons p2 (.cons p11 (.cons p443 (.cons p804473 .nil)))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p8377 : Nat.Prime 8377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p134033 : Nat.Prime 134033 :=
  certified_prime (a:=3) (f:=[(2, 4), (8377, 1)]) (.cons p2 (.cons p8377 .nil)) (by decide +kernel)
private theorem p7840394369 : Nat.Prime 7840394369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (457, 1), (134033, 1)]) (.cons p2 (.cons p457 (.cons p134033 .nil))) (by decide +kernel)
private theorem row22135 : Covered 22135 22136 :=
  one (certified_pair (j:=22135) (d:=255) p7840393859 p7840394369 (by decide +kernel))
private theorem p495457 : Nat.Prime 495457 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (13, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p397 .nil)))) (by decide +kernel)
private theorem p7841102483 : Nat.Prime 7841102483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (193, 1), (495457, 1)]) (.cons p2 (.cons p41 (.cons p193 (.cons p495457 .nil)))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p11069 : Nat.Prime 11069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2767, 1)]) (.cons p2 (.cons p2767 .nil)) (by decide +kernel)
private theorem p490068907 : Nat.Prime 490068907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (157, 1), (11069, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p157 (.cons p11069 .nil))))) (by decide +kernel)
private theorem p7841102513 : Nat.Prime 7841102513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (490068907, 1)]) (.cons p2 (.cons p490068907 .nil)) (by decide +kernel)
private theorem row22136 : Covered 22136 22137 :=
  one (certified_pair (j:=22136) (d:=15) p7841102483 p7841102513 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p7841810827 : Nat.Prime 7841810827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (89, 1), (827, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p827 (.cons p1973 .nil))))) (by decide +kernel)
private theorem p7841811001 : Nat.Prime 7841811001 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 3), (17, 1), (179, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p179 (.cons p859 .nil)))))) (by decide +kernel)
private theorem row22137 : Covered 22137 22138 :=
  one (certified_pair (j:=22137) (d:=87) p7841810827 p7841811001 (by decide +kernel))
private theorem p9787 : Nat.Prime 9787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p85244771 : Nat.Prime 85244771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (67, 1), (9787, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p67 (.cons p9787 .nil))))) (by decide +kernel)
private theorem p7842518933 : Nat.Prime 7842518933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (85244771, 1)]) (.cons p2 (.cons p23 (.cons p85244771 .nil))) (by decide +kernel)
private theorem p7842519791 : Nat.Prime 7842519791 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (113, 1), (137, 1), (7237, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p113 (.cons p137 (.cons p7237 .nil)))))) (by decide +kernel)
private theorem row22138 : Covered 22138 22139 :=
  one (certified_pair (j:=22138) (d:=429) p7842518933 p7842519791 (by decide +kernel))
private theorem p7843227713 : Nat.Prime 7843227713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (17, 1), (29, 1), (331, 1), (751, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p331 (.cons p751 .nil))))) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p65360233 : Nat.Prime 65360233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (41, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p3163 .nil))))) (by decide +kernel)
private theorem p784322797 : Nat.Prime 784322797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (65360233, 1)]) (.cons p2 (.cons p3 (.cons p65360233 .nil))) (by decide +kernel)
private theorem p7843227971 : Nat.Prime 7843227971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (784322797, 1)]) (.cons p2 (.cons p5 (.cons p784322797 .nil))) (by decide +kernel)
private theorem row22139 : Covered 22139 22140 :=
  one (certified_pair (j:=22139) (d:=129) p7843227713 p7843227971 (by decide +kernel))
private theorem p47501 : Nat.Prime 47501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 4), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p13205279 : Nat.Prime 13205279 :=
  certified_prime (a:=23) (f:=[(2, 1), (139, 1), (47501, 1)]) (.cons p2 (.cons p139 (.cons p47501 .nil))) (by decide +kernel)
private theorem p7843935727 : Nat.Prime 7843935727 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13205279, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13205279 .nil)))) (by decide +kernel)
private theorem p49727 : Nat.Prime 49727 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 2), (47, 1)]) (.cons p2 (.cons p23 (.cons p47 .nil))) (by decide +kernel)
private theorem p7843936981 : Nat.Prime 7843936981 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (239, 1), (49727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p239 (.cons p49727 .nil)))))) (by decide +kernel)
private theorem row22140 : Covered 22140 22141 :=
  one (certified_pair (j:=22140) (d:=627) p7843935727 p7843936981 (by decide +kernel))
private theorem p985013 : Nat.Prime 985013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p277 .nil)))) (by decide +kernel)
private theorem p7844643533 : Nat.Prime 7844643533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (181, 1), (985013, 1)]) (.cons p2 (.cons p11 (.cons p181 (.cons p985013 .nil)))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p91216817 : Nat.Prime 91216817 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (263, 1), (409, 1)]) (.cons p2 (.cons p53 (.cons p263 (.cons p409 .nil)))) (by decide +kernel)
private theorem p7844646263 : Nat.Prime 7844646263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (91216817, 1)]) (.cons p2 (.cons p43 (.cons p91216817 .nil))) (by decide +kernel)
private theorem row22141 : Covered 22141 22142 :=
  one (certified_pair (j:=22141) (d:=1365) p7844643533 p7844646263 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1537099 : Nat.Prime 1537099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (241, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p7845353297 : Nat.Prime 7845353297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (29, 1), (1537099, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p1537099 .nil)))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p43237 : Nat.Prime 43237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p7845353651 : Nat.Prime 7845353651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (19, 1), (191, 1), (43237, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p191 (.cons p43237 .nil))))) (by decide +kernel)
private theorem row22142 : Covered 22142 22143 :=
  one (certified_pair (j:=22142) (d:=177) p7845353297 p7845353651 (by decide +kernel))
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p7846061161 : Nat.Prime 7846061161 :=
  certified_prime_with_fuel (fuel:=33) (a:=57) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (1439, 1), (6491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1439 (.cons p6491 .nil)))))) (by decide +kernel)
private theorem p23311 : Nat.Prime 23311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p7846063003 : Nat.Prime 7846063003 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (23, 1), (271, 1), (23311, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p271 (.cons p23311 .nil))))) (by decide +kernel)
private theorem row22143 : Covered 22143 22144 :=
  one (certified_pair (j:=22143) (d:=921) p7846061161 p7846063003 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p31541 : Nat.Prime 31541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p7846769981 : Nat.Prime 7846769981 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (1777, 1), (31541, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1777 (.cons p31541 .nil))))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p5563 : Nat.Prime 5563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p1869169 : Nat.Prime 1869169 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (7, 1), (5563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5563 .nil)))) (by decide +kernel)
private theorem p7846771463 : Nat.Prime 7846771463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2099, 1), (1869169, 1)]) (.cons p2 (.cons p2099 (.cons p1869169 .nil))) (by decide +kernel)
private theorem row22144 : Covered 22144 22145 :=
  one (certified_pair (j:=22144) (d:=741) p7846769981 p7846771463 (by decide +kernel))
private theorem p8623603 : Nat.Prime 8623603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (137, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 (.cons p269 .nil))))) (by decide +kernel)
private theorem p7847478731 : Nat.Prime 7847478731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (8623603, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p8623603 .nil))))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p7847480057 : Nat.Prime 7847480057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (67, 1), (503, 1), (2239, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p503 (.cons p2239 .nil))))) (by decide +kernel)
private theorem row22145 : Covered 22145 22146 :=
  one (certified_pair (j:=22145) (d:=663) p7847478731 p7847480057 (by decide +kernel))
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p17189 : Nat.Prime 17189 :=
  certified_prime (a:=2) (f:=[(2, 2), (4297, 1)]) (.cons p2 (.cons p4297 .nil)) (by decide +kernel)
private theorem p7848187999 : Nat.Prime 7848187999 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (1553, 1), (17189, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1553 (.cons p17189 .nil))))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4389367 : Nat.Prime 4389367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p1871 .nil))))) (by decide +kernel)
private theorem p7848188197 : Nat.Prime 7848188197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (149, 1), (4389367, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p4389367 .nil)))) (by decide +kernel)
private theorem row22146 : Covered 22146 22147 :=
  one (certified_pair (j:=22146) (d:=99) p7848187999 p7848188197 (by decide +kernel))
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p1139503 : Nat.Prime 1139503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (2087, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p2087 .nil))))) (by decide +kernel)
private theorem p95718253 : Nat.Prime 95718253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1139503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1139503 .nil)))) (by decide +kernel)
private theorem p7848896747 : Nat.Prime 7848896747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (95718253, 1)]) (.cons p2 (.cons p41 (.cons p95718253 .nil))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p188857 : Nat.Prime 188857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (43, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p61 .nil)))) (by decide +kernel)
private theorem p7848896921 : Nat.Prime 7848896921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (1039, 1), (188857, 1)]) (.cons p2 (.cons p5 (.cons p1039 (.cons p188857 .nil)))) (by decide +kernel)
private theorem row22147 : Covered 22147 22148 :=
  one (certified_pair (j:=22147) (d:=87) p7848896747 p7848896921 (by decide +kernel))
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p7849605311 : Nat.Prime 7849605311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (191, 1), (1013, 1), (4057, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p1013 (.cons p4057 .nil))))) (by decide +kernel)
private theorem p59771 : Nat.Prime 59771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (139, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p139 .nil)))) (by decide +kernel)
private theorem p1962401473 : Nat.Prime 1962401473 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (19, 1), (59771, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p59771 .nil)))) (by decide +kernel)
private theorem p7849605893 : Nat.Prime 7849605893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1962401473, 1)]) (.cons p2 (.cons p1962401473 .nil)) (by decide +kernel)
private theorem row22148 : Covered 22148 22149 :=
  one (certified_pair (j:=22148) (d:=291) p7849605311 p7849605893 (by decide +kernel))
private theorem p13399 : Nat.Prime 13399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p7850313313 : Nat.Prime 7850313313 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 1), (17, 1), (359, 1), (13399, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p359 (.cons p13399 .nil))))) (by decide +kernel)
private theorem p5032253 : Nat.Prime 5032253 :=
  certified_prime (a:=2) (f:=[(2, 2), (617, 1), (2039, 1)]) (.cons p2 (.cons p617 (.cons p2039 .nil))) (by decide +kernel)
private theorem p10064507 : Nat.Prime 10064507 :=
  certified_prime (a:=2) (f:=[(2, 1), (5032253, 1)]) (.cons p2 (.cons p5032253 .nil)) (by decide +kernel)
private theorem p261677183 : Nat.Prime 261677183 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (10064507, 1)]) (.cons p2 (.cons p13 (.cons p10064507 .nil))) (by decide +kernel)
private theorem p7850315491 : Nat.Prime 7850315491 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (261677183, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p261677183 .nil)))) (by decide +kernel)
private theorem row22149 : Covered 22149 22150 :=
  one (certified_pair (j:=22149) (d:=1089) p7850313313 p7850315491 (by decide +kernel))
private theorem p7851022901 : Nat.Prime 7851022901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (101, 1), (293, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p293 (.cons p379 .nil)))))) (by decide +kernel)
private theorem p33181 : Nat.Prime 33181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 .nil))))) (by decide +kernel)
private theorem p9887939 : Nat.Prime 9887939 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (33181, 1)]) (.cons p2 (.cons p149 (.cons p33181 .nil))) (by decide +kernel)
private theorem p7851023567 : Nat.Prime 7851023567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (397, 1), (9887939, 1)]) (.cons p2 (.cons p397 (.cons p9887939 .nil))) (by decide +kernel)
private theorem row22150 : Covered 22150 22151 :=
  one (certified_pair (j:=22150) (d:=333) p7851022901 p7851023567 (by decide +kernel))
private theorem p5419 : Nat.Prime 5419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p65029 : Nat.Prime 65029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5419, 1)]) (.cons p2 (.cons p3 (.cons p5419 .nil))) (by decide +kernel)
private theorem p7851731519 : Nat.Prime 7851731519 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (73, 1), (827, 1), (65029, 1)]) (.cons p2 (.cons p73 (.cons p827 (.cons p65029 .nil)))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p207301 : Nat.Prime 207301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p691 .nil)))) (by decide +kernel)
private theorem p7851732677 : Nat.Prime 7851732677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (557, 1), (207301, 1)]) (.cons p2 (.cons p17 (.cons p557 (.cons p207301 .nil)))) (by decide +kernel)
private theorem row22151 : Covered 22151 22152 :=
  one (certified_pair (j:=22151) (d:=579) p7851731519 p7851732677 (by decide +kernel))
private theorem p7852440961 : Nat.Prime 7852440961 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 7), (3, 2), (5, 1), (7, 1), (13, 1), (71, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p71 (.cons p211 .nil))))))) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p878939 : Nat.Prime 878939 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1), (673, 1)]) (.cons p2 (.cons p653 (.cons p673 .nil))) (by decide +kernel)
private theorem p7852441027 : Nat.Prime 7852441027 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1489, 1), (878939, 1)]) (.cons p2 (.cons p3 (.cons p1489 (.cons p878939 .nil)))) (by decide +kernel)
private theorem row22152 : Covered 22152 22153 :=
  one (certified_pair (j:=22152) (d:=33) p7852440961 p7852441027 (by decide +kernel))
private theorem p19793 : Nat.Prime 19793 :=
  certified_prime (a:=3) (f:=[(2, 4), (1237, 1)]) (.cons p2 (.cons p1237 .nil)) (by decide +kernel)
private theorem p99191 : Nat.Prime 99191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p109 .nil))))) (by decide +kernel)
private theorem p7853149853 : Nat.Prime 7853149853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19793, 1), (99191, 1)]) (.cons p2 (.cons p19793 (.cons p99191 .nil))) (by decide +kernel)
private theorem p112187857 : Nat.Prime 112187857 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (19, 1), (53, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p53 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p7853149991 : Nat.Prime 7853149991 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (112187857, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p112187857 .nil)))) (by decide +kernel)
private theorem row22153 : Covered 22153 22154 :=
  one (certified_pair (j:=22153) (d:=69) p7853149853 p7853149991 (by decide +kernel))
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p15619 : Nat.Prime 15619 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p137 .nil)))) (by decide +kernel)
private theorem p62477 : Nat.Prime 62477 :=
  certified_prime (a:=2) (f:=[(2, 2), (15619, 1)]) (.cons p2 (.cons p15619 .nil)) (by decide +kernel)
private theorem p7853858717 : Nat.Prime 7853858717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (2857, 1), (62477, 1)]) (.cons p2 (.cons p11 (.cons p2857 (.cons p62477 .nil)))) (by decide +kernel)
private theorem p142969 : Nat.Prime 142969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p7853859047 : Nat.Prime 7853859047 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (11, 2), (227, 1), (142969, 1)]) (.cons p2 (.cons p11 (.cons p227 (.cons p142969 .nil)))) (by decide +kernel)
private theorem row22154 : Covered 22154 22155 :=
  one (certified_pair (j:=22154) (d:=165) p7853858717 p7853859047 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p193367 : Nat.Prime 193367 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (887, 1)]) (.cons p2 (.cons p109 (.cons p887 .nil))) (by decide +kernel)
private theorem p7854567541 : Nat.Prime 7854567541 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (677, 1), (193367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p677 (.cons p193367 .nil))))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8273 : Nat.Prime 8273 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p7854568207 : Nat.Prime 7854568207 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (2003, 1), (8273, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p2003 (.cons p8273 .nil))))) (by decide +kernel)
private theorem row22155 : Covered 22155 22156 :=
  one (certified_pair (j:=22155) (d:=333) p7854567541 p7854568207 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p7855276007 : Nat.Prime 7855276007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1153, 1), (1483, 1), (2297, 1)]) (.cons p2 (.cons p1153 (.cons p1483 (.cons p2297 .nil)))) (by decide +kernel)
private theorem p18169 : Nat.Prime 18169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p399719 : Nat.Prime 399719 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (18169, 1)]) (.cons p2 (.cons p11 (.cons p18169 .nil))) (by decide +kernel)
private theorem p7855277789 : Nat.Prime 7855277789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 3), (399719, 1)]) (.cons p2 (.cons p17 (.cons p399719 .nil))) (by decide +kernel)
private theorem row22156 : Covered 22156 22157 :=
  one (certified_pair (j:=22156) (d:=891) p7855276007 p7855277789 (by decide +kernel))
private theorem p78497 : Nat.Prime 78497 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (223, 1)]) (.cons p2 (.cons p11 (.cons p223 .nil))) (by decide +kernel)
private theorem p1412947 : Nat.Prime 1412947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (78497, 1)]) (.cons p2 (.cons p3 (.cons p78497 .nil))) (by decide +kernel)
private theorem p7855985321 : Nat.Prime 7855985321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (139, 1), (1412947, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p1412947 .nil)))) (by decide +kernel)
private theorem p7855986587 : Nat.Prime 7855986587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (53, 1), (367, 1), (1697, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p53 (.cons p367 (.cons p1697 .nil)))))) (by decide +kernel)
private theorem row22157 : Covered 22157 22158 :=
  one (certified_pair (j:=22157) (d:=633) p7855985321 p7855986587 (by decide +kernel))
private theorem p6571 : Nat.Prime 6571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p15329 : Nat.Prime 15329 :=
  certified_prime (a:=3) (f:=[(2, 5), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p7856695003 : Nat.Prime 7856695003 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (6571, 1), (15329, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6571 (.cons p15329 .nil))))) (by decide +kernel)
private theorem p7856695081 : Nat.Prime 7856695081 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (13, 2), (29, 1), (61, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p61 (.cons p73 .nil))))))) (by decide +kernel)
private theorem row22158 : Covered 22158 22159 :=
  one (certified_pair (j:=22158) (d:=39) p7856695003 p7856695081 (by decide +kernel))
private theorem p196043 : Nat.Prime 196043 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p67 .nil))))) (by decide +kernel)
private theorem p196435087 : Nat.Prime 196435087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (167, 1), (196043, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p196043 .nil)))) (by decide +kernel)
private theorem p7857403481 : Nat.Prime 7857403481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (196435087, 1)]) (.cons p2 (.cons p5 (.cons p196435087 .nil))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p561243203 : Nat.Prime 561243203 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 2), (113, 1), (661, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p113 (.cons p661 .nil))))) (by decide +kernel)
private theorem p7857404843 : Nat.Prime 7857404843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (561243203, 1)]) (.cons p2 (.cons p7 (.cons p561243203 .nil))) (by decide +kernel)
private theorem row22159 : Covered 22159 22160 :=
  one (certified_pair (j:=22159) (d:=681) p7857403481 p7857404843 (by decide +kernel))
private theorem p1363309 : Nat.Prime 1363309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p7858113077 : Nat.Prime 7858113077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (131, 1), (1363309, 1)]) (.cons p2 (.cons p11 (.cons p131 (.cons p1363309 .nil)))) (by decide +kernel)
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p7858113551 : Nat.Prime 7858113551 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (2663, 1), (8431, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2663 (.cons p8431 .nil))))) (by decide +kernel)
private theorem row22160 : Covered 22160 22161 :=
  one (certified_pair (j:=22160) (d:=237) p7858113077 p7858113551 (by decide +kernel))
private theorem p153841 : Nat.Prime 153841 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p641 .nil)))) (by decide +kernel)
private theorem p923047 : Nat.Prime 923047 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (153841, 1)]) (.cons p2 (.cons p3 (.cons p153841 .nil))) (by decide +kernel)
private theorem p7858822159 : Nat.Prime 7858822159 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 2), (11, 1), (43, 1), (923047, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p923047 .nil))))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p38569 : Nat.Prime 38569 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p1607 .nil))) (by decide +kernel)
private theorem p2314141 : Nat.Prime 2314141 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (38569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p38569 .nil)))) (by decide +kernel)
private theorem p7858822837 : Nat.Prime 7858822837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (283, 1), (2314141, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p2314141 .nil)))) (by decide +kernel)
private theorem row22161 : Covered 22161 22162 :=
  one (certified_pair (j:=22161) (d:=339) p7858822159 p7858822837 (by decide +kernel))
private theorem p14951 : Nat.Prime 14951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p37549 : Nat.Prime 37549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p7859531387 : Nat.Prime 7859531387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (14951, 1), (37549, 1)]) (.cons p2 (.cons p7 (.cons p14951 (.cons p37549 .nil)))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p161453 : Nat.Prime 161453 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (223, 1)]) (.cons p2 (.cons p181 (.cons p223 .nil))) (by decide +kernel)
private theorem p7859532041 : Nat.Prime 7859532041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (1217, 1), (161453, 1)]) (.cons p2 (.cons p5 (.cons p1217 (.cons p161453 .nil)))) (by decide +kernel)
private theorem row22162 : Covered 22162 22163 :=
  one (certified_pair (j:=22162) (d:=327) p7859531387 p7859532041 (by decide +kernel))
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3930120461 : Nat.Prime 3930120461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (1049, 1), (3823, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1049 (.cons p3823 .nil))))) (by decide +kernel)
private theorem p7860240923 : Nat.Prime 7860240923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3930120461, 1)]) (.cons p2 (.cons p3930120461 .nil)) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p7860241 : Nat.Prime 7860241 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 4), (5, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1213 .nil)))) (by decide +kernel)
private theorem p7860241001 : Nat.Prime 7860241001 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 3), (7860241, 1)]) (.cons p2 (.cons p5 (.cons p7860241 .nil))) (by decide +kernel)
private theorem row22163 : Covered 22163 22164 :=
  one (certified_pair (j:=22163) (d:=39) p7860240923 p7860241001 (by decide +kernel))
private theorem p20921 : Nat.Prime 20921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p794999 : Nat.Prime 794999 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (20921, 1)]) (.cons p2 (.cons p19 (.cons p20921 .nil))) (by decide +kernel)
private theorem p7860950113 : Nat.Prime 7860950113 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (103, 1), (794999, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p794999 .nil)))) (by decide +kernel)
private theorem p7860950371 : Nat.Prime 7860950371 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 5), (5, 1), (7, 1), (13, 1), (19, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p19 (.cons p1871 .nil))))))) (by decide +kernel)
private theorem row22164 : Covered 22164 22165 :=
  one (certified_pair (j:=22164) (d:=129) p7860950113 p7860950371 (by decide +kernel))
private theorem p14737 : Nat.Prime 14737 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p66683 : Nat.Prime 66683 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (433, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p433 .nil)))) (by decide +kernel)
private theorem p7861658969 : Nat.Prime 7861658969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (14737, 1), (66683, 1)]) (.cons p2 (.cons p14737 (.cons p66683 .nil))) (by decide +kernel)
private theorem p329657 : Nat.Prime 329657 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (463, 1)]) (.cons p2 (.cons p89 (.cons p463 .nil))) (by decide +kernel)
private theorem p3930830069 : Nat.Prime 3930830069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (271, 1), (329657, 1)]) (.cons p2 (.cons p11 (.cons p271 (.cons p329657 .nil)))) (by decide +kernel)
private theorem p7861660139 : Nat.Prime 7861660139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3930830069, 1)]) (.cons p2 (.cons p3930830069 .nil)) (by decide +kernel)
private theorem row22165 : Covered 22165 22166 :=
  one (certified_pair (j:=22165) (d:=585) p7861658969 p7861660139 (by decide +kernel))
private theorem p357380389 : Nat.Prime 357380389 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 2), (719, 1), (13807, 1)]) (.cons p2 (.cons p3 (.cons p719 (.cons p13807 .nil)))) (by decide +kernel)
private theorem p7862368559 : Nat.Prime 7862368559 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (357380389, 1)]) (.cons p2 (.cons p11 (.cons p357380389 .nil))) (by decide +kernel)
private theorem p44711 : Nat.Prime 44711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p263 .nil)))) (by decide +kernel)
private theorem p268267 : Nat.Prime 268267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (44711, 1)]) (.cons p2 (.cons p3 (.cons p44711 .nil))) (by decide +kernel)
private theorem p7862369237 : Nat.Prime 7862369237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (431, 1), (268267, 1)]) (.cons p2 (.cons p17 (.cons p431 (.cons p268267 .nil)))) (by decide +kernel)
private theorem row22166 : Covered 22166 22167 :=
  one (certified_pair (j:=22166) (d:=339) p7862368559 p7862369237 (by decide +kernel))
private theorem p116273 : Nat.Prime 116273 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 2), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p7863077899 : Nat.Prime 7863077899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (17, 2), (116273, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p116273 .nil))))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p55871 : Nat.Prime 55871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (37, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p151 .nil)))) (by decide +kernel)
private theorem p446969 : Nat.Prime 446969 :=
  certified_prime (a:=3) (f:=[(2, 3), (55871, 1)]) (.cons p2 (.cons p55871 .nil)) (by decide +kernel)
private theorem p7863078649 : Nat.Prime 7863078649 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (733, 1), (446969, 1)]) (.cons p2 (.cons p3 (.cons p733 (.cons p446969 .nil)))) (by decide +kernel)
private theorem row22167 : Covered 22167 22168 :=
  one (certified_pair (j:=22167) (d:=375) p7863077899 p7863078649 (by decide +kernel))
private theorem p19267 : Nat.Prime 19267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7863787517 : Nat.Prime 7863787517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (47, 1), (167, 1), (19267, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p167 (.cons p19267 .nil))))) (by decide +kernel)
private theorem p55661 : Nat.Prime 55661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4452881 : Nat.Prime 4452881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (55661, 1)]) (.cons p2 (.cons p5 (.cons p55661 .nil))) (by decide +kernel)
private theorem p7863787847 : Nat.Prime 7863787847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (883, 1), (4452881, 1)]) (.cons p2 (.cons p883 (.cons p4452881 .nil))) (by decide +kernel)
private theorem row22168 : Covered 22168 22169 :=
  one (certified_pair (j:=22168) (d:=165) p7863787517 p7863787847 (by decide +kernel))
private theorem p17341 : Nat.Prime 17341 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p104047 : Nat.Prime 104047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17341, 1)]) (.cons p2 (.cons p3 (.cons p17341 .nil))) (by decide +kernel)
private theorem p7864496543 : Nat.Prime 7864496543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (5399, 1), (104047, 1)]) (.cons p2 (.cons p7 (.cons p5399 (.cons p104047 .nil)))) (by decide +kernel)
private theorem p68209 : Nat.Prime 68209 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p7864497701 : Nat.Prime 7864497701 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (1153, 1), (68209, 1)]) (.cons p2 (.cons p5 (.cons p1153 (.cons p68209 .nil)))) (by decide +kernel)
private theorem row22169 : Covered 22169 22170 :=
  one (certified_pair (j:=22169) (d:=579) p7864496543 p7864497701 (by decide +kernel))
private theorem p7865206561 : Nat.Prime 7865206561 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 5), (3, 2), (5, 1), (19, 1), (389, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p389 (.cons p739 .nil)))))) (by decide +kernel)
private theorem p1905331 : Nat.Prime 1905331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (43, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p30485297 : Nat.Prime 30485297 :=
  certified_prime (a:=3) (f:=[(2, 4), (1905331, 1)]) (.cons p2 (.cons p1905331 .nil)) (by decide +kernel)
private theorem p7865206627 : Nat.Prime 7865206627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (30485297, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p30485297 .nil)))) (by decide +kernel)
private theorem row22170 : Covered 22170 22171 :=
  one (certified_pair (j:=22170) (d:=33) p7865206561 p7865206627 (by decide +kernel))
private theorem p24473 : Nat.Prime 24473 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p302535227 : Nat.Prime 302535227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (883, 1), (24473, 1)]) (.cons p2 (.cons p7 (.cons p883 (.cons p24473 .nil)))) (by decide +kernel)
private theorem p7865915903 : Nat.Prime 7865915903 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (13, 1), (302535227, 1)]) (.cons p2 (.cons p13 (.cons p302535227 .nil))) (by decide +kernel)
private theorem p151267621 : Nat.Prime 151267621 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (47, 1), (79, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p79 (.cons p97 .nil))))))) (by decide +kernel)
private theorem p7865916293 : Nat.Prime 7865916293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (151267621, 1)]) (.cons p2 (.cons p13 (.cons p151267621 .nil))) (by decide +kernel)
private theorem row22171 : Covered 22171 22172 :=
  one (certified_pair (j:=22171) (d:=195) p7865915903 p7865916293 (by decide +kernel))
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p7866624641 : Nat.Prime 7866624641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (5, 1), (7, 2), (53, 1), (4733, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p4733 .nil))))) (by decide +kernel)
private theorem p101573 : Nat.Prime 101573 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (379, 1)]) (.cons p2 (.cons p67 (.cons p379 .nil))) (by decide +kernel)
private theorem p8532133 : Nat.Prime 8532133 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (7, 1), (101573, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101573 .nil)))) (by decide +kernel)
private theorem p7866626627 : Nat.Prime 7866626627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (461, 1), (8532133, 1)]) (.cons p2 (.cons p461 (.cons p8532133 .nil))) (by decide +kernel)
private theorem row22172 : Covered 22172 22173 :=
  one (certified_pair (j:=22172) (d:=993) p7866624641 p7866626627 (by decide +kernel))
private theorem p7867334401 : Nat.Prime 7867334401 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 8), (3, 1), (5, 2), (101, 1), (4057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p4057 .nil))))) (by decide +kernel)
private theorem p77167 : Nat.Prime 77167 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 3), (1429, 1)]) (.cons p2 (.cons p3 (.cons p1429 .nil))) (by decide +kernel)
private theorem p1389007 : Nat.Prime 1389007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (77167, 1)]) (.cons p2 (.cons p3 (.cons p77167 .nil))) (by decide +kernel)
private theorem p22224113 : Nat.Prime 22224113 :=
  certified_prime (a:=3) (f:=[(2, 4), (1389007, 1)]) (.cons p2 (.cons p1389007 .nil)) (by decide +kernel)
private theorem p7867336003 : Nat.Prime 7867336003 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (59, 1), (22224113, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p22224113 .nil)))) (by decide +kernel)
private theorem row22173 : Covered 22173 22174 :=
  one (certified_pair (j:=22173) (d:=801) p7867334401 p7867336003 (by decide +kernel))
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p28751 : Nat.Prime 28751 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 4), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p172507 : Nat.Prime 172507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (28751, 1)]) (.cons p2 (.cons p3 (.cons p28751 .nil))) (by decide +kernel)
private theorem p7868044271 : Nat.Prime 7868044271 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (4561, 1), (172507, 1)]) (.cons p2 (.cons p5 (.cons p4561 (.cons p172507 .nil)))) (by decide +kernel)
private theorem p569983 : Nat.Prime 569983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p331 .nil))))) (by decide +kernel)
private theorem p7868045333 : Nat.Prime 7868045333 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (17, 1), (29, 1), (569983, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p29 (.cons p569983 .nil))))) (by decide +kernel)
private theorem row22174 : Covered 22174 22175 :=
  one (certified_pair (j:=22174) (d:=531) p7868044271 p7868045333 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p196718857 : Nat.Prime 196718857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (389, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p389 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p7868754281 : Nat.Prime 7868754281 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (196718857, 1)]) (.cons p2 (.cons p5 (.cons p196718857 .nil))) (by decide +kernel)
private theorem p51095809 : Nat.Prime 51095809 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 2), (67, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p331 .nil)))) (by decide +kernel)
private theorem p7868754587 : Nat.Prime 7868754587 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (51095809, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p51095809 .nil)))) (by decide +kernel)
private theorem row22175 : Covered 22175 22176 :=
  one (certified_pair (j:=22175) (d:=153) p7868754281 p7868754587 (by decide +kernel))
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p108359 : Nat.Prime 108359 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (3187, 1)]) (.cons p2 (.cons p17 (.cons p3187 .nil))) (by decide +kernel)
private theorem p7869464017 : Nat.Prime 7869464017 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (17, 1), (89, 1), (108359, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p89 (.cons p108359 .nil))))) (by decide +kernel)
private theorem p7393 : Nat.Prime 7393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p72865409 : Nat.Prime 72865409 :=
  certified_prime (a:=6) (f:=[(2, 7), (7, 1), (11, 1), (7393, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p7393 .nil)))) (by decide +kernel)
private theorem p1311577363 : Nat.Prime 1311577363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (72865409, 1)]) (.cons p2 (.cons p3 (.cons p72865409 .nil))) (by decide +kernel)
private theorem p7869464179 : Nat.Prime 7869464179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1311577363, 1)]) (.cons p2 (.cons p3 (.cons p1311577363 .nil))) (by decide +kernel)
private theorem row22176 : Covered 22176 22177 :=
  one (certified_pair (j:=22176) (d:=81) p7869464017 p7869464179 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p7870173767 : Nat.Prime 7870173767 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (7, 1), (13, 1), (17, 1), (1009, 1), (2521, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p1009 (.cons p2521 .nil)))))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p315059 : Nat.Prime 315059 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (8291, 1)]) (.cons p2 (.cons p19 (.cons p8291 .nil))) (by decide +kernel)
private theorem p7870173821 : Nat.Prime 7870173821 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (1249, 1), (315059, 1)]) (.cons p2 (.cons p5 (.cons p1249 (.cons p315059 .nil)))) (by decide +kernel)
private theorem row22177 : Covered 22177 22178 :=
  one (certified_pair (j:=22177) (d:=27) p7870173767 p7870173821 (by decide +kernel))
private theorem p273067 : Nat.Prime 273067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p641 .nil)))) (by decide +kernel)
private theorem p1967720803 : Nat.Prime 1967720803 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1201, 1), (273067, 1)]) (.cons p2 (.cons p3 (.cons p1201 (.cons p273067 .nil)))) (by decide +kernel)
private theorem p7870883213 : Nat.Prime 7870883213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1967720803, 1)]) (.cons p2 (.cons p1967720803 .nil)) (by decide +kernel)
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p494713 : Nat.Prime 494713 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (6871, 1)]) (.cons p2 (.cons p3 (.cons p6871 .nil))) (by decide +kernel)
private theorem p7870883831 : Nat.Prime 7870883831 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (37, 1), (43, 1), (494713, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p43 (.cons p494713 .nil))))) (by decide +kernel)
private theorem row22178 : Covered 22178 22179 :=
  one (certified_pair (j:=22178) (d:=309) p7870883213 p7870883831 (by decide +kernel))
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p327983053 : Nat.Prime 327983053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3697, 1), (7393, 1)]) (.cons p2 (.cons p3 (.cons p3697 (.cons p7393 .nil)))) (by decide +kernel)
private theorem p7871593273 : Nat.Prime 7871593273 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (327983053, 1)]) (.cons p2 (.cons p3 (.cons p327983053 .nil))) (by decide +kernel)
private theorem p15271 : Nat.Prime 15271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p509 .nil)))) (by decide +kernel)
private theorem p2168483 : Nat.Prime 2168483 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (15271, 1)]) (.cons p2 (.cons p71 (.cons p15271 .nil))) (by decide +kernel)
private theorem p7871593291 : Nat.Prime 7871593291 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (2168483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2168483 .nil))))) (by decide +kernel)
private theorem row22179 : Covered 22179 22180 :=
  one (certified_pair (j:=22179) (d:=9) p7871593273 p7871593291 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7872302567 : Nat.Prime 7872302567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (103, 1), (547, 1), (3677, 1)]) (.cons p2 (.cons p19 (.cons p103 (.cons p547 (.cons p3677 .nil))))) (by decide +kernel)
private theorem p393615179 : Nat.Prime 393615179 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (17, 1), (241, 1), (397, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p241 (.cons p397 .nil))))) (by decide +kernel)
private theorem p7872303581 : Nat.Prime 7872303581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (393615179, 1)]) (.cons p2 (.cons p5 (.cons p393615179 .nil))) (by decide +kernel)
private theorem row22180 : Covered 22180 22181 :=
  one (certified_pair (j:=22180) (d:=507) p7872302567 p7872303581 (by decide +kernel))
private theorem p8906123 : Nat.Prime 8906123 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (61, 1), (1973, 1)]) (.cons p2 (.cons p37 (.cons p61 (.cons p1973 .nil)))) (by decide +kernel)
private theorem p7873012733 : Nat.Prime 7873012733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (8906123, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p8906123 .nil)))) (by decide +kernel)
private theorem p929737 : Nat.Prime 929737 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (37, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p349 .nil)))) (by decide +kernel)
private theorem p53924747 : Nat.Prime 53924747 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (929737, 1)]) (.cons p2 (.cons p29 (.cons p929737 .nil))) (by decide +kernel)
private theorem p7873013063 : Nat.Prime 7873013063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (73, 1), (53924747, 1)]) (.cons p2 (.cons p73 (.cons p53924747 .nil))) (by decide +kernel)
private theorem row22181 : Covered 22181 22182 :=
  one (certified_pair (j:=22181) (d:=165) p7873012733 p7873013063 (by decide +kernel))
private theorem p131228701 : Nat.Prime 131228701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (41, 1), (47, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p47 (.cons p227 .nil)))))) (by decide +kernel)
private theorem p7873722061 : Nat.Prime 7873722061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (131228701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131228701 .nil)))) (by decide +kernel)
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p11159 : Nat.Prime 11159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (797, 1)]) (.cons p2 (.cons p7 (.cons p797 .nil))) (by decide +kernel)
private theorem p7873723447 : Nat.Prime 7873723447 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (5113, 1), (11159, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p5113 (.cons p11159 .nil))))) (by decide +kernel)
private theorem row22182 : Covered 22182 22183 :=
  one (certified_pair (j:=22182) (d:=693) p7873722061 p7873723447 (by decide +kernel))
private theorem p10891 : Nat.Prime 10891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p36151 : Nat.Prime 36151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p361511 : Nat.Prime 361511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (36151, 1)]) (.cons p2 (.cons p5 (.cons p36151 .nil))) (by decide +kernel)
private theorem p7874432603 : Nat.Prime 7874432603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (10891, 1), (361511, 1)]) (.cons p2 (.cons p10891 (.cons p361511 .nil))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p37483 : Nat.Prime 37483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6247, 1)]) (.cons p2 (.cons p3 (.cons p6247 .nil))) (by decide +kernel)
private theorem p1949117 : Nat.Prime 1949117 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (37483, 1)]) (.cons p2 (.cons p13 (.cons p37483 .nil))) (by decide +kernel)
private theorem p7874432681 : Nat.Prime 7874432681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (101, 1), (1949117, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p1949117 .nil)))) (by decide +kernel)
private theorem row22183 : Covered 22183 22184 :=
  one (certified_pair (j:=22183) (d:=39) p7874432603 p7874432681 (by decide +kernel))
private theorem p61169 : Nat.Prime 61169 :=
  certified_prime (a:=3) (f:=[(2, 4), (3823, 1)]) (.cons p2 (.cons p3823 .nil)) (by decide +kernel)
private theorem p14802899 : Nat.Prime 14802899 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 2), (61169, 1)]) (.cons p2 (.cons p11 (.cons p61169 .nil))) (by decide +kernel)
private theorem p562510163 : Nat.Prime 562510163 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (14802899, 1)]) (.cons p2 (.cons p19 (.cons p14802899 .nil))) (by decide +kernel)
private theorem p7875142283 : Nat.Prime 7875142283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (562510163, 1)]) (.cons p2 (.cons p7 (.cons p562510163 .nil))) (by decide +kernel)
private theorem p6917 : Nat.Prime 6917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p28463 : Nat.Prime 28463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p107 .nil)))) (by decide +kernel)
private theorem p7875142841 : Nat.Prime 7875142841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (6917, 1), (28463, 1)]) (.cons p2 (.cons p5 (.cons p6917 (.cons p28463 .nil)))) (by decide +kernel)
private theorem row22184 : Covered 22184 22185 :=
  one (certified_pair (j:=22184) (d:=279) p7875142283 p7875142841 (by decide +kernel))
private theorem p93493 : Nat.Prime 93493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p21877363 : Nat.Prime 21877363 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (93493, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p93493 .nil)))) (by decide +kernel)
private theorem p7875850681 : Nat.Prime 7875850681 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (21877363, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21877363 .nil)))) (by decide +kernel)
private theorem p15497 : Nat.Prime 15497 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (149, 1)]) (.cons p2 (.cons p13 (.cons p149 .nil))) (by decide +kernel)
private theorem p7875854347 : Nat.Prime 7875854347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (1193, 1), (15497, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1193 (.cons p15497 .nil))))) (by decide +kernel)
private theorem row22185 : Covered 22185 22186 :=
  one (certified_pair (j:=22185) (d:=1833) p7875850681 p7875854347 (by decide +kernel))
private theorem p12391 : Nat.Prime 12391 :=
  certified_prime (a:=26) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p14447 : Nat.Prime 14447 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (233, 1)]) (.cons p2 (.cons p31 (.cons p233 .nil))) (by decide +kernel)
private theorem p7876562189 : Nat.Prime 7876562189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (12391, 1), (14447, 1)]) (.cons p2 (.cons p11 (.cons p12391 (.cons p14447 .nil)))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p7876562807 : Nat.Prime 7876562807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (3733, 1), (5197, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p3733 (.cons p5197 .nil))))) (by decide +kernel)
private theorem row22186 : Covered 22186 22187 :=
  one (certified_pair (j:=22186) (d:=309) p7876562189 p7876562807 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p5507 : Nat.Prime 5507 :=
  certified_prime (a:=2) (f:=[(2, 1), (2753, 1)]) (.cons p2 (.cons p2753 .nil)) (by decide +kernel)
private theorem p132169 : Nat.Prime 132169 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 1), (5507, 1)]) (.cons p2 (.cons p3 (.cons p5507 .nil))) (by decide +kernel)
private theorem p393863621 : Nat.Prime 393863621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (149, 1), (132169, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p132169 .nil)))) (by decide +kernel)
private theorem p7877272421 : Nat.Prime 7877272421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (393863621, 1)]) (.cons p2 (.cons p5 (.cons p393863621 .nil))) (by decide +kernel)
private theorem p4137223 : Nat.Prime 4137223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (47, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p863 .nil))))) (by decide +kernel)
private theorem p562662329 : Nat.Prime 562662329 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (4137223, 1)]) (.cons p2 (.cons p17 (.cons p4137223 .nil))) (by decide +kernel)
private theorem p7877272607 : Nat.Prime 7877272607 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (7, 1), (562662329, 1)]) (.cons p2 (.cons p7 (.cons p562662329 .nil))) (by decide +kernel)
private theorem row22187 : Covered 22187 22188 :=
  one (certified_pair (j:=22187) (d:=93) p7877272421 p7877272607 (by decide +kernel))
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p776003 : Nat.Prime 776003 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (3767, 1)]) (.cons p2 (.cons p103 (.cons p3767 .nil))) (by decide +kernel)
private theorem p7877982457 : Nat.Prime 7877982457 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (47, 1), (776003, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p776003 .nil)))) (by decide +kernel)
private theorem p8055197 : Nat.Prime 8055197 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2), (1471, 1)]) (.cons p2 (.cons p37 (.cons p1471 .nil))) (by decide +kernel)
private theorem p7877982667 : Nat.Prime 7877982667 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (163, 1), (8055197, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p8055197 .nil)))) (by decide +kernel)
private theorem row22188 : Covered 22188 22189 :=
  one (certified_pair (j:=22188) (d:=105) p7877982457 p7877982667 (by decide +kernel))
private theorem p30941 : Nat.Prime 30941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p63659 : Nat.Prime 63659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4547, 1)]) (.cons p2 (.cons p7 (.cons p4547 .nil))) (by decide +kernel)
private theorem p7878692477 : Nat.Prime 7878692477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (30941, 1), (63659, 1)]) (.cons p2 (.cons p30941 (.cons p63659 .nil))) (by decide +kernel)
private theorem p26489 : Nat.Prime 26489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p476803 : Nat.Prime 476803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (26489, 1)]) (.cons p2 (.cons p3 (.cons p26489 .nil))) (by decide +kernel)
private theorem p231726259 : Nat.Prime 231726259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (476803, 1)]) (.cons p2 (.cons p3 (.cons p476803 .nil))) (by decide +kernel)
private theorem p7878692807 : Nat.Prime 7878692807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (231726259, 1)]) (.cons p2 (.cons p17 (.cons p231726259 .nil))) (by decide +kernel)
private theorem row22189 : Covered 22189 22190 :=
  one (certified_pair (j:=22189) (d:=165) p7878692477 p7878692807 (by decide +kernel))
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p3089 : Nat.Prime 3089 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p7879402667 : Nat.Prime 7879402667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (443, 1), (2879, 1), (3089, 1)]) (.cons p2 (.cons p443 (.cons p2879 (.cons p3089 .nil)))) (by decide +kernel)
private theorem p37097 : Nat.Prime 37097 :=
  certified_prime (a:=3) (f:=[(2, 3), (4637, 1)]) (.cons p2 (.cons p4637 .nil)) (by decide +kernel)
private theorem p196985071 : Nat.Prime 196985071 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (59, 1), (37097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p37097 .nil))))) (by decide +kernel)
private theorem p7879402841 : Nat.Prime 7879402841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (196985071, 1)]) (.cons p2 (.cons p5 (.cons p196985071 .nil))) (by decide +kernel)
private theorem row22190 : Covered 22190 22191 :=
  one (certified_pair (j:=22190) (d:=87) p7879402667 p7879402841 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p782689 : Nat.Prime 782689 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (31, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p263 .nil)))) (by decide +kernel)
private theorem p7880112853 : Nat.Prime 7880112853 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (839, 1), (782689, 1)]) (.cons p2 (.cons p3 (.cons p839 (.cons p782689 .nil)))) (by decide +kernel)
private theorem p14783 : Nat.Prime 14783 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (389, 1)]) (.cons p2 (.cons p19 (.cons p389 .nil))) (by decide +kernel)
private theorem p1507867 : Nat.Prime 1507867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (14783, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p14783 .nil)))) (by decide +kernel)
private theorem p7880112943 : Nat.Prime 7880112943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (67, 1), (1507867, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p1507867 .nil))))) (by decide +kernel)
private theorem row22191 : Covered 22191 22192 :=
  one (certified_pair (j:=22191) (d:=45) p7880112853 p7880112943 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p23071 : Nat.Prime 23071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p769 .nil)))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p34159 : Nat.Prime 34159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5693, 1)]) (.cons p2 (.cons p3 (.cons p5693 .nil))) (by decide +kernel)
private theorem p7880822891 : Nat.Prime 7880822891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (23071, 1), (34159, 1)]) (.cons p2 (.cons p5 (.cons p23071 (.cons p34159 .nil)))) (by decide +kernel)
private theorem p3480929 : Nat.Prime 3480929 :=
  certified_prime (a:=6) (f:=[(2, 5), (11, 2), (29, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7880823257 : Nat.Prime 7880823257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (283, 1), (3480929, 1)]) (.cons p2 (.cons p283 (.cons p3480929 .nil))) (by decide +kernel)
private theorem row22192 : Covered 22192 22193 :=
  one (certified_pair (j:=22192) (d:=183) p7880822891 p7880823257 (by decide +kernel))
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p12823 : Nat.Prime 12823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p2137 .nil))) (by decide +kernel)
private theorem p2000389 : Nat.Prime 2000389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (12823, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p12823 .nil)))) (by decide +kernel)
private theorem p7881532661 : Nat.Prime 7881532661 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (197, 1), (2000389, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p2000389 .nil)))) (by decide +kernel)
private theorem p300043 : Nat.Prime 300043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (79, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p211 .nil)))) (by decide +kernel)
private theorem p1800259 : Nat.Prime 1800259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (300043, 1)]) (.cons p2 (.cons p3 (.cons p300043 .nil))) (by decide +kernel)
private theorem p7881533903 : Nat.Prime 7881533903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (199, 1), (1800259, 1)]) (.cons p2 (.cons p11 (.cons p199 (.cons p1800259 .nil)))) (by decide +kernel)
private theorem row22193 : Covered 22193 22194 :=
  one (certified_pair (j:=22193) (d:=621) p7881532661 p7881533903 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p1706113 : Nat.Prime 1706113 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (1481, 1)]) (.cons p2 (.cons p3 (.cons p1481 .nil))) (by decide +kernel)
private theorem p17061131 : Nat.Prime 17061131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1706113, 1)]) (.cons p2 (.cons p5 (.cons p1706113 .nil))) (by decide +kernel)
private theorem p7882242523 : Nat.Prime 7882242523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (17061131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17061131 .nil))))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p31793 : Nat.Prime 31793 :=
  certified_prime (a:=3) (f:=[(2, 4), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p63587 : Nat.Prime 63587 :=
  certified_prime (a:=2) (f:=[(2, 1), (31793, 1)]) (.cons p2 (.cons p31793 .nil)) (by decide +kernel)
private theorem p7882244521 : Nat.Prime 7882244521 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (1033, 1), (63587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1033 (.cons p63587 .nil))))) (by decide +kernel)
private theorem row22194 : Covered 22194 22195 :=
  one (certified_pair (j:=22194) (d:=999) p7882242523 p7882244521 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p14033 : Nat.Prime 14033 :=
  certified_prime (a:=3) (f:=[(2, 4), (877, 1)]) (.cons p2 (.cons p877 .nil)) (by decide +kernel)
private theorem p1970738389 : Nat.Prime 1970738389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1), (83, 1), (14033, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p83 (.cons p14033 .nil))))) (by decide +kernel)
private theorem p7882953557 : Nat.Prime 7882953557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1970738389, 1)]) (.cons p2 (.cons p1970738389 .nil)) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p54037 : Nat.Prime 54037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p216149 : Nat.Prime 216149 :=
  certified_prime (a:=2) (f:=[(2, 2), (54037, 1)]) (.cons p2 (.cons p54037 .nil)) (by decide +kernel)
private theorem p7882954031 : Nat.Prime 7882954031 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (521, 1), (216149, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p521 (.cons p216149 .nil))))) (by decide +kernel)
private theorem row22195 : Covered 22195 22196 :=
  one (certified_pair (j:=22195) (d:=237) p7882953557 p7882954031 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p7883662877 : Nat.Prime 7883662877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (47, 1), (811, 1), (1783, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p811 (.cons p1783 .nil))))) (by decide +kernel)
private theorem p16561 : Nat.Prime 16561 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p238019 : Nat.Prime 238019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (349, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p349 .nil)))) (by decide +kernel)
private theorem p7883665319 : Nat.Prime 7883665319 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (16561, 1), (238019, 1)]) (.cons p2 (.cons p16561 (.cons p238019 .nil))) (by decide +kernel)
private theorem row22196 : Covered 22196 22197 :=
  one (certified_pair (j:=22196) (d:=1221) p7883662877 p7883665319 (by decide +kernel))
private theorem p5303 : Nat.Prime 5303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p11 (.cons p241 .nil))) (by decide +kernel)
private theorem p61949 : Nat.Prime 61949 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (911, 1)]) (.cons p2 (.cons p17 (.cons p911 .nil))) (by decide +kernel)
private theorem p7884373129 : Nat.Prime 7884373129 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5303, 1), (61949, 1)]) (.cons p2 (.cons p3 (.cons p5303 (.cons p61949 .nil)))) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1314062623 : Nat.Prime 1314062623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1), (241, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p241 (.cons p2729 .nil))))) (by decide +kernel)
private theorem p7884375739 : Nat.Prime 7884375739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1314062623, 1)]) (.cons p2 (.cons p3 (.cons p1314062623 .nil))) (by decide +kernel)
private theorem row22197 : Covered 22197 22198 :=
  one (certified_pair (j:=22197) (d:=1305) p7884373129 p7884375739 (by decide +kernel))
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p394254221 : Nat.Prime 394254221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3767, 1), (5233, 1)]) (.cons p2 (.cons p5 (.cons p3767 (.cons p5233 .nil)))) (by decide +kernel)
private theorem p7885084421 : Nat.Prime 7885084421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (394254221, 1)]) (.cons p2 (.cons p5 (.cons p394254221 .nil))) (by decide +kernel)
private theorem p28099 : Nat.Prime 28099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p223 .nil)))) (by decide +kernel)
private theorem p7885085183 : Nat.Prime 7885085183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (43, 1), (251, 1), (28099, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p251 (.cons p28099 .nil))))) (by decide +kernel)
private theorem row22198 : Covered 22198 22199 :=
  one (certified_pair (j:=22198) (d:=381) p7885084421 p7885085183 (by decide +kernel))
private theorem p60757 : Nat.Prime 60757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p83 .nil)))) (by decide +kernel)
private theorem p364543 : Nat.Prime 364543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (60757, 1)]) (.cons p2 (.cons p3 (.cons p60757 .nil))) (by decide +kernel)
private theorem p18956237 : Nat.Prime 18956237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (364543, 1)]) (.cons p2 (.cons p13 (.cons p364543 .nil))) (by decide +kernel)
private theorem p7885794593 : Nat.Prime 7885794593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (13, 1), (18956237, 1)]) (.cons p2 (.cons p13 (.cons p18956237 .nil))) (by decide +kernel)
private theorem p59021 : Nat.Prime 59021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p227 .nil)))) (by decide +kernel)
private theorem p7885795811 : Nat.Prime 7885795811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (431, 1), (59021, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p431 (.cons p59021 .nil))))) (by decide +kernel)
private theorem row22199 : Covered 22199 22200 :=
  one (certified_pair (j:=22199) (d:=609) p7885794593 p7885795811 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p12841 : Nat.Prime 12841 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p7886505607 : Nat.Prime 7886505607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (2089, 1), (12841, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2089 (.cons p12841 .nil))))) (by decide +kernel)
private theorem p47797 : Nat.Prime 47797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p569 .nil)))) (by decide +kernel)
private theorem p11949251 : Nat.Prime 11949251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (47797, 1)]) (.cons p2 (.cons p5 (.cons p47797 .nil))) (by decide +kernel)
private theorem p7886505661 : Nat.Prime 7886505661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (11949251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p11949251 .nil))))) (by decide +kernel)
private theorem row22200 : Covered 22200 22201 :=
  one (certified_pair (j:=22200) (d:=27) p7886505607 p7886505661 (by decide +kernel))
private theorem p759701 : Nat.Prime 759701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (71, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p107 .nil)))) (by decide +kernel)
private theorem p7887215783 : Nat.Prime 7887215783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (179, 1), (759701, 1)]) (.cons p2 (.cons p29 (.cons p179 (.cons p759701 .nil)))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p7887216413 : Nat.Prime 7887216413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (53, 1), (787, 1), (1153, 1)]) (.cons p2 (.cons p41 (.cons p53 (.cons p787 (.cons p1153 .nil))))) (by decide +kernel)
private theorem row22201 : Covered 22201 22202 :=
  one (certified_pair (j:=22201) (d:=315) p7887215783 p7887216413 (by decide +kernel))
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p84871 : Nat.Prime 84871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p509227 : Nat.Prime 509227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (84871, 1)]) (.cons p2 (.cons p3 (.cons p84871 .nil))) (by decide +kernel)
private theorem p7887926231 : Nat.Prime 7887926231 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (1549, 1), (509227, 1)]) (.cons p2 (.cons p5 (.cons p1549 (.cons p509227 .nil)))) (by decide +kernel)
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1666933 : Nat.Prime 1666933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (4481, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p4481 .nil)))) (by decide +kernel)
private theorem p7887926957 : Nat.Prime 7887926957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 2), (1666933, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1666933 .nil)))) (by decide +kernel)
private theorem row22202 : Covered 22202 22203 :=
  one (certified_pair (j:=22202) (d:=363) p7887926231 p7887926957 (by decide +kernel))
private theorem p305761 : Nat.Prime 305761 :=
  certified_prime (a:=29) (f:=[(2, 5), (3, 1), (5, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p3057611 : Nat.Prime 3057611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (305761, 1)]) (.cons p2 (.cons p5 (.cons p305761 .nil))) (by decide +kernel)
private theorem p7888636381 : Nat.Prime 7888636381 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (43, 1), (3057611, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p3057611 .nil))))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p149423 : Nat.Prime 149423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (821, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p821 .nil)))) (by decide +kernel)
private theorem p7888637863 : Nat.Prime 7888637863 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (419, 1), (149423, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p419 (.cons p149423 .nil))))) (by decide +kernel)
private theorem row22203 : Covered 22203 22204 :=
  one (certified_pair (j:=22203) (d:=741) p7888636381 p7888637863 (by decide +kernel))
private theorem p6911 : Nat.Prime 6911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p691 .nil))) (by decide +kernel)
private theorem p41467 : Nat.Prime 41467 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (6911, 1)]) (.cons p2 (.cons p3 (.cons p6911 .nil))) (by decide +kernel)
private theorem p3897899 : Nat.Prime 3897899 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (41467, 1)]) (.cons p2 (.cons p47 (.cons p41467 .nil))) (by decide +kernel)
private theorem p7889347577 : Nat.Prime 7889347577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (3897899, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p3897899 .nil)))) (by decide +kernel)
private theorem p17791 : Nat.Prime 17791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p593 .nil)))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p221723 : Nat.Prime 221723 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (1879, 1)]) (.cons p2 (.cons p59 (.cons p1879 .nil))) (by decide +kernel)
private theorem p7889347787 : Nat.Prime 7889347787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17791, 1), (221723, 1)]) (.cons p2 (.cons p17791 (.cons p221723 .nil))) (by decide +kernel)
private theorem row22204 : Covered 22204 22205 :=
  one (certified_pair (j:=22204) (d:=105) p7889347577 p7889347787 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p161947 : Nat.Prime 161947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (2999, 1)]) (.cons p2 (.cons p3 (.cons p2999 .nil))) (by decide +kernel)
private theorem p19433641 : Nat.Prime 19433641 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (161947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p161947 .nil)))) (by decide +kernel)
private theorem p7890058247 : Nat.Prime 7890058247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (19433641, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p19433641 .nil)))) (by decide +kernel)
private theorem p108529 : Nat.Prime 108529 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p7890058301 : Nat.Prime 7890058301 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (727, 1), (108529, 1)]) (.cons p2 (.cons p5 (.cons p727 (.cons p108529 .nil)))) (by decide +kernel)
private theorem row22205 : Covered 22205 22206 :=
  one (certified_pair (j:=22205) (d:=27) p7890058247 p7890058301 (by decide +kernel))
private theorem p20101 : Nat.Prime 20101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p32713 : Nat.Prime 32713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p7890768157 : Nat.Prime 7890768157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (20101, 1), (32713, 1)]) (.cons p2 (.cons p3 (.cons p20101 (.cons p32713 .nil)))) (by decide +kernel)
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p12647 : Nat.Prime 12647 :=
  certified_prime (a:=5) (f:=[(2, 1), (6323, 1)]) (.cons p2 (.cons p6323 .nil)) (by decide +kernel)
private theorem p75883 : Nat.Prime 75883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (12647, 1)]) (.cons p2 (.cons p3 (.cons p12647 .nil))) (by decide +kernel)
private theorem p7890769639 : Nat.Prime 7890769639 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (53, 1), (109, 1), (75883, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p109 (.cons p75883 .nil))))) (by decide +kernel)
private theorem row22206 : Covered 22206 22207 :=
  one (certified_pair (j:=22206) (d:=741) p7890768157 p7890769639 (by decide +kernel))
private theorem p7891479527 : Nat.Prime 7891479527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (113, 1), (139, 1), (2111, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p113 (.cons p139 (.cons p2111 .nil)))))) (by decide +kernel)
private theorem p16183 : Nat.Prime 16183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5405123 : Nat.Prime 5405123 :=
  certified_prime (a:=2) (f:=[(2, 1), (167, 1), (16183, 1)]) (.cons p2 (.cons p167 (.cons p16183 .nil))) (by decide +kernel)
private theorem p7891479581 : Nat.Prime 7891479581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (5405123, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p5405123 .nil)))) (by decide +kernel)
private theorem row22207 : Covered 22207 22208 :=
  one (certified_pair (j:=22207) (d:=27) p7891479527 p7891479581 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p7892190221 : Nat.Prime 7892190221 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (307, 1), (1051, 1), (1223, 1)]) (.cons p2 (.cons p5 (.cons p307 (.cons p1051 (.cons p1223 .nil))))) (by decide +kernel)
private theorem p6163 : Nat.Prime 6163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p21102113 : Nat.Prime 21102113 :=
  certified_prime (a:=3) (f:=[(2, 5), (107, 1), (6163, 1)]) (.cons p2 (.cons p107 (.cons p6163 .nil))) (by decide +kernel)
private theorem p7892190263 : Nat.Prime 7892190263 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (11, 1), (17, 1), (21102113, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p21102113 .nil)))) (by decide +kernel)
private theorem row22208 : Covered 22208 22209 :=
  one (certified_pair (j:=22208) (d:=21) p7892190221 p7892190263 (by decide +kernel))
private theorem p18049 : Nat.Prime 18049 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p7892899897 : Nat.Prime 7892899897 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (137, 1), (18049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p137 (.cons p18049 .nil)))))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p181421 : Nat.Prime 181421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p193 .nil)))) (by decide +kernel)
private theorem p7892902027 : Nat.Prime 7892902027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (2417, 1), (181421, 1)]) (.cons p2 (.cons p3 (.cons p2417 (.cons p181421 .nil)))) (by decide +kernel)
private theorem row22209 : Covered 22209 22210 :=
  one (certified_pair (j:=22209) (d:=1065) p7892899897 p7892902027 (by decide +kernel))
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p1369943 : Nat.Prime 1369943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 3), (1997, 1)]) (.cons p2 (.cons p7 (.cons p1997 .nil))) (by decide +kernel)
private theorem p7893611567 : Nat.Prime 7893611567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (67, 1), (1369943, 1)]) (.cons p2 (.cons p43 (.cons p67 (.cons p1369943 .nil)))) (by decide +kernel)
private theorem p44207 : Nat.Prime 44207 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (31, 2)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p795727 : Nat.Prime 795727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (44207, 1)]) (.cons p2 (.cons p3 (.cons p44207 .nil))) (by decide +kernel)
private theorem p394680593 : Nat.Prime 394680593 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (795727, 1)]) (.cons p2 (.cons p31 (.cons p795727 .nil))) (by decide +kernel)
private theorem p7893611861 : Nat.Prime 7893611861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (394680593, 1)]) (.cons p2 (.cons p5 (.cons p394680593 .nil))) (by decide +kernel)
private theorem row22210 : Covered 22210 22211 :=
  one (certified_pair (j:=22210) (d:=147) p7893611567 p7893611861 (by decide +kernel))
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p336961 : Nat.Prime 336961 :=
  certified_prime (a:=29) (f:=[(2, 6), (3, 4), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7894322309 : Nat.Prime 7894322309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5857, 1), (336961, 1)]) (.cons p2 (.cons p5857 (.cons p336961 .nil))) (by decide +kernel)
private theorem p68329 : Nat.Prime 68329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p7894322687 : Nat.Prime 7894322687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (61, 1), (947, 1), (68329, 1)]) (.cons p2 (.cons p61 (.cons p947 (.cons p68329 .nil)))) (by decide +kernel)
private theorem row22211 : Covered 22211 22212 :=
  one (certified_pair (j:=22211) (d:=189) p7894322309 p7894322687 (by decide +kernel))
private theorem p527179 : Nat.Prime 527179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (2143, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2143 .nil)))) (by decide +kernel)
private theorem p109653233 : Nat.Prime 109653233 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (527179, 1)]) (.cons p2 (.cons p13 (.cons p527179 .nil))) (by decide +kernel)
private theorem p7895032777 : Nat.Prime 7895032777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (109653233, 1)]) (.cons p2 (.cons p3 (.cons p109653233 .nil))) (by decide +kernel)
private theorem p4784869 : Nat.Prime 4784869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (43, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p281 .nil))))) (by decide +kernel)
private theorem p7895033851 : Nat.Prime 7895033851 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (4784869, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p4784869 .nil))))) (by decide +kernel)
private theorem row22212 : Covered 22212 22213 :=
  one (certified_pair (j:=22212) (d:=537) p7895032777 p7895033851 (by decide +kernel))
private theorem p281990857 : Nat.Prime 281990857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (23, 2), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p7895743997 : Nat.Prime 7895743997 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (281990857, 1)]) (.cons p2 (.cons p7 (.cons p281990857 .nil))) (by decide +kernel)
private theorem p20611 : Nat.Prime 20611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p3947872163 : Nat.Prime 3947872163 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (53, 1), (139, 1), (20611, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p139 (.cons p20611 .nil))))) (by decide +kernel)
private theorem p7895744327 : Nat.Prime 7895744327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3947872163, 1)]) (.cons p2 (.cons p3947872163 .nil)) (by decide +kernel)
private theorem row22213 : Covered 22213 22214 :=
  one (certified_pair (j:=22213) (d:=165) p7895743997 p7895744327 (by decide +kernel))
private theorem p223493 : Nat.Prime 223493 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (947, 1)]) (.cons p2 (.cons p59 (.cons p947 .nil))) (by decide +kernel)
private theorem p54085307 : Nat.Prime 54085307 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (223493, 1)]) (.cons p2 (.cons p11 (.cons p223493 .nil))) (by decide +kernel)
private theorem p7896454823 : Nat.Prime 7896454823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (73, 1), (54085307, 1)]) (.cons p2 (.cons p73 (.cons p54085307 .nil))) (by decide +kernel)
private theorem p5408531 : Nat.Prime 5408531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (89, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p89 (.cons p103 .nil))))) (by decide +kernel)
private theorem p7896455261 : Nat.Prime 7896455261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (5408531, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p5408531 .nil)))) (by decide +kernel)
private theorem row22214 : Covered 22214 22215 :=
  one (certified_pair (j:=22214) (d:=219) p7896454823 p7896455261 (by decide +kernel))
private theorem p7897165921 : Nat.Prime 7897165921 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (7, 1), (23, 2), (1481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p1481 .nil)))))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8833519 : Nat.Prime 8833519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (23, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p7897165987 : Nat.Prime 7897165987 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (149, 1), (8833519, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p8833519 .nil)))) (by decide +kernel)
private theorem row22215 : Covered 22215 22216 :=
  one (certified_pair (j:=22215) (d:=33) p7897165921 p7897165987 (by decide +kernel))
private theorem p12637 : Nat.Prime 12637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p50549 : Nat.Prime 50549 :=
  certified_prime (a:=2) (f:=[(2, 2), (12637, 1)]) (.cons p2 (.cons p12637 .nil)) (by decide +kernel)
private theorem p78121 : Nat.Prime 78121 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p7897876859 : Nat.Prime 7897876859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (50549, 1), (78121, 1)]) (.cons p2 (.cons p50549 (.cons p78121 .nil))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p34042573 : Nat.Prime 34042573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (383, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p383 (.cons p823 .nil)))) (by decide +kernel)
private theorem p7897876937 : Nat.Prime 7897876937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (34042573, 1)]) (.cons p2 (.cons p29 (.cons p34042573 .nil))) (by decide +kernel)
private theorem row22216 : Covered 22216 22217 :=
  one (certified_pair (j:=22216) (d:=39) p7897876859 p7897876937 (by decide +kernel))
private theorem p7411 : Nat.Prime 7411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p2712427 : Nat.Prime 2712427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (7411, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p7411 .nil)))) (by decide +kernel)
private theorem p43398833 : Nat.Prime 43398833 :=
  certified_prime (a:=3) (f:=[(2, 4), (2712427, 1)]) (.cons p2 (.cons p2712427 .nil)) (by decide +kernel)
private theorem p7898587607 : Nat.Prime 7898587607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (43398833, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p43398833 .nil)))) (by decide +kernel)
private theorem p67939 : Nat.Prime 67939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7898588141 : Nat.Prime 7898588141 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (5813, 1), (67939, 1)]) (.cons p2 (.cons p5 (.cons p5813 (.cons p67939 .nil)))) (by decide +kernel)
private theorem row22217 : Covered 22217 22218 :=
  one (certified_pair (j:=22217) (d:=267) p7898587607 p7898588141 (by decide +kernel))
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7899298597 : Nat.Prime 7899298597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (89, 1), (97, 1), (3631, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p97 (.cons p3631 .nil)))))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7899299167 : Nat.Prime 7899299167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (137, 1), (383, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 (.cons p383 (.cons p2281 .nil)))))) (by decide +kernel)
private theorem row22218 : Covered 22218 22219 :=
  one (certified_pair (j:=22218) (d:=285) p7899298597 p7899299167 (by decide +kernel))
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1740857 : Nat.Prime 1740857 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (19, 1), (881, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p881 .nil)))) (by decide +kernel)
private theorem p7900009067 : Nat.Prime 7900009067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2269, 1), (1740857, 1)]) (.cons p2 (.cons p2269 (.cons p1740857 .nil))) (by decide +kernel)
private theorem p132961 : Nat.Prime 132961 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p7900010777 : Nat.Prime 7900010777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (1061, 1), (132961, 1)]) (.cons p2 (.cons p7 (.cons p1061 (.cons p132961 .nil)))) (by decide +kernel)
private theorem row22219 : Covered 22219 22220 :=
  one (certified_pair (j:=22219) (d:=855) p7900009067 p7900010777 (by decide +kernel))
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p63715489 : Nat.Prime 63715489 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (239, 1), (2777, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p2777 .nil)))) (by decide +kernel)
private theorem p7900720637 : Nat.Prime 7900720637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (63715489, 1)]) (.cons p2 (.cons p31 (.cons p63715489 .nil))) (by decide +kernel)
private theorem p13553 : Nat.Prime 13553 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p7900721351 : Nat.Prime 7900721351 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (5, 2), (89, 1), (131, 1), (13553, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p131 (.cons p13553 .nil))))) (by decide +kernel)
private theorem row22220 : Covered 22220 22221 :=
  one (certified_pair (j:=22220) (d:=357) p7900720637 p7900721351 (by decide +kernel))
private theorem p724769 : Nat.Prime 724769 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (29, 1), (71, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p71 .nil)))) (by decide +kernel)
private theorem p7901431639 : Nat.Prime 7901431639 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1), (724769, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 (.cons p724769 .nil))))) (by decide +kernel)
private theorem p14461 : Nat.Prime 14461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p11383 : Nat.Prime 11383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p45533 : Nat.Prime 45533 :=
  certified_prime (a:=2) (f:=[(2, 2), (11383, 1)]) (.cons p2 (.cons p11383 .nil)) (by decide +kernel)
private theorem p7901432557 : Nat.Prime 7901432557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (14461, 1), (45533, 1)]) (.cons p2 (.cons p3 (.cons p14461 (.cons p45533 .nil)))) (by decide +kernel)
private theorem row22221 : Covered 22221 22222 :=
  one (certified_pair (j:=22221) (d:=459) p7901431639 p7901432557 (by decide +kernel))
private theorem p25849 : Nat.Prime 25849 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (359, 1)]) (.cons p2 (.cons p3 (.cons p359 .nil))) (by decide +kernel)
private theorem p7902142697 : Nat.Prime 7902142697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (53, 1), (103, 1), (25849, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p103 (.cons p25849 .nil))))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p790214377 : Nat.Prime 790214377 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 3), (59, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p1627 .nil))))) (by decide +kernel)
private theorem p7902143771 : Nat.Prime 7902143771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (790214377, 1)]) (.cons p2 (.cons p5 (.cons p790214377 .nil))) (by decide +kernel)
private theorem row22222 : Covered 22222 22223 :=
  one (certified_pair (j:=22222) (d:=537) p7902142697 p7902143771 (by decide +kernel))
private theorem p7039 : Nat.Prime 7039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p280681 : Nat.Prime 280681 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (2339, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2339 .nil)))) (by decide +kernel)
private theorem p7902854237 : Nat.Prime 7902854237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7039, 1), (280681, 1)]) (.cons p2 (.cons p7039 (.cons p280681 .nil))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p8537 : Nat.Prime 8537 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p97 .nil))) (by decide +kernel)
private theorem p7902854567 : Nat.Prime 7902854567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (1433, 1), (8537, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p1433 (.cons p8537 .nil))))) (by decide +kernel)
private theorem row22223 : Covered 22223 22224 :=
  one (certified_pair (j:=22223) (d:=165) p7902854237 p7902854567 (by decide +kernel))
private theorem p778523 : Nat.Prime 778523 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (4013, 1)]) (.cons p2 (.cons p97 (.cons p4013 .nil))) (by decide +kernel)
private theorem p7903565497 : Nat.Prime 7903565497 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 3), (47, 1), (778523, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p778523 .nil)))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p2587939 : Nat.Prime 2587939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (181, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p2383 .nil)))) (by decide +kernel)
private theorem p7903565707 : Nat.Prime 7903565707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (509, 1), (2587939, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p2587939 .nil)))) (by decide +kernel)
private theorem row22224 : Covered 22224 22225 :=
  one (certified_pair (j:=22224) (d:=105) p7903565497 p7903565707 (by decide +kernel))
private theorem p11867 : Nat.Prime 11867 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (349, 1)]) (.cons p2 (.cons p17 (.cons p349 .nil))) (by decide +kernel)
private theorem p59880883 : Nat.Prime 59880883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 2), (11867, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p11867 .nil)))) (by decide +kernel)
private theorem p359285299 : Nat.Prime 359285299 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (59880883, 1)]) (.cons p2 (.cons p3 (.cons p59880883 .nil))) (by decide +kernel)
private theorem p7904276579 : Nat.Prime 7904276579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (359285299, 1)]) (.cons p2 (.cons p11 (.cons p359285299 .nil))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p1060123 : Nat.Prime 1060123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p587 .nil))))) (by decide +kernel)
private theorem p7904277089 : Nat.Prime 7904277089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (233, 1), (1060123, 1)]) (.cons p2 (.cons p233 (.cons p1060123 .nil))) (by decide +kernel)
private theorem row22225 : Covered 22225 22226 :=
  one (certified_pair (j:=22225) (d:=255) p7904276579 p7904277089 (by decide +kernel))
private theorem p15217 : Nat.Prime 15217 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p18553 : Nat.Prime 18553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p7904988029 : Nat.Prime 7904988029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (15217, 1), (18553, 1)]) (.cons p2 (.cons p7 (.cons p15217 (.cons p18553 .nil)))) (by decide +kernel)
private theorem p58992449 : Nat.Prime 58992449 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (59, 1), (919, 1)]) (.cons p2 (.cons p17 (.cons p59 (.cons p919 .nil)))) (by decide +kernel)
private theorem p7904988167 : Nat.Prime 7904988167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (67, 1), (58992449, 1)]) (.cons p2 (.cons p67 (.cons p58992449 .nil))) (by decide +kernel)
private theorem row22226 : Covered 22226 22227 :=
  one (certified_pair (j:=22226) (d:=69) p7904988029 p7904988167 (by decide +kernel))
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p263523311 : Nat.Prime 263523311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (5059, 1), (5209, 1)]) (.cons p2 (.cons p5 (.cons p5059 (.cons p5209 .nil)))) (by decide +kernel)
private theorem p7905699331 : Nat.Prime 7905699331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (263523311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263523311 .nil)))) (by decide +kernel)
private theorem p13291 : Nat.Prime 13291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p443 .nil)))) (by decide +kernel)
private theorem p7905699457 : Nat.Prime 7905699457 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 7), (3, 1), (1549, 1), (13291, 1)]) (.cons p2 (.cons p3 (.cons p1549 (.cons p13291 .nil)))) (by decide +kernel)
private theorem row22227 : Covered 22227 22228 :=
  one (certified_pair (j:=22227) (d:=63) p7905699331 p7905699457 (by decide +kernel))
private theorem p208063439 : Nat.Prime 208063439 :=
  certified_prime (a:=17) (f:=[(2, 1), (11, 1), (41, 1), (251, 1), (919, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p251 (.cons p919 .nil))))) (by decide +kernel)
private theorem p7906410683 : Nat.Prime 7906410683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (208063439, 1)]) (.cons p2 (.cons p19 (.cons p208063439 .nil))) (by decide +kernel)
private theorem p7906410761 : Nat.Prime 7906410761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (457, 1), (617, 1), (701, 1)]) (.cons p2 (.cons p5 (.cons p457 (.cons p617 (.cons p701 .nil))))) (by decide +kernel)
private theorem row22228 : Covered 22228 22229 :=
  one (certified_pair (j:=22228) (d:=39) p7906410683 p7906410761 (by decide +kernel))
private theorem p13775473 : Nat.Prime 13775473 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (271, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p353 .nil)))) (by decide +kernel)
private theorem p7907121503 : Nat.Prime 7907121503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (41, 1), (13775473, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p13775473 .nil)))) (by decide +kernel)
private theorem p10067 : Nat.Prime 10067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p719 .nil))) (by decide +kernel)
private theorem p80537 : Nat.Prime 80537 :=
  certified_prime (a:=3) (f:=[(2, 3), (10067, 1)]) (.cons p2 (.cons p10067 .nil)) (by decide +kernel)
private theorem p7907122661 : Nat.Prime 7907122661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (4909, 1), (80537, 1)]) (.cons p2 (.cons p5 (.cons p4909 (.cons p80537 .nil)))) (by decide +kernel)
private theorem row22229 : Covered 22229 22230 :=
  one (certified_pair (j:=22229) (d:=579) p7907121503 p7907122661 (by decide +kernel))
private theorem p718241 : Nat.Prime 718241 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (67, 2)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p7907833411 : Nat.Prime 7907833411 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (367, 1), (718241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p367 (.cons p718241 .nil))))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p41186633 : Nat.Prime 41186633 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (199, 1), (631, 1)]) (.cons p2 (.cons p41 (.cons p199 (.cons p631 .nil)))) (by decide +kernel)
private theorem p7907833537 : Nat.Prime 7907833537 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 6), (3, 1), (41186633, 1)]) (.cons p2 (.cons p3 (.cons p41186633 .nil))) (by decide +kernel)
private theorem row22230 : Covered 22230 22231 :=
  one (certified_pair (j:=22230) (d:=63) p7907833411 p7907833537 (by decide +kernel))
private theorem p79757 : Nat.Prime 79757 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (157, 1)]) (.cons p2 (.cons p127 (.cons p157 .nil))) (by decide +kernel)
private theorem p7908544607 : Nat.Prime 7908544607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (1153, 1), (79757, 1)]) (.cons p2 (.cons p43 (.cons p1153 (.cons p79757 .nil)))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p799489 : Nat.Prime 799489 :=
  certified_prime (a:=13) (f:=[(2, 8), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p7908545189 : Nat.Prime 7908545189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2473, 1), (799489, 1)]) (.cons p2 (.cons p2473 (.cons p799489 .nil))) (by decide +kernel)
private theorem row22231 : Covered 22231 22232 :=
  one (certified_pair (j:=22231) (d:=291) p7908544607 p7908545189 (by decide +kernel))
private theorem p6197 : Nat.Prime 6197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1549, 1)]) (.cons p2 (.cons p1549 .nil)) (by decide +kernel)
private theorem p79769 : Nat.Prime 79769 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (59, 1)]) (.cons p2 (.cons p13 (.cons p59 .nil))) (by decide +kernel)
private theorem p7909255889 : Nat.Prime 7909255889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (6197, 1), (79769, 1)]) (.cons p2 (.cons p6197 (.cons p79769 .nil))) (by decide +kernel)
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p4619893 : Nat.Prime 4619893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (113, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p3407 .nil)))) (by decide +kernel)
private theorem p3954628409 : Nat.Prime 3954628409 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1), (4619893, 1)]) (.cons p2 (.cons p107 (.cons p4619893 .nil))) (by decide +kernel)
private theorem p7909256819 : Nat.Prime 7909256819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3954628409, 1)]) (.cons p2 (.cons p3954628409 .nil)) (by decide +kernel)
private theorem row22232 : Covered 22232 22233 :=
  one (certified_pair (j:=22232) (d:=465) p7909255889 p7909256819 (by decide +kernel))
private theorem p219721321 : Nat.Prime 219721321 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (13, 1), (19, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p19 (.cons p353 .nil))))))) (by decide +kernel)
private theorem p7909967557 : Nat.Prime 7909967557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (219721321, 1)]) (.cons p2 (.cons p3 (.cons p219721321 .nil))) (by decide +kernel)
private theorem p15331 : Nat.Prime 15331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p73 .nil))))) (by decide +kernel)
private theorem p8599 : Nat.Prime 8599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p1433 .nil))) (by decide +kernel)
private theorem p85991 : Nat.Prime 85991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (8599, 1)]) (.cons p2 (.cons p5 (.cons p8599 .nil))) (by decide +kernel)
private theorem p7909968127 : Nat.Prime 7909968127 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (15331, 1), (85991, 1)]) (.cons p2 (.cons p3 (.cons p15331 (.cons p85991 .nil)))) (by decide +kernel)
private theorem row22233 : Covered 22233 22234 :=
  one (certified_pair (j:=22233) (d:=285) p7909967557 p7909968127 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p60851377 : Nat.Prime 60851377 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (19, 1), (23, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p967 .nil))))) (by decide +kernel)
private theorem p7910679011 : Nat.Prime 7910679011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (60851377, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p60851377 .nil)))) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2377007 : Nat.Prime 2377007 :=
  certified_prime (a:=5) (f:=[(2, 1), (449, 1), (2647, 1)]) (.cons p2 (.cons p449 (.cons p2647 .nil))) (by decide +kernel)
private theorem p19016057 : Nat.Prime 19016057 :=
  certified_prime (a:=3) (f:=[(2, 3), (2377007, 1)]) (.cons p2 (.cons p2377007 .nil)) (by decide +kernel)
private theorem p7910679713 : Nat.Prime 7910679713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (13, 1), (19016057, 1)]) (.cons p2 (.cons p13 (.cons p19016057 .nil))) (by decide +kernel)
private theorem row22234 : Covered 22234 22235 :=
  one (certified_pair (j:=22234) (d:=351) p7910679011 p7910679713 (by decide +kernel))
private theorem p2077571 : Nat.Prime 2077571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p101 .nil))))) (by decide +kernel)
private theorem p116343977 : Nat.Prime 116343977 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2077571, 1)]) (.cons p2 (.cons p7 (.cons p2077571 .nil))) (by decide +kernel)
private theorem p7911390437 : Nat.Prime 7911390437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (116343977, 1)]) (.cons p2 (.cons p17 (.cons p116343977 .nil))) (by decide +kernel)
private theorem p8237 : Nat.Prime 8237 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (71, 1)]) (.cons p2 (.cons p29 (.cons p71 .nil))) (by decide +kernel)
private theorem p13721 : Nat.Prime 13721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 3)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p7911391391 : Nat.Prime 7911391391 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (8237, 1), (13721, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p8237 (.cons p13721 .nil))))) (by decide +kernel)
private theorem row22235 : Covered 22235 22236 :=
  one (certified_pair (j:=22235) (d:=477) p7911390437 p7911391391 (by decide +kernel))
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7912102489 : Nat.Prime 7912102489 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 3), (3, 1), (23, 1), (59, 1), (83, 1), (2927, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p59 (.cons p83 (.cons p2927 .nil)))))) (by decide +kernel)
private theorem p17125763 : Nat.Prime 17125763 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (149, 1), (569, 1)]) (.cons p2 (.cons p101 (.cons p149 (.cons p569 .nil)))) (by decide +kernel)
private theorem p7912102507 : Nat.Prime 7912102507 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (17125763, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17125763 .nil))))) (by decide +kernel)
private theorem row22236 : Covered 22236 22237 :=
  one (certified_pair (j:=22236) (d:=9) p7912102489 p7912102507 (by decide +kernel))
private theorem p94583 : Nat.Prime 94583 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (131, 1)]) (.cons p2 (.cons p19 (.cons p131 .nil))) (by decide +kernel)
private theorem p7912813781 : Nat.Prime 7912813781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (89, 1), (94583, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p89 (.cons p94583 .nil))))) (by decide +kernel)
private theorem p1781363 : Nat.Prime 1781363 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (17, 1), (433, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p433 .nil)))) (by decide +kernel)
private theorem p7912814447 : Nat.Prime 7912814447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2221, 1), (1781363, 1)]) (.cons p2 (.cons p2221 (.cons p1781363 .nil))) (by decide +kernel)
private theorem row22237 : Covered 22237 22238 :=
  one (certified_pair (j:=22237) (d:=333) p7912813781 p7912814447 (by decide +kernel))
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p98899 : Nat.Prime 98899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p311 .nil)))) (by decide +kernel)
private theorem p395597 : Nat.Prime 395597 :=
  certified_prime (a:=2) (f:=[(2, 2), (98899, 1)]) (.cons p2 (.cons p98899 .nil)) (by decide +kernel)
private theorem p2373583 : Nat.Prime 2373583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (395597, 1)]) (.cons p2 (.cons p3 (.cons p395597 .nil))) (by decide +kernel)
private theorem p7913525723 : Nat.Prime 7913525723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1667, 1), (2373583, 1)]) (.cons p2 (.cons p1667 (.cons p2373583 .nil))) (by decide +kernel)
private theorem p1364401 : Nat.Prime 1364401 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p379 .nil)))) (by decide +kernel)
private theorem p7913525801 : Nat.Prime 7913525801 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 2), (29, 1), (1364401, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1364401 .nil)))) (by decide +kernel)
private theorem row22238 : Covered 22238 22239 :=
  one (certified_pair (j:=22238) (d:=39) p7913525723 p7913525801 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p52761581 : Nat.Prime 52761581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (487, 1), (5417, 1)]) (.cons p2 (.cons p5 (.cons p487 (.cons p5417 .nil)))) (by decide +kernel)
private theorem p7914237151 : Nat.Prime 7914237151 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (52761581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p52761581 .nil)))) (by decide +kernel)
private theorem p7914237733 : Nat.Prime 7914237733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (17, 1), (19, 1), (307, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p307 (.cons p739 .nil)))))) (by decide +kernel)
private theorem row22239 : Covered 22239 22240 :=
  one (certified_pair (j:=22239) (d:=291) p7914237151 p7914237733 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p17058079 : Nat.Prime 17058079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (421, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p2251 .nil)))) (by decide +kernel)
private theorem p3957474329 : Nat.Prime 3957474329 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (17058079, 1)]) (.cons p2 (.cons p29 (.cons p17058079 .nil))) (by decide +kernel)
private theorem p7914948659 : Nat.Prime 7914948659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3957474329, 1)]) (.cons p2 (.cons p3957474329 .nil)) (by decide +kernel)
private theorem p5262599 : Nat.Prime 5262599 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (43, 1), (5563, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p5563 .nil)))) (by decide +kernel)
private theorem p10525199 : Nat.Prime 10525199 :=
  certified_prime (a:=11) (f:=[(2, 1), (5262599, 1)]) (.cons p2 (.cons p5262599 .nil)) (by decide +kernel)
private theorem p7914949649 : Nat.Prime 7914949649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (47, 1), (10525199, 1)]) (.cons p2 (.cons p47 (.cons p10525199 .nil))) (by decide +kernel)
private theorem row22240 : Covered 22240 22241 :=
  one (certified_pair (j:=22240) (d:=495) p7914948659 p7914949649 (by decide +kernel))
private theorem p7915660829 : Nat.Prime 7915660829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (103, 1), (3623, 1), (5303, 1)]) (.cons p2 (.cons p103 (.cons p3623 (.cons p5303 .nil)))) (by decide +kernel)
private theorem p2462869 : Nat.Prime 2462869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (37, 1), (43, 2)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p7915660967 : Nat.Prime 7915660967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1607, 1), (2462869, 1)]) (.cons p2 (.cons p1607 (.cons p2462869 .nil))) (by decide +kernel)
private theorem row22241 : Covered 22241 22242 :=
  one (certified_pair (j:=22241) (d:=69) p7915660829 p7915660967 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p30809 : Nat.Prime 30809 :=
  certified_prime (a:=3) (f:=[(2, 3), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p7916372551 : Nat.Prime 7916372551 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3, 2), (5, 2), (571, 1), (30809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p571 (.cons p30809 .nil))))) (by decide +kernel)
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p38805749 : Nat.Prime 38805749 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (79, 1), (3319, 1)]) (.cons p2 (.cons p37 (.cons p79 (.cons p3319 .nil)))) (by decide +kernel)
private theorem p7916372797 : Nat.Prime 7916372797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (38805749, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p38805749 .nil)))) (by decide +kernel)
private theorem row22242 : Covered 22242 22243 :=
  one (certified_pair (j:=22242) (d:=123) p7916372551 p7916372797 (by decide +kernel))
private theorem p890761 : Nat.Prime 890761 :=
  certified_prime (a:=34) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p571 .nil))))) (by decide +kernel)
private theorem p179933723 : Nat.Prime 179933723 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (890761, 1)]) (.cons p2 (.cons p101 (.cons p890761 .nil))) (by decide +kernel)
private theorem p7917083813 : Nat.Prime 7917083813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (179933723, 1)]) (.cons p2 (.cons p11 (.cons p179933723 .nil))) (by decide +kernel)
private theorem p7917085151 : Nat.Prime 7917085151 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 2), (13, 1), (67, 1), (107, 1), (1699, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p67 (.cons p107 (.cons p1699 .nil)))))) (by decide +kernel)
private theorem row22243 : Covered 22243 22244 :=
  one (certified_pair (j:=22243) (d:=669) p7917083813 p7917085151 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p41672611 : Nat.Prime 41672611 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (17, 1), (1297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p1297 .nil)))))) (by decide +kernel)
private theorem p7917796091 : Nat.Prime 7917796091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (41672611, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p41672611 .nil)))) (by decide +kernel)
private theorem p1388113 : Nat.Prime 1388113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 2), (239, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p239 .nil)))) (by decide +kernel)
private theorem p7917796553 : Nat.Prime 7917796553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (31, 1), (1388113, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p1388113 .nil)))) (by decide +kernel)
private theorem row22244 : Covered 22244 22245 :=
  one (certified_pair (j:=22244) (d:=231) p7917796091 p7917796553 (by decide +kernel))
private theorem p100937 : Nat.Prime 100937 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p7918507651 : Nat.Prime 7918507651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (523, 1), (100937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p523 (.cons p100937 .nil))))) (by decide +kernel)
private theorem p13747411 : Nat.Prime 13747411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (103, 1), (1483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p1483 .nil))))) (by decide +kernel)
private theorem p7918508737 : Nat.Prime 7918508737 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 6), (3, 2), (13747411, 1)]) (.cons p2 (.cons p3 (.cons p13747411 .nil))) (by decide +kernel)
private theorem row22245 : Covered 22245 22246 :=
  one (certified_pair (j:=22245) (d:=543) p7918507651 p7918508737 (by decide +kernel))
private theorem p7919218037 : Nat.Prime 7919218037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (103, 1), (487, 1), (1361, 1)]) (.cons p2 (.cons p29 (.cons p103 (.cons p487 (.cons p1361 .nil))))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7919222159 : Nat.Prime 7919222159 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (53, 1), (149, 1), (257, 1), (1951, 1)]) (.cons p2 (.cons p53 (.cons p149 (.cons p257 (.cons p1951 .nil))))) (by decide +kernel)
private theorem row22246 : Covered 22246 22247 :=
  one (certified_pair (j:=22246) (d:=2061) p7919218037 p7919222159 (by decide +kernel))
private theorem p136550551 : Nat.Prime 136550551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (197, 1), (4621, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 (.cons p4621 .nil))))) (by decide +kernel)
private theorem p7919931959 : Nat.Prime 7919931959 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (29, 1), (136550551, 1)]) (.cons p2 (.cons p29 (.cons p136550551 .nil))) (by decide +kernel)
private theorem p9473603 : Nat.Prime 9473603 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (97, 1), (1039, 1)]) (.cons p2 (.cons p47 (.cons p97 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p7919932109 : Nat.Prime 7919932109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (9473603, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p9473603 .nil)))) (by decide +kernel)
private theorem row22247 : Covered 22247 22248 :=
  one (certified_pair (j:=22247) (d:=75) p7919931959 p7919932109 (by decide +kernel))
private theorem p7920643963 : Nat.Prime 7920643963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 2), (47491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p47491 .nil)))))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p7920644041 : Nat.Prime 7920644041 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (41, 1), (137, 1), (3917, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p137 (.cons p3917 .nil)))))) (by decide +kernel)
private theorem row22248 : Covered 22248 22249 :=
  one (certified_pair (j:=22248) (d:=39) p7920643963 p7920644041 (by decide +kernel))
private theorem p93199 : Nat.Prime 93199 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (317, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p317 .nil)))) (by decide +kernel)
private theorem p7921355807 : Nat.Prime 7921355807 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (467, 1), (93199, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p467 (.cons p93199 .nil))))) (by decide +kernel)
private theorem p7921356197 : Nat.Prime 7921356197 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (13, 1), (19, 1), (37, 1), (337, 1), (643, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p37 (.cons p337 (.cons p643 .nil)))))) (by decide +kernel)
private theorem row22249 : Covered 22249 22250 :=
  one (certified_pair (j:=22249) (d:=195) p7921355807 p7921356197 (by decide +kernel))
private theorem p112507 : Nat.Prime 112507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p7922067899 : Nat.Prime 7922067899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (109, 1), (112507, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p109 (.cons p112507 .nil))))) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p7922068169 : Nat.Prime 7922068169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (197, 1), (311, 1), (2309, 1)]) (.cons p2 (.cons p7 (.cons p197 (.cons p311 (.cons p2309 .nil))))) (by decide +kernel)
private theorem row22250 : Covered 22250 22251 :=
  one (certified_pair (j:=22250) (d:=135) p7922067899 p7922068169 (by decide +kernel))
private theorem p5367737 : Nat.Prime 5367737 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (181, 1), (337, 1)]) (.cons p2 (.cons p11 (.cons p181 (.cons p337 .nil)))) (by decide +kernel)
private theorem p1320463303 : Nat.Prime 1320463303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (5367737, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p5367737 .nil)))) (by decide +kernel)
private theorem p7922779819 : Nat.Prime 7922779819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1320463303, 1)]) (.cons p2 (.cons p3 (.cons p1320463303 .nil))) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p28879 : Nat.Prime 28879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4813, 1)]) (.cons p2 (.cons p3 (.cons p4813 .nil))) (by decide +kernel)
private theorem p7922780377 : Nat.Prime 7922780377 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (23, 1), (71, 1), (28879, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p71 (.cons p28879 .nil)))))) (by decide +kernel)
private theorem row22251 : Covered 22251 22252 :=
  one (certified_pair (j:=22251) (d:=279) p7922779819 p7922780377 (by decide +kernel))
private theorem p7923491687 : Nat.Prime 7923491687 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (11, 1), (31, 1), (73, 1), (167, 1), (953, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p73 (.cons p167 (.cons p953 .nil)))))) (by decide +kernel)
private theorem p78919 : Nat.Prime 78919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1879 .nil)))) (by decide +kernel)
private theorem p315677 : Nat.Prime 315677 :=
  certified_prime (a:=2) (f:=[(2, 2), (78919, 1)]) (.cons p2 (.cons p78919 .nil)) (by decide +kernel)
private theorem p7923492701 : Nat.Prime 7923492701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (251, 1), (315677, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p315677 .nil)))) (by decide +kernel)
private theorem row22252 : Covered 22252 22253 :=
  one (certified_pair (j:=22252) (d:=507) p7923491687 p7923492701 (by decide +kernel))
private theorem p6548929 : Nat.Prime 6548929 :=
  certified_prime (a:=22) (f:=[(2, 6), (3, 1), (23, 1), (1483, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1483 .nil)))) (by decide +kernel)
private theorem p7924204091 : Nat.Prime 7924204091 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11, 2), (6548929, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6548929 .nil)))) (by decide +kernel)
private theorem p9601 : Nat.Prime 9601 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7924204553 : Nat.Prime 7924204553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (83, 1), (113, 1), (9601, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p113 (.cons p9601 .nil))))) (by decide +kernel)
private theorem row22253 : Covered 22253 22254 :=
  one (certified_pair (j:=22253) (d:=231) p7924204091 p7924204553 (by decide +kernel))
private theorem p67891 : Nat.Prime 67891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p73 .nil))))) (by decide +kernel)
private theorem p7924916431 : Nat.Prime 7924916431 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (1297, 1), (67891, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1297 (.cons p67891 .nil))))) (by decide +kernel)
private theorem p365473 : Nat.Prime 365473 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 5), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p7924916533 : Nat.Prime 7924916533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (139, 1), (365473, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p139 (.cons p365473 .nil))))) (by decide +kernel)
private theorem row22254 : Covered 22254 22255 :=
  one (certified_pair (j:=22254) (d:=51) p7924916431 p7924916533 (by decide +kernel))
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2365859 : Nat.Prime 2365859 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (31, 1), (3469, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p3469 .nil)))) (by decide +kernel)
private theorem p7925627651 : Nat.Prime 7925627651 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 2), (67, 1), (2365859, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p2365859 .nil)))) (by decide +kernel)
private theorem p7925629697 : Nat.Prime 7925629697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (37, 1), (419, 1), (1997, 1)]) (.cons p2 (.cons p37 (.cons p419 (.cons p1997 .nil)))) (by decide +kernel)
private theorem row22255 : Covered 22255 22256 :=
  one (certified_pair (j:=22255) (d:=1023) p7925627651 p7925629697 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p7926340673 : Nat.Prime 7926340673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (43, 1), (683, 1), (4217, 1)]) (.cons p2 (.cons p43 (.cons p683 (.cons p4217 .nil)))) (by decide +kernel)
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p47497 : Nat.Prime 47497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1979, 1)]) (.cons p2 (.cons p3 (.cons p1979 .nil))) (by decide +kernel)
private theorem p189989 : Nat.Prime 189989 :=
  certified_prime (a:=2) (f:=[(2, 2), (47497, 1)]) (.cons p2 (.cons p47497 .nil)) (by decide +kernel)
private theorem p283083611 : Nat.Prime 283083611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (149, 1), (189989, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p189989 .nil)))) (by decide +kernel)
private theorem p566167223 : Nat.Prime 566167223 :=
  certified_prime (a:=5) (f:=[(2, 1), (283083611, 1)]) (.cons p2 (.cons p283083611 .nil)) (by decide +kernel)
private theorem p7926341123 : Nat.Prime 7926341123 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (566167223, 1)]) (.cons p2 (.cons p7 (.cons p566167223 .nil))) (by decide +kernel)
private theorem row22256 : Covered 22256 22257 :=
  one (certified_pair (j:=22256) (d:=225) p7926340673 p7926341123 (by decide +kernel))
private theorem p67493 : Nat.Prime 67493 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (359, 1)]) (.cons p2 (.cons p47 (.cons p359 .nil))) (by decide +kernel)
private theorem p7927052851 : Nat.Prime 7927052851 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (5, 2), (29, 1), (67493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p67493 .nil))))) (by decide +kernel)
private theorem p10453 : Nat.Prime 10453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7927053457 : Nat.Prime 7927053457 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (37, 1), (61, 1), (10453, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p61 (.cons p10453 .nil)))))) (by decide +kernel)
private theorem row22257 : Covered 22257 22258 :=
  one (certified_pair (j:=22257) (d:=303) p7927052851 p7927053457 (by decide +kernel))
private theorem p7321 : Nat.Prime 7321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p49548529 : Nat.Prime 49548529 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (47, 1), (7321, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p7321 .nil)))) (by decide +kernel)
private theorem p7927764641 : Nat.Prime 7927764641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (49548529, 1)]) (.cons p2 (.cons p5 (.cons p49548529 .nil))) (by decide +kernel)
private theorem p153997 : Nat.Prime 153997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p313 .nil)))) (by decide +kernel)
private theorem p12011767 : Nat.Prime 12011767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (153997, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p153997 .nil)))) (by decide +kernel)
private theorem p360353011 : Nat.Prime 360353011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (12011767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12011767 .nil)))) (by decide +kernel)
private theorem p7927766243 : Nat.Prime 7927766243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (360353011, 1)]) (.cons p2 (.cons p11 (.cons p360353011 .nil))) (by decide +kernel)
private theorem row22258 : Covered 22258 22259 :=
  one (certified_pair (j:=22258) (d:=801) p7927764641 p7927766243 (by decide +kernel))
private theorem p4657 : Nat.Prime 4657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p7928477303 : Nat.Prime 7928477303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (181, 1), (4657, 1), (4703, 1)]) (.cons p2 (.cons p181 (.cons p4657 (.cons p4703 .nil)))) (by decide +kernel)
private theorem p15247073 : Nat.Prime 15247073 :=
  certified_prime (a:=3) (f:=[(2, 5), (61, 1), (73, 1), (107, 1)]) (.cons p2 (.cons p61 (.cons p73 (.cons p107 .nil)))) (by decide +kernel)
private theorem p30494147 : Nat.Prime 30494147 :=
  certified_prime (a:=2) (f:=[(2, 1), (15247073, 1)]) (.cons p2 (.cons p15247073 .nil)) (by decide +kernel)
private theorem p7928478221 : Nat.Prime 7928478221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (30494147, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p30494147 .nil)))) (by decide +kernel)
private theorem row22259 : Covered 22259 22260 :=
  one (certified_pair (j:=22259) (d:=459) p7928477303 p7928478221 (by decide +kernel))
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p253361 : Nat.Prime 253361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (3167, 1)]) (.cons p2 (.cons p5 (.cons p3167 .nil))) (by decide +kernel)
private theorem p2026889 : Nat.Prime 2026889 :=
  certified_prime (a:=3) (f:=[(2, 3), (253361, 1)]) (.cons p2 (.cons p253361 .nil)) (by decide +kernel)
private theorem p7929189769 : Nat.Prime 7929189769 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (163, 1), (2026889, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p2026889 .nil)))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p7639 : Nat.Prime 7639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p62930083 : Nat.Prime 62930083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1373, 1), (7639, 1)]) (.cons p2 (.cons p3 (.cons p1373 (.cons p7639 .nil)))) (by decide +kernel)
private theorem p7929190459 : Nat.Prime 7929190459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (62930083, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p62930083 .nil)))) (by decide +kernel)
private theorem row22260 : Covered 22260 22261 :=
  one (certified_pair (j:=22260) (d:=345) p7929189769 p7929190459 (by decide +kernel))
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p283210793 : Nat.Prime 283210793 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (359, 1), (3181, 1)]) (.cons p2 (.cons p31 (.cons p359 (.cons p3181 .nil)))) (by decide +kernel)
private theorem p566421587 : Nat.Prime 566421587 :=
  certified_prime (a:=2) (f:=[(2, 1), (283210793, 1)]) (.cons p2 (.cons p283210793 .nil)) (by decide +kernel)
private theorem p7929902219 : Nat.Prime 7929902219 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (566421587, 1)]) (.cons p2 (.cons p7 (.cons p566421587 .nil))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p350137 : Nat.Prime 350137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (1621, 1)]) (.cons p2 (.cons p3 (.cons p1621 .nil))) (by decide +kernel)
private theorem p7929902777 : Nat.Prime 7929902777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (149, 1), (350137, 1)]) (.cons p2 (.cons p19 (.cons p149 (.cons p350137 .nil)))) (by decide +kernel)
private theorem row22261 : Covered 22261 22262 :=
  one (certified_pair (j:=22261) (d:=279) p7929902219 p7929902777 (by decide +kernel))
private theorem p3973253 : Nat.Prime 3973253 :=
  certified_prime (a:=2) (f:=[(2, 2), (863, 1), (1151, 1)]) (.cons p2 (.cons p863 (.cons p1151 .nil))) (by decide +kernel)
private theorem p7946507 : Nat.Prime 7946507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3973253, 1)]) (.cons p2 (.cons p3973253 .nil)) (by decide +kernel)
private theorem p7930613987 : Nat.Prime 7930613987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (499, 1), (7946507, 1)]) (.cons p2 (.cons p499 (.cons p7946507 .nil))) (by decide +kernel)
private theorem p7080907 : Nat.Prime 7080907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p3181 .nil))))) (by decide +kernel)
private theorem p7930615841 : Nat.Prime 7930615841 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 5), (5, 1), (7, 1), (7080907, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7080907 .nil)))) (by decide +kernel)
private theorem row22262 : Covered 22262 22263 :=
  one (certified_pair (j:=22262) (d:=927) p7930613987 p7930615841 (by decide +kernel))
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p132188783 : Nat.Prime 132188783 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1229, 1), (4889, 1)]) (.cons p2 (.cons p11 (.cons p1229 (.cons p4889 .nil)))) (by decide +kernel)
private theorem p7931326981 : Nat.Prime 7931326981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (132188783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p132188783 .nil)))) (by decide +kernel)
private theorem p16319 : Nat.Prime 16319 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (199, 1)]) (.cons p2 (.cons p41 (.cons p199 .nil))) (by decide +kernel)
private theorem p7931327743 : Nat.Prime 7931327743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (31, 1), (67, 1), (16319, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p67 (.cons p16319 .nil)))))) (by decide +kernel)
private theorem row22263 : Covered 22263 22264 :=
  one (certified_pair (j:=22263) (d:=381) p7931326981 p7931327743 (by decide +kernel))
private theorem p14851 : Nat.Prime 14851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4187983 : Nat.Prime 4187983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (14851, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p14851 .nil)))) (by decide +kernel)
private theorem p7932039803 : Nat.Prime 7932039803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (947, 1), (4187983, 1)]) (.cons p2 (.cons p947 (.cons p4187983 .nil))) (by decide +kernel)
private theorem p198300997 : Nat.Prime 198300997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (61, 1), (73, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p73 (.cons p1237 .nil))))) (by decide +kernel)
private theorem p7932039881 : Nat.Prime 7932039881 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (198300997, 1)]) (.cons p2 (.cons p5 (.cons p198300997 .nil))) (by decide +kernel)
private theorem row22264 : Covered 22264 22265 :=
  one (certified_pair (j:=22264) (d:=39) p7932039803 p7932039881 (by decide +kernel))
private theorem p7932752189 : Nat.Prime 7932752189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (157, 1), (337, 1), (37483, 1)]) (.cons p2 (.cons p157 (.cons p337 (.cons p37483 .nil)))) (by decide +kernel)
private theorem p266683 : Nat.Prime 266683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 2), (263, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p263 .nil)))) (by decide +kernel)
private theorem p7932752519 : Nat.Prime 7932752519 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (107, 1), (139, 1), (266683, 1)]) (.cons p2 (.cons p107 (.cons p139 (.cons p266683 .nil)))) (by decide +kernel)
private theorem row22265 : Covered 22265 22266 :=
  one (certified_pair (j:=22265) (d:=165) p7932752189 p7932752519 (by decide +kernel))
private theorem p6287 : Nat.Prime 6287 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p7 (.cons p449 .nil))) (by decide +kernel)
private theorem p8089 : Nat.Prime 8089 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p101711087 : Nat.Prime 101711087 :=
  certified_prime (a:=5) (f:=[(2, 1), (6287, 1), (8089, 1)]) (.cons p2 (.cons p6287 (.cons p8089 .nil))) (by decide +kernel)
private theorem p7933464787 : Nat.Prime 7933464787 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (101711087, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101711087 .nil)))) (by decide +kernel)
private theorem p34369 : Nat.Prime 34369 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p7933465009 : Nat.Prime 7933465009 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 2), (7, 1), (229, 1), (34369, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 (.cons p34369 .nil))))) (by decide +kernel)
private theorem row22266 : Covered 22266 22267 :=
  one (certified_pair (j:=22266) (d:=111) p7933464787 p7933465009 (by decide +kernel))
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p793417717 : Nat.Prime 793417717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (13, 1), (47, 1), (5153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p47 (.cons p5153 .nil)))))) (by decide +kernel)
private theorem p7934177171 : Nat.Prime 7934177171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (793417717, 1)]) (.cons p2 (.cons p5 (.cons p793417717 .nil))) (by decide +kernel)
private theorem p7129 : Nat.Prime 7129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p7934177777 : Nat.Prime 7934177777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (7, 1), (19, 1), (523, 1), (7129, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p523 (.cons p7129 .nil))))) (by decide +kernel)
private theorem row22267 : Covered 22267 22268 :=
  one (certified_pair (j:=22267) (d:=303) p7934177171 p7934177777 (by decide +kernel))
private theorem p55931 : Nat.Prime 55931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p47 .nil))))) (by decide +kernel)
private theorem p111863 : Nat.Prime 111863 :=
  certified_prime (a:=5) (f:=[(2, 1), (55931, 1)]) (.cons p2 (.cons p55931 .nil)) (by decide +kernel)
private theorem p7934890043 : Nat.Prime 7934890043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (1223, 1), (111863, 1)]) (.cons p2 (.cons p29 (.cons p1223 (.cons p111863 .nil)))) (by decide +kernel)
private theorem p471193 : Nat.Prime 471193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p677 .nil)))) (by decide +kernel)
private theorem p7934890121 : Nat.Prime 7934890121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (421, 1), (471193, 1)]) (.cons p2 (.cons p5 (.cons p421 (.cons p471193 .nil)))) (by decide +kernel)
private theorem row22268 : Covered 22268 22269 :=
  one (certified_pair (j:=22268) (d:=39) p7934890043 p7934890121 (by decide +kernel))
private theorem p190357 : Nat.Prime 190357 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (29, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p547 .nil)))) (by decide +kernel)
private theorem p7935602617 : Nat.Prime 7935602617 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 3), (193, 1), (190357, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p190357 .nil)))) (by decide +kernel)
private theorem p62921 : Nat.Prime 62921 :=
  certified_prime (a:=14) (f:=[(2, 3), (5, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1258421 : Nat.Prime 1258421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (62921, 1)]) (.cons p2 (.cons p5 (.cons p62921 .nil))) (by decide +kernel)
private theorem p7935602827 : Nat.Prime 7935602827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1051, 1), (1258421, 1)]) (.cons p2 (.cons p3 (.cons p1051 (.cons p1258421 .nil)))) (by decide +kernel)
private theorem row22269 : Covered 22269 22270 :=
  one (certified_pair (j:=22269) (d:=105) p7935602617 p7935602827 (by decide +kernel))
private theorem p52813 : Nat.Prime 52813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p248009849 : Nat.Prime 248009849 :=
  certified_prime (a:=3) (f:=[(2, 3), (587, 1), (52813, 1)]) (.cons p2 (.cons p587 (.cons p52813 .nil))) (by decide +kernel)
private theorem p7936315169 : Nat.Prime 7936315169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (248009849, 1)]) (.cons p2 (.cons p248009849 .nil)) (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p25349 : Nat.Prime 25349 :=
  certified_prime (a:=2) (f:=[(2, 2), (6337, 1)]) (.cons p2 (.cons p6337 .nil)) (by decide +kernel)
private theorem p7936315619 : Nat.Prime 7936315619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (19, 1), (107, 1), (25349, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p107 (.cons p25349 .nil)))))) (by decide +kernel)
private theorem row22270 : Covered 22270 22271 :=
  one (certified_pair (j:=22270) (d:=225) p7936315169 p7936315619 (by decide +kernel))
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p38333 : Nat.Prime 38333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 2)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p76667 : Nat.Prime 76667 :=
  certified_prime (a:=2) (f:=[(2, 1), (38333, 1)]) (.cons p2 (.cons p38333 .nil)) (by decide +kernel)
private theorem p7937027843 : Nat.Prime 7937027843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (1399, 1), (76667, 1)]) (.cons p2 (.cons p37 (.cons p1399 (.cons p76667 .nil)))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p2818547 : Nat.Prime 2818547 :=
  certified_prime (a:=2) (f:=[(2, 1), (739, 1), (1907, 1)]) (.cons p2 (.cons p739 (.cons p1907 .nil))) (by decide +kernel)
private theorem p7937028353 : Nat.Prime 7937028353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (11, 1), (2818547, 1)]) (.cons p2 (.cons p11 (.cons p2818547 .nil))) (by decide +kernel)
private theorem row22271 : Covered 22271 22272 :=
  one (certified_pair (j:=22271) (d:=255) p7937027843 p7937028353 (by decide +kernel))
private theorem p19993 : Nat.Prime 19993 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7937740819 : Nat.Prime 7937740819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (137, 1), (19993, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p137 (.cons p19993 .nil)))))) (by decide +kernel)
private theorem p33811 : Nat.Prime 33811 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p7937740849 : Nat.Prime 7937740849 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (67, 1), (73, 1), (33811, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p73 (.cons p33811 .nil))))) (by decide +kernel)
private theorem row22272 : Covered 22272 22273 :=
  one (certified_pair (j:=22272) (d:=15) p7937740819 p7937740849 (by decide +kernel))
private theorem p12601 : Nat.Prime 12601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p7938453587 : Nat.Prime 7938453587 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (2647, 1), (12601, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p2647 (.cons p12601 .nil))))) (by decide +kernel)
private theorem p12007 : Nat.Prime 12007 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5114983 : Nat.Prime 5114983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (12007, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p12007 .nil)))) (by decide +kernel)
private theorem p7938453617 : Nat.Prime 7938453617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (97, 1), (5114983, 1)]) (.cons p2 (.cons p97 (.cons p5114983 .nil))) (by decide +kernel)
private theorem row22273 : Covered 22273 22274 :=
  one (certified_pair (j:=22273) (d:=15) p7938453587 p7938453617 (by decide +kernel))
private theorem p70885411 : Nat.Prime 70885411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (131, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p131 (.cons p1061 .nil)))))) (by decide +kernel)
private theorem p7939166033 : Nat.Prime 7939166033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (70885411, 1)]) (.cons p2 (.cons p7 (.cons p70885411 .nil))) (by decide +kernel)
private theorem p6047 : Nat.Prime 6047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3023, 1)]) (.cons p2 (.cons p3023 .nil)) (by decide +kernel)
private theorem p7723 : Nat.Prime 7723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7939166771 : Nat.Prime 7939166771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (6047, 1), (7723, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p6047 (.cons p7723 .nil))))) (by decide +kernel)
private theorem row22274 : Covered 22274 22275 :=
  one (certified_pair (j:=22274) (d:=369) p7939166033 p7939166771 (by decide +kernel))
private theorem p7939879111 : Nat.Prime 7939879111 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (193, 1), (199, 1), (2297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p199 (.cons p2297 .nil)))))) (by decide +kernel)
private theorem p55138051 : Nat.Prime 55138051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 2), (11, 1), (47, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p661656613 : Nat.Prime 661656613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (55138051, 1)]) (.cons p2 (.cons p3 (.cons p55138051 .nil))) (by decide +kernel)
private theorem p7939879357 : Nat.Prime 7939879357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (661656613, 1)]) (.cons p2 (.cons p3 (.cons p661656613 .nil))) (by decide +kernel)
private theorem row22275 : Covered 22275 22276 :=
  one (certified_pair (j:=22275) (d:=123) p7939879111 p7939879357 (by decide +kernel))
private theorem p6133 : Nat.Prime 6133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p7940591357 : Nat.Prime 7940591357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (173, 1), (1871, 1), (6133, 1)]) (.cons p2 (.cons p173 (.cons p1871 (.cons p6133 .nil)))) (by decide +kernel)
private theorem p36691 : Nat.Prime 36691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p7940592839 : Nat.Prime 7940592839 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (241, 1), (449, 1), (36691, 1)]) (.cons p2 (.cons p241 (.cons p449 (.cons p36691 .nil)))) (by decide +kernel)
private theorem row22276 : Covered 22276 22277 :=
  one (certified_pair (j:=22276) (d:=741) p7940591357 p7940592839 (by decide +kernel))
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p2734609 : Nat.Prime 2734609 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (23, 1), (2477, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2477 .nil)))) (by decide +kernel)
private theorem p360968389 : Nat.Prime 360968389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (2734609, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2734609 .nil)))) (by decide +kernel)
private theorem p7941304559 : Nat.Prime 7941304559 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (360968389, 1)]) (.cons p2 (.cons p11 (.cons p360968389 .nil))) (by decide +kernel)
private theorem p2233213 : Nat.Prime 2233213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (149, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p1249 .nil)))) (by decide +kernel)
private theorem p7941305429 : Nat.Prime 7941305429 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (127, 1), (2233213, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p2233213 .nil)))) (by decide +kernel)
private theorem row22277 : Covered 22277 22278 :=
  one (certified_pair (j:=22277) (d:=435) p7941304559 p7941305429 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p689411 : Nat.Prime 689411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p971 .nil)))) (by decide +kernel)
private theorem p4136467 : Nat.Prime 4136467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (689411, 1)]) (.cons p2 (.cons p3 (.cons p689411 .nil))) (by decide +kernel)
private theorem p16545869 : Nat.Prime 16545869 :=
  certified_prime (a:=2) (f:=[(2, 2), (4136467, 1)]) (.cons p2 (.cons p4136467 .nil)) (by decide +kernel)
private theorem p7942017121 : Nat.Prime 7942017121 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (16545869, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16545869 .nil)))) (by decide +kernel)
private theorem p34031 : Nat.Prime 34031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (41, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p83 .nil)))) (by decide +kernel)
private theorem p120333617 : Nat.Prime 120333617 :=
  certified_prime (a:=5) (f:=[(2, 4), (13, 1), (17, 1), (34031, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p34031 .nil)))) (by decide +kernel)
private theorem p7942018723 : Nat.Prime 7942018723 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (120333617, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p120333617 .nil)))) (by decide +kernel)
private theorem row22278 : Covered 22278 22279 :=
  one (certified_pair (j:=22278) (d:=801) p7942017121 p7942018723 (by decide +kernel))
private theorem p41479 : Nat.Prime 41479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p223 .nil)))) (by decide +kernel)
private theorem p7942730753 : Nat.Prime 7942730753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 10), (11, 1), (17, 1), (41479, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p41479 .nil)))) (by decide +kernel)
private theorem p152833 : Nat.Prime 152833 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p7942731011 : Nat.Prime 7942731011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (5197, 1), (152833, 1)]) (.cons p2 (.cons p5 (.cons p5197 (.cons p152833 .nil)))) (by decide +kernel)
private theorem row22279 : Covered 22279 22280 :=
  one (certified_pair (j:=22279) (d:=129) p7942730753 p7942731011 (by decide +kernel))
private theorem p76379267 : Nat.Prime 76379267 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (43, 1), (89, 1), (587, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p89 (.cons p587 .nil))))) (by decide +kernel)
private theorem p7943443769 : Nat.Prime 7943443769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (76379267, 1)]) (.cons p2 (.cons p13 (.cons p76379267 .nil))) (by decide +kernel)
private theorem p48131 : Nat.Prime 48131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (4813, 1)]) (.cons p2 (.cons p5 (.cons p4813 .nil))) (by decide +kernel)
private theorem p7943443979 : Nat.Prime 7943443979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (179, 1), (461, 1), (48131, 1)]) (.cons p2 (.cons p179 (.cons p461 (.cons p48131 .nil)))) (by decide +kernel)
private theorem row22280 : Covered 22280 22281 :=
  one (certified_pair (j:=22280) (d:=105) p7943443769 p7943443979 (by decide +kernel))
private theorem p8597 : Nat.Prime 8597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p307 .nil))) (by decide +kernel)
private theorem p68777 : Nat.Prime 68777 :=
  certified_prime (a:=3) (f:=[(2, 3), (8597, 1)]) (.cons p2 (.cons p8597 .nil)) (by decide +kernel)
private theorem p7944156163 : Nat.Prime 7944156163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (23, 1), (31, 1), (68777, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p68777 .nil))))) (by decide +kernel)
private theorem p401707 : Nat.Prime 401707 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (43, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p173 .nil)))) (by decide +kernel)
private theorem p7944157633 : Nat.Prime 7944157633 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 1), (103, 1), (401707, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p401707 .nil)))) (by decide +kernel)
private theorem row22281 : Covered 22281 22282 :=
  one (certified_pair (j:=22281) (d:=735) p7944156163 p7944157633 (by decide +kernel))
private theorem p187379 : Nat.Prime 187379 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (4931, 1)]) (.cons p2 (.cons p19 (.cons p4931 .nil))) (by decide +kernel)
private theorem p158897393 : Nat.Prime 158897393 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (187379, 1)]) (.cons p2 (.cons p53 (.cons p187379 .nil))) (by decide +kernel)
private theorem p7944869651 : Nat.Prime 7944869651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (158897393, 1)]) (.cons p2 (.cons p5 (.cons p158897393 .nil))) (by decide +kernel)
private theorem p117361 : Nat.Prime 117361 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p7944870257 : Nat.Prime 7944870257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (4231, 1), (117361, 1)]) (.cons p2 (.cons p4231 (.cons p117361 .nil))) (by decide +kernel)
private theorem row22282 : Covered 22282 22283 :=
  one (certified_pair (j:=22282) (d:=303) p7944869651 p7944870257 (by decide +kernel))
private theorem p1798457 : Nat.Prime 1798457 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (107, 1), (191, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p191 .nil)))) (by decide +kernel)
private theorem p7945583027 : Nat.Prime 7945583027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 2), (1798457, 1)]) (.cons p2 (.cons p47 (.cons p1798457 .nil))) (by decide +kernel)
private theorem p10903 : Nat.Prime 10903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p7945583057 : Nat.Prime 7945583057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (37, 1), (1231, 1), (10903, 1)]) (.cons p2 (.cons p37 (.cons p1231 (.cons p10903 .nil)))) (by decide +kernel)
private theorem row22283 : Covered 22283 22284 :=
  one (certified_pair (j:=22283) (d:=15) p7945583027 p7945583057 (by decide +kernel))
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p15559 : Nat.Prime 15559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p2593 .nil))) (by decide +kernel)
private theorem p2489441 : Nat.Prime 2489441 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (15559, 1)]) (.cons p2 (.cons p5 (.cons p15559 .nil))) (by decide +kernel)
private theorem p7946295673 : Nat.Prime 7946295673 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (2489441, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p2489441 .nil))))) (by decide +kernel)
private theorem p7946296651 : Nat.Prime 7946296651 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (31, 1), (149, 1), (3823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p149 (.cons p3823 .nil)))))) (by decide +kernel)
private theorem row22284 : Covered 22284 22285 :=
  one (certified_pair (j:=22284) (d:=489) p7946295673 p7946296651 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p1690853 : Nat.Prime 1690853 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (2837, 1)]) (.cons p2 (.cons p149 (.cons p2837 .nil))) (by decide +kernel)
private theorem p7947009101 : Nat.Prime 7947009101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (47, 1), (1690853, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1690853 .nil)))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1686547 : Nat.Prime 1686547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (43, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2179 .nil)))) (by decide +kernel)
private theorem p128177573 : Nat.Prime 128177573 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1686547, 1)]) (.cons p2 (.cons p19 (.cons p1686547 .nil))) (by decide +kernel)
private theorem p7947009527 : Nat.Prime 7947009527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (128177573, 1)]) (.cons p2 (.cons p31 (.cons p128177573 .nil))) (by decide +kernel)
private theorem row22285 : Covered 22285 22286 :=
  one (certified_pair (j:=22285) (d:=213) p7947009101 p7947009527 (by decide +kernel))
private theorem p16651 : Nat.Prime 16651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p45157513 : Nat.Prime 45157513 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (113, 1), (16651, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p16651 .nil)))) (by decide +kernel)
private theorem p180630053 : Nat.Prime 180630053 :=
  certified_prime (a:=2) (f:=[(2, 2), (45157513, 1)]) (.cons p2 (.cons p45157513 .nil)) (by decide +kernel)
private theorem p7947722333 : Nat.Prime 7947722333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (180630053, 1)]) (.cons p2 (.cons p11 (.cons p180630053 .nil))) (by decide +kernel)
private theorem p361260121 : Nat.Prime 361260121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (367, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p367 (.cons p631 .nil)))))) (by decide +kernel)
private theorem p7947722663 : Nat.Prime 7947722663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (361260121, 1)]) (.cons p2 (.cons p11 (.cons p361260121 .nil))) (by decide +kernel)
private theorem row22286 : Covered 22286 22287 :=
  one (certified_pair (j:=22286) (d:=165) p7947722333 p7947722663 (by decide +kernel))
private theorem p13033 : Nat.Prime 13033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p7948435711 : Nat.Prime 7948435711 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (701, 1), (13033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p701 (.cons p13033 .nil)))))) (by decide +kernel)
private theorem p7948435717 : Nat.Prime 7948435717 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 6), (13, 2), (127, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem row22287 : Covered 22287 22288 :=
  one (certified_pair (j:=22287) (d:=3) p7948435711 p7948435717 (by decide +kernel))
private theorem p1867751 : Nat.Prime 1867751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (31, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p241 .nil)))) (by decide +kernel)
private theorem p7949148257 : Nat.Prime 7949148257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (19, 1), (1867751, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1867751 .nil)))) (by decide +kernel)
private theorem p22974421 : Nat.Prime 22974421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (19, 1), (2879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p2879 .nil)))))) (by decide +kernel)
private theorem p7949149667 : Nat.Prime 7949149667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (173, 1), (22974421, 1)]) (.cons p2 (.cons p173 (.cons p22974421 .nil))) (by decide +kernel)
private theorem row22288 : Covered 22288 22289 :=
  one (certified_pair (j:=22288) (d:=705) p7949148257 p7949149667 (by decide +kernel))
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p7949862233 : Nat.Prime 7949862233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (23, 1), (1069, 1), (3109, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p1069 (.cons p3109 .nil))))) (by decide +kernel)
private theorem p7877 : Nat.Prime 7877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p179 .nil))) (by decide +kernel)
private theorem p7949862251 : Nat.Prime 7949862251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (11, 1), (367, 1), (7877, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p367 (.cons p7877 .nil))))) (by decide +kernel)
private theorem row22289 : Covered 22289 22290 :=
  one (certified_pair (j:=22289) (d:=9) p7949862233 p7949862251 (by decide +kernel))
private theorem p1853281 : Nat.Prime 1853281 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p7950575491 : Nat.Prime 7950575491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (1853281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p1853281 .nil)))))) (by decide +kernel)
private theorem p1294039 : Nat.Prime 1294039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (29, 1), (37, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p67 .nil))))) (by decide +kernel)
private theorem p7950575617 : Nat.Prime 7950575617 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 11), (3, 1), (1294039, 1)]) (.cons p2 (.cons p3 (.cons p1294039 .nil))) (by decide +kernel)
private theorem row22290 : Covered 22290 22291 :=
  one (certified_pair (j:=22290) (d:=63) p7950575491 p7950575617 (by decide +kernel))
private theorem p58417 : Nat.Prime 58417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p1217 .nil))) (by decide +kernel)
private theorem p233669 : Nat.Prime 233669 :=
  certified_prime (a:=2) (f:=[(2, 2), (58417, 1)]) (.cons p2 (.cons p58417 .nil)) (by decide +kernel)
private theorem p7951288733 : Nat.Prime 7951288733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (47, 1), (181, 1), (233669, 1)]) (.cons p2 (.cons p47 (.cons p181 (.cons p233669 .nil)))) (by decide +kernel)
private theorem p18289 : Nat.Prime 18289 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p7951289063 : Nat.Prime 7951289063 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (19, 1), (673, 1), (18289, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p673 (.cons p18289 .nil))))) (by decide +kernel)
private theorem row22291 : Covered 22291 22292 :=
  one (certified_pair (j:=22291) (d:=165) p7951288733 p7951289063 (by decide +kernel))
private theorem p16301 : Nat.Prime 16301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p32603 : Nat.Prime 32603 :=
  certified_prime (a:=2) (f:=[(2, 1), (16301, 1)]) (.cons p2 (.cons p16301 .nil)) (by decide +kernel)
private theorem p107459489 : Nat.Prime 107459489 :=
  certified_prime (a:=3) (f:=[(2, 5), (103, 1), (32603, 1)]) (.cons p2 (.cons p103 (.cons p32603 .nil))) (by decide +kernel)
private theorem p7952002187 : Nat.Prime 7952002187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (107459489, 1)]) (.cons p2 (.cons p37 (.cons p107459489 .nil))) (by decide +kernel)
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p7952002361 : Nat.Prime 7952002361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (1451, 1), (7211, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1451 (.cons p7211 .nil))))) (by decide +kernel)
private theorem row22292 : Covered 22292 22293 :=
  one (certified_pair (j:=22292) (d:=87) p7952002187 p7952002361 (by decide +kernel))
private theorem p3089633 : Nat.Prime 3089633 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (13, 1), (1061, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p7952715343 : Nat.Prime 7952715343 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (13, 1), (3089633, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p3089633 .nil))))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p131363 : Nat.Prime 131363 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (853, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p853 .nil)))) (by decide +kernel)
private theorem p7952716021 : Nat.Prime 7952716021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1009, 1), (131363, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1009 (.cons p131363 .nil))))) (by decide +kernel)
private theorem row22293 : Covered 22293 22294 :=
  one (certified_pair (j:=22293) (d:=339) p7952715343 p7952716021 (by decide +kernel))
private theorem p9067 : Nat.Prime 9067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p11297483 : Nat.Prime 11297483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (89, 1), (9067, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p9067 .nil)))) (by decide +kernel)
private theorem p7953428033 : Nat.Prime 7953428033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (11, 1), (11297483, 1)]) (.cons p2 (.cons p11 (.cons p11297483 .nil))) (by decide +kernel)
private theorem p12197 : Nat.Prime 12197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3049, 1)]) (.cons p2 (.cons p3049 .nil)) (by decide +kernel)
private theorem p951367 : Nat.Prime 951367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (12197, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p12197 .nil)))) (by decide +kernel)
private theorem p3805469 : Nat.Prime 3805469 :=
  certified_prime (a:=2) (f:=[(2, 2), (951367, 1)]) (.cons p2 (.cons p951367 .nil)) (by decide +kernel)
private theorem p7953430211 : Nat.Prime 7953430211 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (3805469, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p3805469 .nil))))) (by decide +kernel)
private theorem row22294 : Covered 22294 22295 :=
  one (certified_pair (j:=22294) (d:=1089) p7953428033 p7953430211 (by decide +kernel))
private theorem p10477 : Nat.Prime 10477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p2179217 : Nat.Prime 2179217 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (10477, 1)]) (.cons p2 (.cons p13 (.cons p10477 .nil))) (by decide +kernel)
private theorem p7954142051 : Nat.Prime 7954142051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (73, 1), (2179217, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p2179217 .nil)))) (by decide +kernel)
private theorem p5288659 : Nat.Prime 5288659 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (16631, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p16631 .nil)))) (by decide +kernel)
private theorem p7954143137 : Nat.Prime 7954143137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (47, 1), (5288659, 1)]) (.cons p2 (.cons p47 (.cons p5288659 .nil))) (by decide +kernel)
private theorem row22295 : Covered 22295 22296 :=
  one (certified_pair (j:=22295) (d:=543) p7954142051 p7954143137 (by decide +kernel))
private theorem p2162821 : Nat.Prime 2162821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (29, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p7954855639 : Nat.Prime 7954855639 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (613, 1), (2162821, 1)]) (.cons p2 (.cons p3 (.cons p613 (.cons p2162821 .nil)))) (by decide +kernel)
private theorem p211723 : Nat.Prime 211723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (71, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p7954856557 : Nat.Prime 7954856557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (101, 1), (211723, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 (.cons p211723 .nil))))) (by decide +kernel)
private theorem row22296 : Covered 22296 22297 :=
  one (certified_pair (j:=22296) (d:=459) p7954855639 p7954856557 (by decide +kernel))
private theorem p30497 : Nat.Prime 30497 :=
  certified_prime (a:=3) (f:=[(2, 5), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p7955569409 : Nat.Prime 7955569409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (1019, 1), (30497, 1)]) (.cons p2 (.cons p1019 (.cons p30497 .nil))) (by decide +kernel)
private theorem p65209589 : Nat.Prime 65209589 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (113, 1), (1621, 1)]) (.cons p2 (.cons p89 (.cons p113 (.cons p1621 .nil)))) (by decide +kernel)
private theorem p7955569859 : Nat.Prime 7955569859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (61, 1), (65209589, 1)]) (.cons p2 (.cons p61 (.cons p65209589 .nil))) (by decide +kernel)
private theorem row22297 : Covered 22297 22298 :=
  one (certified_pair (j:=22297) (d:=225) p7955569409 p7955569859 (by decide +kernel))
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7956283061 : Nat.Prime 7956283061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (19, 1), (811, 1), (2347, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p811 (.cons p2347 .nil)))))) (by decide +kernel)
private theorem p19596757 : Nat.Prime 19596757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (919, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p919 (.cons p1777 .nil)))) (by decide +kernel)
private theorem p7956283343 : Nat.Prime 7956283343 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (19596757, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p19596757 .nil)))) (by decide +kernel)
private theorem row22298 : Covered 22298 22299 :=
  one (certified_pair (j:=22298) (d:=141) p7956283061 p7956283343 (by decide +kernel))
private theorem p358811 : Nat.Prime 358811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (677, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p677 .nil)))) (by decide +kernel)
private theorem p2152867 : Nat.Prime 2152867 :=
  certified_prime (a:=37) (f:=[(2, 1), (3, 1), (358811, 1)]) (.cons p2 (.cons p3 (.cons p358811 .nil))) (by decide +kernel)
private theorem p7956996433 : Nat.Prime 7956996433 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (2152867, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p2152867 .nil))))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p141307 : Nat.Prime 141307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (2141, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2141 .nil)))) (by decide +kernel)
private theorem p7956997171 : Nat.Prime 7956997171 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (1877, 1), (141307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1877 (.cons p141307 .nil))))) (by decide +kernel)
private theorem row22299 : Covered 22299 22300 :=
  one (certified_pair (j:=22299) (d:=369) p7956996433 p7956997171 (by decide +kernel))
private theorem p85091 : Nat.Prime 85091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (67, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p127 .nil)))) (by decide +kernel)
private theorem p994713791 : Nat.Prime 994713791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (167, 1), (85091, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p167 (.cons p85091 .nil))))) (by decide +kernel)
private theorem p7957710329 : Nat.Prime 7957710329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (994713791, 1)]) (.cons p2 (.cons p994713791 .nil)) (by decide +kernel)
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p443771 : Nat.Prime 443771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (199, 1), (223, 1)]) (.cons p2 (.cons p5 (.cons p199 (.cons p223 .nil)))) (by decide +kernel)
private theorem p887543 : Nat.Prime 887543 :=
  certified_prime (a:=5) (f:=[(2, 1), (443771, 1)]) (.cons p2 (.cons p443771 .nil)) (by decide +kernel)
private theorem p7957710539 : Nat.Prime 7957710539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4483, 1), (887543, 1)]) (.cons p2 (.cons p4483 (.cons p887543 .nil))) (by decide +kernel)
private theorem row22300 : Covered 22300 22301 :=
  one (certified_pair (j:=22300) (d:=105) p7957710329 p7957710539 (by decide +kernel))
private theorem p6607 : Nat.Prime 6607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p6131297 : Nat.Prime 6131297 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (6607, 1)]) (.cons p2 (.cons p29 (.cons p6607 .nil))) (by decide +kernel)
private theorem p7958423507 : Nat.Prime 7958423507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (59, 1), (6131297, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p6131297 .nil)))) (by decide +kernel)
private theorem p21661 : Nat.Prime 21661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p22963 : Nat.Prime 22963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p89 .nil)))) (by decide +kernel)
private theorem p7958424689 : Nat.Prime 7958424689 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (21661, 1), (22963, 1)]) (.cons p2 (.cons p21661 (.cons p22963 .nil))) (by decide +kernel)
private theorem row22301 : Covered 22301 22302 :=
  one (certified_pair (j:=22301) (d:=591) p7958423507 p7958424689 (by decide +kernel))
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p124183 : Nat.Prime 124183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (6899, 1)]) (.cons p2 (.cons p3 (.cons p6899 .nil))) (by decide +kernel)
private theorem p7959136837 : Nat.Prime 7959136837 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (109, 1), (124183, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p124183 .nil))))) (by decide +kernel)
private theorem p16453 : Nat.Prime 16453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p7959138751 : Nat.Prime 7959138751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (5, 4), (43, 1), (16453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p16453 .nil))))) (by decide +kernel)
private theorem row22302 : Covered 22302 22303 :=
  one (certified_pair (j:=22302) (d:=957) p7959136837 p7959138751 (by decide +kernel))
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p7959851327 : Nat.Prime 7959851327 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (61, 1), (2539, 1), (3671, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p2539 (.cons p3671 .nil))))) (by decide +kernel)
private theorem p52081 : Nat.Prime 52081 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p7959851717 : Nat.Prime 7959851717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (2011, 1), (52081, 1)]) (.cons p2 (.cons p19 (.cons p2011 (.cons p52081 .nil)))) (by decide +kernel)
private theorem row22303 : Covered 22303 22304 :=
  one (certified_pair (j:=22303) (d:=195) p7959851327 p7959851717 (by decide +kernel))
private theorem p7960565243 : Nat.Prime 7960565243 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (107, 1), (389, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p107 (.cons p389 (.cons p719 .nil)))))) (by decide +kernel)
private theorem p2726221 : Nat.Prime 2726221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (6491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6491 .nil))))) (by decide +kernel)
private theorem p7960565321 : Nat.Prime 7960565321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (73, 1), (2726221, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p2726221 .nil)))) (by decide +kernel)
private theorem row22304 : Covered 22304 22305 :=
  one (certified_pair (j:=22304) (d:=39) p7960565243 p7960565321 (by decide +kernel))
private theorem p7867 : Nat.Prime 7867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p22877237 : Nat.Prime 22877237 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1), (7867, 1)]) (.cons p2 (.cons p727 (.cons p7867 .nil))) (by decide +kernel)
private theorem p7961278477 : Nat.Prime 7961278477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (22877237, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p22877237 .nil)))) (by decide +kernel)
private theorem p94811 : Nat.Prime 94811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (499, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p499 .nil)))) (by decide +kernel)
private theorem p7961279671 : Nat.Prime 7961279671 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (311, 1), (94811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 (.cons p94811 .nil))))) (by decide +kernel)
private theorem row22305 : Covered 22305 22306 :=
  one (certified_pair (j:=22305) (d:=597) p7961278477 p7961279671 (by decide +kernel))
private theorem p32801 : Nat.Prime 32801 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p852827 : Nat.Prime 852827 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (32801, 1)]) (.cons p2 (.cons p13 (.cons p32801 .nil))) (by decide +kernel)
private theorem p1990498219 : Nat.Prime 1990498219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (389, 1), (852827, 1)]) (.cons p2 (.cons p3 (.cons p389 (.cons p852827 .nil)))) (by decide +kernel)
private theorem p7961992877 : Nat.Prime 7961992877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1990498219, 1)]) (.cons p2 (.cons p1990498219 .nil)) (by decide +kernel)
private theorem p8416483 : Nat.Prime 8416483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (71, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p71 (.cons p859 .nil))))) (by decide +kernel)
private theorem p7961992919 : Nat.Prime 7961992919 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (43, 1), (8416483, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p8416483 .nil)))) (by decide +kernel)
private theorem row22306 : Covered 22306 22307 :=
  one (certified_pair (j:=22306) (d:=21) p7961992877 p7961992919 (by decide +kernel))
private theorem p3817213 : Nat.Prime 3817213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p1567 .nil))))) (by decide +kernel)
private theorem p7962706319 : Nat.Prime 7962706319 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (149, 1), (3817213, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p3817213 .nil)))) (by decide +kernel)
private theorem p1027181 : Nat.Prime 1027181 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p23 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p104772463 : Nat.Prime 104772463 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (1027181, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1027181 .nil)))) (by decide +kernel)
private theorem p7962707189 : Nat.Prime 7962707189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (104772463, 1)]) (.cons p2 (.cons p19 (.cons p104772463 .nil))) (by decide +kernel)
private theorem row22307 : Covered 22307 22308 :=
  one (certified_pair (j:=22307) (d:=435) p7962706319 p7962707189 (by decide +kernel))
private theorem p5479 : Nat.Prime 5479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p350657 : Nat.Prime 350657 :=
  certified_prime (a:=3) (f:=[(2, 6), (5479, 1)]) (.cons p2 (.cons p5479 .nil)) (by decide +kernel)
private theorem p7963420471 : Nat.Prime 7963420471 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (757, 1), (350657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p757 (.cons p350657 .nil))))) (by decide +kernel)
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p663618401 : Nat.Prime 663618401 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 2), (181, 1), (4583, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p4583 .nil)))) (by decide +kernel)
private theorem p7963420813 : Nat.Prime 7963420813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (663618401, 1)]) (.cons p2 (.cons p3 (.cons p663618401 .nil))) (by decide +kernel)
private theorem row22308 : Covered 22308 22309 :=
  one (certified_pair (j:=22308) (d:=171) p7963420471 p7963420813 (by decide +kernel))
private theorem p81083 : Nat.Prime 81083 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (571, 1)]) (.cons p2 (.cons p71 (.cons p571 .nil))) (by decide +kernel)
private theorem p7964134427 : Nat.Prime 7964134427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (67, 1), (733, 1), (81083, 1)]) (.cons p2 (.cons p67 (.cons p733 (.cons p81083 .nil)))) (by decide +kernel)
private theorem p7485089 : Nat.Prime 7485089 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (19, 1), (947, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p947 .nil)))) (by decide +kernel)
private theorem p7964134697 : Nat.Prime 7964134697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (7485089, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p7485089 .nil)))) (by decide +kernel)
private theorem row22309 : Covered 22309 22310 :=
  one (certified_pair (j:=22309) (d:=135) p7964134427 p7964134697 (by decide +kernel))
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p292933 : Nat.Prime 292933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (79, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p103 .nil)))) (by decide +kernel)
private theorem p7964848271 : Nat.Prime 7964848271 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (2719, 1), (292933, 1)]) (.cons p2 (.cons p5 (.cons p2719 (.cons p292933 .nil)))) (by decide +kernel)
private theorem p72997 : Nat.Prime 72997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p79 .nil))))) (by decide +kernel)
private theorem p86574443 : Nat.Prime 86574443 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1), (72997, 1)]) (.cons p2 (.cons p593 (.cons p72997 .nil))) (by decide +kernel)
private theorem p7964848757 : Nat.Prime 7964848757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (86574443, 1)]) (.cons p2 (.cons p23 (.cons p86574443 .nil))) (by decide +kernel)
private theorem row22310 : Covered 22310 22311 :=
  one (certified_pair (j:=22310) (d:=243) p7964848271 p7964848757 (by decide +kernel))
private theorem p147510403 : Nat.Prime 147510403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (947, 1), (1997, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p947 (.cons p1997 .nil))))) (by decide +kernel)
private theorem p7965561763 : Nat.Prime 7965561763 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 3), (147510403, 1)]) (.cons p2 (.cons p3 (.cons p147510403 .nil))) (by decide +kernel)
private theorem p7543147 : Nat.Prime 7543147 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (13, 2), (43, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p173 .nil))))) (by decide +kernel)
private theorem p7965563233 : Nat.Prime 7965563233 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (7543147, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7543147 .nil)))) (by decide +kernel)
private theorem row22311 : Covered 22311 22312 :=
  one (certified_pair (j:=22311) (d:=735) p7965561763 p7965563233 (by decide +kernel))
private theorem p7966276361 : Nat.Prime 7966276361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (4639, 1), (6133, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4639 (.cons p6133 .nil))))) (by decide +kernel)
private theorem p6221 : Nat.Prime 6221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p7966276667 : Nat.Prime 7966276667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (173, 1), (3701, 1), (6221, 1)]) (.cons p2 (.cons p173 (.cons p3701 (.cons p6221 .nil)))) (by decide +kernel)
private theorem row22312 : Covered 22312 22313 :=
  one (certified_pair (j:=22312) (d:=153) p7966276361 p7966276667 (by decide +kernel))
private theorem p6883 : Nat.Prime 6883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p41299 : Nat.Prime 41299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6883, 1)]) (.cons p2 (.cons p3 (.cons p6883 .nil))) (by decide +kernel)
private theorem p7966990091 : Nat.Prime 7966990091 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (101, 1), (191, 1), (41299, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p191 (.cons p41299 .nil))))) (by decide +kernel)
private theorem p994879 : Nat.Prime 994879 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (19, 1), (2909, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2909 .nil)))) (by decide +kernel)
private theorem p7966991033 : Nat.Prime 7966991033 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (11, 1), (13, 1), (994879, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p994879 .nil))))) (by decide +kernel)
private theorem row22313 : Covered 22313 22314 :=
  one (certified_pair (j:=22313) (d:=471) p7966990091 p7966991033 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p249521 : Nat.Prime 249521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (3119, 1)]) (.cons p2 (.cons p5 (.cons p3119 .nil))) (by decide +kernel)
private theorem p7967704573 : Nat.Prime 7967704573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (887, 1), (249521, 1)]) (.cons p2 (.cons p3 (.cons p887 (.cons p249521 .nil)))) (by decide +kernel)
private theorem p7967704711 : Nat.Prime 7967704711 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (61, 1), (107, 1), (5813, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 (.cons p107 (.cons p5813 .nil))))))) (by decide +kernel)
private theorem row22314 : Covered 22314 22315 :=
  one (certified_pair (j:=22314) (d:=69) p7967704573 p7967704711 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p996052331 : Nat.Prime 996052331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (257, 1), (4259, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p257 (.cons p4259 .nil)))))) (by decide +kernel)
private theorem p7968418649 : Nat.Prime 7968418649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (996052331, 1)]) (.cons p2 (.cons p996052331 .nil)) (by decide +kernel)
private theorem p3984209429 : Nat.Prime 3984209429 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (97, 1), (317, 1), (1117, 1)]) (.cons p2 (.cons p29 (.cons p97 (.cons p317 (.cons p1117 .nil))))) (by decide +kernel)
private theorem p7968418859 : Nat.Prime 7968418859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3984209429, 1)]) (.cons p2 (.cons p3984209429 .nil)) (by decide +kernel)
private theorem row22315 : Covered 22315 22316 :=
  one (certified_pair (j:=22315) (d:=105) p7968418649 p7968418859 (by decide +kernel))
private theorem p21149 : Nat.Prime 21149 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (311, 1)]) (.cons p2 (.cons p17 (.cons p311 .nil))) (by decide +kernel)
private theorem p42299 : Nat.Prime 42299 :=
  certified_prime (a:=2) (f:=[(2, 1), (21149, 1)]) (.cons p2 (.cons p21149 .nil)) (by decide +kernel)
private theorem p6344851 : Nat.Prime 6344851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (42299, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p42299 .nil)))) (by decide +kernel)
private theorem p3984566429 : Nat.Prime 3984566429 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (6344851, 1)]) (.cons p2 (.cons p157 (.cons p6344851 .nil))) (by decide +kernel)
private theorem p7969132859 : Nat.Prime 7969132859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3984566429, 1)]) (.cons p2 (.cons p3984566429 .nil)) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p26153 : Nat.Prime 26153 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (467, 1)]) (.cons p2 (.cons p7 (.cons p467 .nil))) (by decide +kernel)
private theorem p7969132937 : Nat.Prime 7969132937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (41, 1), (929, 1), (26153, 1)]) (.cons p2 (.cons p41 (.cons p929 (.cons p26153 .nil)))) (by decide +kernel)
private theorem row22316 : Covered 22316 22317 :=
  one (certified_pair (j:=22316) (d:=39) p7969132859 p7969132937 (by decide +kernel))
private theorem p10589 : Nat.Prime 10589 :=
  certified_prime (a:=2) (f:=[(2, 2), (2647, 1)]) (.cons p2 (.cons p2647 .nil)) (by decide +kernel)
private theorem p84713 : Nat.Prime 84713 :=
  certified_prime (a:=3) (f:=[(2, 3), (10589, 1)]) (.cons p2 (.cons p10589 .nil)) (by decide +kernel)
private theorem p169427 : Nat.Prime 169427 :=
  certified_prime (a:=2) (f:=[(2, 1), (84713, 1)]) (.cons p2 (.cons p84713 .nil)) (by decide +kernel)
private theorem p9487913 : Nat.Prime 9487913 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (169427, 1)]) (.cons p2 (.cons p7 (.cons p169427 .nil))) (by decide +kernel)
private theorem p7969846921 : Nat.Prime 7969846921 :=
  certified_prime_with_fuel (fuel:=33) (a:=37) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (9487913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p9487913 .nil))))) (by decide +kernel)
private theorem p354121 : Nat.Prime 354121 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p227 .nil))))) (by decide +kernel)
private theorem p7969847227 : Nat.Prime 7969847227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (31, 1), (354121, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p354121 .nil))))) (by decide +kernel)
private theorem row22317 : Covered 22317 22318 :=
  one (certified_pair (j:=22317) (d:=153) p7969846921 p7969847227 (by decide +kernel))
private theorem p92569 : Nat.Prime 92569 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p7970561177 : Nat.Prime 7970561177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (47, 1), (229, 1), (92569, 1)]) (.cons p2 (.cons p47 (.cons p229 (.cons p92569 .nil)))) (by decide +kernel)
private theorem p8209 : Nat.Prime 8209 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p13121 : Nat.Prime 13121 :=
  certified_prime (a:=7) (f:=[(2, 6), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p7970561387 : Nat.Prime 7970561387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (8209, 1), (13121, 1)]) (.cons p2 (.cons p37 (.cons p8209 (.cons p13121 .nil)))) (by decide +kernel)
private theorem row22318 : Covered 22318 22319 :=
  one (certified_pair (j:=22318) (d:=105) p7970561177 p7970561387 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1729127 : Nat.Prime 1729127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1), (1093, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p7971275471 : Nat.Prime 7971275471 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (461, 1), (1729127, 1)]) (.cons p2 (.cons p5 (.cons p461 (.cons p1729127 .nil)))) (by decide +kernel)
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p56131 : Nat.Prime 56131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p7971275573 : Nat.Prime 7971275573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (2731, 1), (56131, 1)]) (.cons p2 (.cons p13 (.cons p2731 (.cons p56131 .nil)))) (by decide +kernel)
private theorem row22319 : Covered 22319 22320 :=
  one (certified_pair (j:=22319) (d:=51) p7971275471 p7971275573 (by decide +kernel))
private theorem p15439 : Nat.Prime 15439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 .nil)))) (by decide +kernel)
private theorem p7971989407 : Nat.Prime 7971989407 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (2099, 1), (15439, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2099 (.cons p15439 .nil))))) (by decide +kernel)
private theorem p53923 : Nat.Prime 53923 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p43 .nil))))) (by decide +kernel)
private theorem p862769 : Nat.Prime 862769 :=
  certified_prime (a:=3) (f:=[(2, 4), (53923, 1)]) (.cons p2 (.cons p53923 .nil)) (by decide +kernel)
private theorem p1725539 : Nat.Prime 1725539 :=
  certified_prime (a:=2) (f:=[(2, 1), (862769, 1)]) (.cons p2 (.cons p862769 .nil)) (by decide +kernel)
private theorem p7971990181 : Nat.Prime 7971990181 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (1725539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p1725539 .nil)))))) (by decide +kernel)
private theorem row22320 : Covered 22320 22321 :=
  one (certified_pair (j:=22320) (d:=387) p7971989407 p7971990181 (by decide +kernel))
private theorem p1993175983 : Nat.Prime 1993175983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (53, 1), (97, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p53 (.cons p97 (.cons p181 .nil))))))) (by decide +kernel)
private theorem p7972703933 : Nat.Prime 7972703933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1993175983, 1)]) (.cons p2 (.cons p1993175983 .nil)) (by decide +kernel)
private theorem p237043 : Nat.Prime 237043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p7972704263 : Nat.Prime 7972704263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (67, 1), (251, 1), (237043, 1)]) (.cons p2 (.cons p67 (.cons p251 (.cons p237043 .nil)))) (by decide +kernel)
private theorem row22321 : Covered 22321 22322 :=
  one (certified_pair (j:=22321) (d:=165) p7972703933 p7972704263 (by decide +kernel))
private theorem p6348263 : Nat.Prime 6348263 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (97, 1), (761, 1)]) (.cons p2 (.cons p43 (.cons p97 (.cons p761 .nil)))) (by decide +kernel)
private theorem p7973418329 : Nat.Prime 7973418329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (157, 1), (6348263, 1)]) (.cons p2 (.cons p157 (.cons p6348263 .nil))) (by decide +kernel)
private theorem p349313 : Nat.Prime 349313 :=
  certified_prime (a:=3) (f:=[(2, 7), (2729, 1)]) (.cons p2 (.cons p2729 .nil)) (by decide +kernel)
private theorem p7973418539 : Nat.Prime 7973418539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (101, 1), (113, 1), (349313, 1)]) (.cons p2 (.cons p101 (.cons p113 (.cons p349313 .nil)))) (by decide +kernel)
private theorem row22322 : Covered 22322 22323 :=
  one (certified_pair (j:=22322) (d:=105) p7973418329 p7973418539 (by decide +kernel))
private theorem p12277 : Nat.Prime 12277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7974132487 : Nat.Prime 7974132487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (103, 1), (1051, 1), (12277, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p1051 (.cons p12277 .nil))))) (by decide +kernel)
private theorem p664511093 : Nat.Prime 664511093 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (19, 1), (67, 1), (103, 1), (181, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p67 (.cons p103 (.cons p181 .nil)))))) (by decide +kernel)
private theorem p7974133117 : Nat.Prime 7974133117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (664511093, 1)]) (.cons p2 (.cons p3 (.cons p664511093 .nil))) (by decide +kernel)
private theorem row22323 : Covered 22323 22324 :=
  one (certified_pair (j:=22323) (d:=315) p7974132487 p7974133117 (by decide +kernel))
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p459169 : Nat.Prime 459169 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (4783, 1)]) (.cons p2 (.cons p3 (.cons p4783 .nil))) (by decide +kernel)
private theorem p7974847193 : Nat.Prime 7974847193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (167, 1), (459169, 1)]) (.cons p2 (.cons p13 (.cons p167 (.cons p459169 .nil)))) (by decide +kernel)
private theorem p10973 : Nat.Prime 10973 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (211, 1)]) (.cons p2 (.cons p13 (.cons p211 .nil))) (by decide +kernel)
private theorem p7974847211 : Nat.Prime 7974847211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (6607, 1), (10973, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6607 (.cons p10973 .nil))))) (by decide +kernel)
private theorem row22324 : Covered 22324 22325 :=
  one (certified_pair (j:=22324) (d:=9) p7974847193 p7974847211 (by decide +kernel))
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p1867813 : Nat.Prime 1867813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (5021, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p5021 .nil)))) (by decide +kernel)
private theorem p7975561511 : Nat.Prime 7975561511 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1), (1867813, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 (.cons p1867813 .nil))))) (by decide +kernel)
private theorem p1943363 : Nat.Prime 1943363 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (83, 1), (509, 1)]) (.cons p2 (.cons p23 (.cons p83 (.cons p509 .nil)))) (by decide +kernel)
private theorem p1993890439 : Nat.Prime 1993890439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (19, 1), (1943363, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1943363 .nil)))) (by decide +kernel)
private theorem p7975561757 : Nat.Prime 7975561757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1993890439, 1)]) (.cons p2 (.cons p1993890439 .nil)) (by decide +kernel)
private theorem row22325 : Covered 22325 22326 :=
  one (certified_pair (j:=22325) (d:=123) p7975561511 p7975561757 (by decide +kernel))
private theorem p87701 : Nat.Prime 87701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (877, 1)]) (.cons p2 (.cons p5 (.cons p877 .nil))) (by decide +kernel)
private theorem p175403 : Nat.Prime 175403 :=
  certified_prime (a:=2) (f:=[(2, 1), (87701, 1)]) (.cons p2 (.cons p87701 .nil)) (by decide +kernel)
private theorem p7976276023 : Nat.Prime 7976276023 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (53, 1), (175403, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p53 (.cons p175403 .nil)))))) (by decide +kernel)
private theorem p4344377 : Nat.Prime 4344377 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (73, 1), (173, 1)]) (.cons p2 (.cons p43 (.cons p73 (.cons p173 .nil)))) (by decide +kernel)
private theorem p7976276173 : Nat.Prime 7976276173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (17, 1), (4344377, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4344377 .nil)))) (by decide +kernel)
private theorem row22326 : Covered 22326 22327 :=
  one (certified_pair (j:=22326) (d:=75) p7976276023 p7976276173 (by decide +kernel))
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p7976989901 : Nat.Prime 7976989901 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (17, 1), (89, 1), (4793, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p89 (.cons p4793 .nil)))))) (by decide +kernel)
private theorem p12569 : Nat.Prime 12569 :=
  certified_prime (a:=3) (f:=[(2, 3), (1571, 1)]) (.cons p2 (.cons p1571 .nil)) (by decide +kernel)
private theorem p362590513 : Nat.Prime 362590513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (601, 1), (12569, 1)]) (.cons p2 (.cons p3 (.cons p601 (.cons p12569 .nil)))) (by decide +kernel)
private theorem p7976991287 : Nat.Prime 7976991287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (362590513, 1)]) (.cons p2 (.cons p11 (.cons p362590513 .nil))) (by decide +kernel)
private theorem row22327 : Covered 22327 22328 :=
  one (certified_pair (j:=22327) (d:=693) p7976989901 p7976991287 (by decide +kernel))
private theorem p531847 : Nat.Prime 531847 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (7, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p79777051 : Nat.Prime 79777051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (531847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p531847 .nil)))) (by decide +kernel)
private theorem p7977705101 : Nat.Prime 7977705101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (79777051, 1)]) (.cons p2 (.cons p5 (.cons p79777051 .nil))) (by decide +kernel)
private theorem p284857 : Nat.Prime 284857 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p83 .nil))))) (by decide +kernel)
private theorem p7977705143 : Nat.Prime 7977705143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (67, 1), (284857, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p67 (.cons p284857 .nil))))) (by decide +kernel)
private theorem row22328 : Covered 22328 22329 :=
  one (certified_pair (j:=22328) (d:=21) p7977705101 p7977705143 (by decide +kernel))
private theorem p12329 : Nat.Prime 12329 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p24659 : Nat.Prime 24659 :=
  certified_prime (a:=2) (f:=[(2, 1), (12329, 1)]) (.cons p2 (.cons p12329 .nil)) (by decide +kernel)
private theorem p7978419451 : Nat.Prime 7978419451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (719, 1), (24659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p719 (.cons p24659 .nil))))) (by decide +kernel)
private theorem p60017 : Nat.Prime 60017 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 2), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p7978419913 : Nat.Prime 7978419913 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (191, 1), (60017, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p191 (.cons p60017 .nil))))) (by decide +kernel)
private theorem row22329 : Covered 22329 22330 :=
  one (certified_pair (j:=22329) (d:=231) p7978419451 p7978419913 (by decide +kernel))
private theorem p22481 : Nat.Prime 22481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p281 .nil))) (by decide +kernel)
private theorem p44963 : Nat.Prime 44963 :=
  certified_prime (a:=2) (f:=[(2, 1), (22481, 1)]) (.cons p2 (.cons p22481 .nil)) (by decide +kernel)
private theorem p209977211 : Nat.Prime 209977211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (467, 1), (44963, 1)]) (.cons p2 (.cons p5 (.cons p467 (.cons p44963 .nil)))) (by decide +kernel)
private theorem p7979134019 : Nat.Prime 7979134019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (209977211, 1)]) (.cons p2 (.cons p19 (.cons p209977211 .nil))) (by decide +kernel)
private theorem p359291 : Nat.Prime 359291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 (.cons p61 .nil))))) (by decide +kernel)
private theorem p7979134529 : Nat.Prime 7979134529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (347, 1), (359291, 1)]) (.cons p2 (.cons p347 (.cons p359291 .nil))) (by decide +kernel)
private theorem row22330 : Covered 22330 22331 :=
  one (certified_pair (j:=22330) (d:=255) p7979134019 p7979134529 (by decide +kernel))
private theorem p115663 : Nat.Prime 115663 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p521 .nil)))) (by decide +kernel)
private theorem p462653 : Nat.Prime 462653 :=
  certified_prime (a:=2) (f:=[(2, 2), (115663, 1)]) (.cons p2 (.cons p115663 .nil)) (by decide +kernel)
private theorem p925307 : Nat.Prime 925307 :=
  certified_prime (a:=2) (f:=[(2, 1), (462653, 1)]) (.cons p2 (.cons p462653 .nil)) (by decide +kernel)
private theorem p12954299 : Nat.Prime 12954299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (925307, 1)]) (.cons p2 (.cons p7 (.cons p925307 .nil))) (by decide +kernel)
private theorem p25908599 : Nat.Prime 25908599 :=
  certified_prime (a:=13) (f:=[(2, 1), (12954299, 1)]) (.cons p2 (.cons p12954299 .nil)) (by decide +kernel)
private theorem p7979848493 : Nat.Prime 7979848493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (25908599, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p25908599 .nil)))) (by decide +kernel)
private theorem p11117 : Nat.Prime 11117 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (397, 1)]) (.cons p2 (.cons p7 (.cons p397 .nil))) (by decide +kernel)
private theorem p358903 : Nat.Prime 358903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (127, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p157 .nil)))) (by decide +kernel)
private theorem p7979849303 : Nat.Prime 7979849303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11117, 1), (358903, 1)]) (.cons p2 (.cons p11117 (.cons p358903 .nil))) (by decide +kernel)
private theorem row22331 : Covered 22331 22332 :=
  one (certified_pair (j:=22331) (d:=405) p7979848493 p7979849303 (by decide +kernel))
private theorem p408631 : Nat.Prime 408631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p257 .nil))))) (by decide +kernel)
private theorem p7980563431 : Nat.Prime 7980563431 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (31, 1), (408631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p408631 .nil)))))) (by decide +kernel)
private theorem p34147 : Nat.Prime 34147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p665046973 : Nat.Prime 665046973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (541, 1), (34147, 1)]) (.cons p2 (.cons p3 (.cons p541 (.cons p34147 .nil)))) (by decide +kernel)
private theorem p7980563677 : Nat.Prime 7980563677 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (665046973, 1)]) (.cons p2 (.cons p3 (.cons p665046973 .nil))) (by decide +kernel)
private theorem row22332 : Covered 22332 22333 :=
  one (certified_pair (j:=22332) (d:=123) p7980563431 p7980563677 (by decide +kernel))
private theorem p8933 : Nat.Prime 8933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p14891 : Nat.Prime 14891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1489, 1)]) (.cons p2 (.cons p5 (.cons p1489 .nil))) (by decide +kernel)
private theorem p798127819 : Nat.Prime 798127819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8933, 1), (14891, 1)]) (.cons p2 (.cons p3 (.cons p8933 (.cons p14891 .nil)))) (by decide +kernel)
private theorem p7981278191 : Nat.Prime 7981278191 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (798127819, 1)]) (.cons p2 (.cons p5 (.cons p798127819 .nil))) (by decide +kernel)
private theorem p153486121 : Nat.Prime 153486121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (859, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p859 (.cons p1489 .nil))))) (by decide +kernel)
private theorem p7981278293 : Nat.Prime 7981278293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (153486121, 1)]) (.cons p2 (.cons p13 (.cons p153486121 .nil))) (by decide +kernel)
private theorem row22333 : Covered 22333 22334 :=
  one (certified_pair (j:=22333) (d:=51) p7981278191 p7981278293 (by decide +kernel))
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p7981992521 : Nat.Prime 7981992521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (79, 1), (659, 1), (3833, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p659 (.cons p3833 .nil))))) (by decide +kernel)
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p15227 : Nat.Prime 15227 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (331, 1)]) (.cons p2 (.cons p23 (.cons p331 .nil))) (by decide +kernel)
private theorem p3990996701 : Nat.Prime 3990996701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (2621, 1), (15227, 1)]) (.cons p2 (.cons p5 (.cons p2621 (.cons p15227 .nil)))) (by decide +kernel)
private theorem p7981993403 : Nat.Prime 7981993403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3990996701, 1)]) (.cons p2 (.cons p3990996701 .nil)) (by decide +kernel)
private theorem row22334 : Covered 22334 22335 :=
  one (certified_pair (j:=22334) (d:=441) p7981992521 p7981993403 (by decide +kernel))
private theorem p50077 : Nat.Prime 50077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 .nil)))) (by decide +kernel)
private theorem p300463 : Nat.Prime 300463 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (50077, 1)]) (.cons p2 (.cons p3 (.cons p50077 .nil))) (by decide +kernel)
private theorem p1201853 : Nat.Prime 1201853 :=
  certified_prime (a:=2) (f:=[(2, 2), (300463, 1)]) (.cons p2 (.cons p300463 .nil)) (by decide +kernel)
private theorem p7982707627 : Nat.Prime 7982707627 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 4), (41, 1), (1201853, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1201853 .nil)))) (by decide +kernel)
private theorem p15991 : Nat.Prime 15991 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p13304513 : Nat.Prime 13304513 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (15991, 1)]) (.cons p2 (.cons p13 (.cons p15991 .nil))) (by decide +kernel)
private theorem p7982707801 : Nat.Prime 7982707801 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (13304513, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13304513 .nil)))) (by decide +kernel)
private theorem row22335 : Covered 22335 22336 :=
  one (certified_pair (j:=22335) (d:=87) p7982707627 p7982707801 (by decide +kernel))
private theorem p1066447 : Nat.Prime 1066447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (29, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p227 .nil)))) (by decide +kernel)
private theorem p7983422243 : Nat.Prime 7983422243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (197, 1), (1066447, 1)]) (.cons p2 (.cons p19 (.cons p197 (.cons p1066447 .nil)))) (by decide +kernel)
private theorem p15787 : Nat.Prime 15787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (877, 1)]) (.cons p2 (.cons p3 (.cons p877 .nil))) (by decide +kernel)
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p15803 : Nat.Prime 15803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7901, 1)]) (.cons p2 (.cons p7901 .nil)) (by decide +kernel)
private theorem p7983422753 : Nat.Prime 7983422753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (15787, 1), (15803, 1)]) (.cons p2 (.cons p15787 (.cons p15803 .nil))) (by decide +kernel)
private theorem row22336 : Covered 22336 22337 :=
  one (certified_pair (j:=22336) (d:=255) p7983422243 p7983422753 (by decide +kernel))
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1680871 : Nat.Prime 1680871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p1303 .nil))))) (by decide +kernel)
private theorem p7984137251 : Nat.Prime 7984137251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (19, 1), (1680871, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1680871 .nil)))) (by decide +kernel)
private theorem p7879 : Nat.Prime 7879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p31667 : Nat.Prime 31667 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (223, 1)]) (.cons p2 (.cons p71 (.cons p223 .nil))) (by decide +kernel)
private theorem p7984137377 : Nat.Prime 7984137377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7879, 1), (31667, 1)]) (.cons p2 (.cons p7879 (.cons p31667 .nil))) (by decide +kernel)
private theorem row22337 : Covered 22337 22338 :=
  one (certified_pair (j:=22337) (d:=63) p7984137251 p7984137377 (by decide +kernel))
private theorem p443602897 : Nat.Prime 443602897 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (17, 1), (73, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p73 (.cons p677 .nil)))))) (by decide +kernel)
private theorem p7984852147 : Nat.Prime 7984852147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (443602897, 1)]) (.cons p2 (.cons p3 (.cons p443602897 .nil))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p7984852177 : Nat.Prime 7984852177 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (61, 1), (223, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p223 (.cons p1747 .nil)))))) (by decide +kernel)
private theorem row22338 : Covered 22338 22339 :=
  one (certified_pair (j:=22338) (d:=15) p7984852147 p7984852177 (by decide +kernel))
private theorem p2169991 : Nat.Prime 2169991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p47 .nil))))) (by decide +kernel)
private theorem p86799641 : Nat.Prime 86799641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2169991, 1)]) (.cons p2 (.cons p5 (.cons p2169991 .nil))) (by decide +kernel)
private theorem p7985566973 : Nat.Prime 7985566973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (86799641, 1)]) (.cons p2 (.cons p23 (.cons p86799641 .nil))) (by decide +kernel)
private theorem p65633 : Nat.Prime 65633 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p293 .nil))) (by decide +kernel)
private theorem p7985567111 : Nat.Prime 7985567111 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (23, 3), (65633, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p65633 .nil)))) (by decide +kernel)
private theorem row22339 : Covered 22339 22340 :=
  one (certified_pair (j:=22339) (d:=69) p7985566973 p7985567111 (by decide +kernel))
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2245861 : Nat.Prime 2245861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (4159, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4159 .nil)))) (by decide +kernel)
private theorem p7986281717 : Nat.Prime 7986281717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (127, 1), (2245861, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p2245861 .nil)))) (by decide +kernel)
private theorem p12889 : Nat.Prime 12889 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p798628219 : Nat.Prime 798628219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (449, 1), (12889, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p449 (.cons p12889 .nil))))) (by decide +kernel)
private theorem p7986282191 : Nat.Prime 7986282191 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (798628219, 1)]) (.cons p2 (.cons p5 (.cons p798628219 .nil))) (by decide +kernel)
private theorem row22340 : Covered 22340 22341 :=
  one (certified_pair (j:=22340) (d:=237) p7986281717 p7986282191 (by decide +kernel))
private theorem p36976837 : Nat.Prime 36976837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (73, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p73 (.cons p191 .nil)))))) (by decide +kernel)
private theorem p147907349 : Nat.Prime 147907349 :=
  certified_prime (a:=2) (f:=[(2, 2), (36976837, 1)]) (.cons p2 (.cons p36976837 .nil)) (by decide +kernel)
private theorem p7986996847 : Nat.Prime 7986996847 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (147907349, 1)]) (.cons p2 (.cons p3 (.cons p147907349 .nil))) (by decide +kernel)
private theorem p343261 : Nat.Prime 343261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1907 .nil)))) (by decide +kernel)
private theorem p7986996949 : Nat.Prime 7986996949 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (277, 1), (343261, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 (.cons p343261 .nil))))) (by decide +kernel)
private theorem row22341 : Covered 22341 22342 :=
  one (certified_pair (j:=22341) (d:=51) p7986996847 p7986996949 (by decide +kernel))
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p829289 : Nat.Prime 829289 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (4507, 1)]) (.cons p2 (.cons p23 (.cons p4507 .nil))) (by decide +kernel)
private theorem p7987711649 : Nat.Prime 7987711649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (43, 1), (829289, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p829289 .nil)))) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p3993856049 : Nat.Prime 3993856049 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (607, 1), (4519, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p607 (.cons p4519 .nil))))) (by decide +kernel)
private theorem p7987712099 : Nat.Prime 7987712099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3993856049, 1)]) (.cons p2 (.cons p3993856049 .nil)) (by decide +kernel)
private theorem row22342 : Covered 22342 22343 :=
  one (certified_pair (j:=22342) (d:=225) p7987711649 p7987712099 (by decide +kernel))
private theorem p39341 : Nat.Prime 39341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p281 .nil)))) (by decide +kernel)
private theorem p11644937 : Nat.Prime 11644937 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (39341, 1)]) (.cons p2 (.cons p37 (.cons p39341 .nil))) (by decide +kernel)
private theorem p7988426783 : Nat.Prime 7988426783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 3), (11644937, 1)]) (.cons p2 (.cons p7 (.cons p11644937 .nil))) (by decide +kernel)
private theorem p139609 : Nat.Prime 139609 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p7988426981 : Nat.Prime 7988426981 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (2861, 1), (139609, 1)]) (.cons p2 (.cons p5 (.cons p2861 (.cons p139609 .nil)))) (by decide +kernel)
private theorem row22343 : Covered 22343 22344 :=
  one (certified_pair (j:=22343) (d:=99) p7988426783 p7988426981 (by decide +kernel))
private theorem p3709 : Nat.Prime 3709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p59833 : Nat.Prime 59833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p7989141493 : Nat.Prime 7989141493 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (3709, 1), (59833, 1)]) (.cons p2 (.cons p3 (.cons p3709 (.cons p59833 .nil)))) (by decide +kernel)
private theorem p4973 : Nat.Prime 4973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p447571 : Nat.Prime 447571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (4973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4973 .nil)))) (by decide +kernel)
private theorem p7989142351 : Nat.Prime 7989142351 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (17, 1), (447571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p447571 .nil)))))) (by decide +kernel)
private theorem row22344 : Covered 22344 22345 :=
  one (certified_pair (j:=22344) (d:=429) p7989141493 p7989142351 (by decide +kernel))
private theorem p20147 : Nat.Prime 20147 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (1439, 1)]) (.cons p2 (.cons p7 (.cons p1439 .nil))) (by decide +kernel)
private theorem p7989856967 : Nat.Prime 7989856967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (2179, 1), (20147, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2179 (.cons p20147 .nil))))) (by decide +kernel)
private theorem p32429 : Nat.Prime 32429 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 2), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p7989857021 : Nat.Prime 7989857021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (97, 1), (127, 1), (32429, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p127 (.cons p32429 .nil))))) (by decide +kernel)
private theorem row22345 : Covered 22345 22346 :=
  one (certified_pair (j:=22345) (d:=27) p7989856967 p7989857021 (by decide +kernel))
private theorem p7237837 : Nat.Prime 7237837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (89, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p251 .nil)))) (by decide +kernel)
private theorem p1997643013 : Nat.Prime 1997643013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (7237837, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p7237837 .nil)))) (by decide +kernel)
private theorem p7990572053 : Nat.Prime 7990572053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1997643013, 1)]) (.cons p2 (.cons p1997643013 .nil)) (by decide +kernel)
private theorem p23671 : Nat.Prime 23671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 .nil)))) (by decide +kernel)
private theorem p570755153 : Nat.Prime 570755153 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (137, 1), (23671, 1)]) (.cons p2 (.cons p11 (.cons p137 (.cons p23671 .nil)))) (by decide +kernel)
private theorem p7990572143 : Nat.Prime 7990572143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (570755153, 1)]) (.cons p2 (.cons p7 (.cons p570755153 .nil))) (by decide +kernel)
private theorem row22346 : Covered 22346 22347 :=
  one (certified_pair (j:=22346) (d:=45) p7990572053 p7990572143 (by decide +kernel))
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p35569 : Nat.Prime 35569 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7991287231 : Nat.Prime 7991287231 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7489, 1), (35569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7489 (.cons p35569 .nil))))) (by decide +kernel)
private theorem p7991287237 : Nat.Prime 7991287237 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (47, 2), (317, 2)]) (.cons p2 (.cons p3 (.cons p47 (.cons p317 .nil)))) (by decide +kernel)
private theorem row22347 : Covered 22347 22348 :=
  one (certified_pair (j:=22347) (d:=3) p7991287231 p7991287237 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p1207981 : Nat.Prime 1207981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p7992002297 : Nat.Prime 7992002297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (827, 1), (1207981, 1)]) (.cons p2 (.cons p827 (.cons p1207981 .nil))) (by decide +kernel)
private theorem p18043 : Nat.Prime 18043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p97 .nil)))) (by decide +kernel)
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p22147 : Nat.Prime 22147 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3691, 1)]) (.cons p2 (.cons p3 (.cons p3691 .nil))) (by decide +kernel)
private theorem p221471 : Nat.Prime 221471 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (22147, 1)]) (.cons p2 (.cons p5 (.cons p22147 .nil))) (by decide +kernel)
private theorem p7992002507 : Nat.Prime 7992002507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (18043, 1), (221471, 1)]) (.cons p2 (.cons p18043 (.cons p221471 .nil))) (by decide +kernel)
private theorem row22348 : Covered 22348 22349 :=
  one (certified_pair (j:=22348) (d:=105) p7992002297 p7992002507 (by decide +kernel))
private theorem p22259 : Nat.Prime 22259 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (359, 1)]) (.cons p2 (.cons p31 (.cons p359 .nil))) (by decide +kernel)
private theorem p7992717203 : Nat.Prime 7992717203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (41, 1), (151, 1), (22259, 1)]) (.cons p2 (.cons p29 (.cons p41 (.cons p151 (.cons p22259 .nil))))) (by decide +kernel)
private theorem p75403 : Nat.Prime 75403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p71 .nil)))) (by decide +kernel)
private theorem p7992718001 : Nat.Prime 7992718001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 3), (53, 1), (75403, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p75403 .nil)))) (by decide +kernel)
private theorem row22349 : Covered 22349 22350 :=
  one (certified_pair (j:=22349) (d:=399) p7992717203 p7992718001 (by decide +kernel))
private theorem p31069 : Nat.Prime 31069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p83264921 : Nat.Prime 83264921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (67, 1), (31069, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p31069 .nil)))) (by decide +kernel)
private theorem p7993432417 : Nat.Prime 7993432417 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (83264921, 1)]) (.cons p2 (.cons p3 (.cons p83264921 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p7993433251 : Nat.Prime 7993433251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 3), (11, 1), (109, 1), (2963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p109 (.cons p2963 .nil)))))) (by decide +kernel)
private theorem row22350 : Covered 22350 22351 :=
  one (certified_pair (j:=22350) (d:=417) p7993432417 p7993433251 (by decide +kernel))
private theorem p9461 : Nat.Prime 9461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p422479 : Nat.Prime 422479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p479 .nil)))) (by decide +kernel)
private theorem p7994147639 : Nat.Prime 7994147639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (9461, 1), (422479, 1)]) (.cons p2 (.cons p9461 (.cons p422479 .nil))) (by decide +kernel)
private theorem p18427 : Nat.Prime 18427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p83 .nil)))) (by decide +kernel)
private theorem p108457 : Nat.Prime 108457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4519, 1)]) (.cons p2 (.cons p3 (.cons p4519 .nil))) (by decide +kernel)
private theorem p7994148557 : Nat.Prime 7994148557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (18427, 1), (108457, 1)]) (.cons p2 (.cons p18427 (.cons p108457 .nil))) (by decide +kernel)
private theorem row22351 : Covered 22351 22352 :=
  one (certified_pair (j:=22351) (d:=459) p7994147639 p7994148557 (by decide +kernel))
private theorem p3428329 : Nat.Prime 3428329 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (211, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p677 .nil)))) (by decide +kernel)
private theorem p7994863229 : Nat.Prime 7994863229 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (53, 1), (3428329, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p3428329 .nil)))) (by decide +kernel)
private theorem p11777 : Nat.Prime 11777 :=
  certified_prime (a:=3) (f:=[(2, 9), (23, 1)]) (.cons p2 (.cons p23 .nil)) (by decide +kernel)
private theorem p7994863559 : Nat.Prime 7994863559 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (59, 1), (523, 1), (11777, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p523 (.cons p11777 .nil))))) (by decide +kernel)
private theorem row22352 : Covered 22352 22353 :=
  one (certified_pair (j:=22352) (d:=165) p7994863229 p7994863559 (by decide +kernel))
private theorem p19433 : Nat.Prime 19433 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p347 .nil))) (by decide +kernel)
private theorem p38867 : Nat.Prime 38867 :=
  certified_prime (a:=2) (f:=[(2, 1), (19433, 1)]) (.cons p2 (.cons p19433 .nil)) (by decide +kernel)
private theorem p544139 : Nat.Prime 544139 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (38867, 1)]) (.cons p2 (.cons p7 (.cons p38867 .nil))) (by decide +kernel)
private theorem p7995578467 : Nat.Prime 7995578467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (79, 1), (544139, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p79 (.cons p544139 .nil))))) (by decide +kernel)
private theorem p360551 : Nat.Prime 360551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7211, 1)]) (.cons p2 (.cons p5 (.cons p7211 .nil))) (by decide +kernel)
private theorem p7995578977 : Nat.Prime 7995578977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (11, 1), (360551, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p360551 .nil))))) (by decide +kernel)
private theorem row22353 : Covered 22353 22354 :=
  one (certified_pair (j:=22353) (d:=255) p7995578467 p7995578977 (by decide +kernel))
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p7996294043 : Nat.Prime 7996294043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (41, 1), (1877, 1), (4723, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p1877 (.cons p4723 .nil))))) (by decide +kernel)
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p1723339 : Nat.Prime 1723339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (5039, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p5039 .nil)))) (by decide +kernel)
private theorem p6893357 : Nat.Prime 6893357 :=
  certified_prime (a:=2) (f:=[(2, 2), (1723339, 1)]) (.cons p2 (.cons p1723339 .nil)) (by decide +kernel)
private theorem p7996294121 : Nat.Prime 7996294121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (6893357, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p6893357 .nil)))) (by decide +kernel)
private theorem row22354 : Covered 22354 22355 :=
  one (certified_pair (j:=22354) (d:=39) p7996294043 p7996294121 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p676337 : Nat.Prime 676337 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (1031, 1)]) (.cons p2 (.cons p41 (.cons p1031 .nil))) (by decide +kernel)
private theorem p999626087 : Nat.Prime 999626087 :=
  certified_prime (a:=5) (f:=[(2, 1), (739, 1), (676337, 1)]) (.cons p2 (.cons p739 (.cons p676337 .nil))) (by decide +kernel)
private theorem p7997008697 : Nat.Prime 7997008697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (999626087, 1)]) (.cons p2 (.cons p999626087 .nil)) (by decide +kernel)
private theorem p31988041 : Nat.Prime 31988041 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (113, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p113 (.cons p337 .nil)))))) (by decide +kernel)
private theorem p7997010251 : Nat.Prime 7997010251 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 3), (31988041, 1)]) (.cons p2 (.cons p5 (.cons p31988041 .nil))) (by decide +kernel)
private theorem row22355 : Covered 22355 22356 :=
  one (certified_pair (j:=22355) (d:=777) p7997008697 p7997010251 (by decide +kernel))
private theorem p4969 : Nat.Prime 4969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p63474007 : Nat.Prime 63474007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2129, 1), (4969, 1)]) (.cons p2 (.cons p3 (.cons p2129 (.cons p4969 .nil)))) (by decide +kernel)
private theorem p7997724883 : Nat.Prime 7997724883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (63474007, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p63474007 .nil)))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p96703 : Nat.Prime 96703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p227 .nil)))) (by decide +kernel)
private theorem p7997724913 : Nat.Prime 7997724913 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (1723, 1), (96703, 1)]) (.cons p2 (.cons p3 (.cons p1723 (.cons p96703 .nil)))) (by decide +kernel)
private theorem row22356 : Covered 22356 22357 :=
  one (certified_pair (j:=22356) (d:=15) p7997724883 p7997724913 (by decide +kernel))
private theorem p36767 : Nat.Prime 36767 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (593, 1)]) (.cons p2 (.cons p31 (.cons p593 .nil))) (by decide +kernel)
private theorem p7998440249 : Nat.Prime 7998440249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (71, 1), (383, 1), (36767, 1)]) (.cons p2 (.cons p71 (.cons p383 (.cons p36767 .nil)))) (by decide +kernel)
private theorem p14533 : Nat.Prime 14533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p17933723 : Nat.Prime 17933723 :=
  certified_prime (a:=2) (f:=[(2, 1), (617, 1), (14533, 1)]) (.cons p2 (.cons p617 (.cons p14533 .nil))) (by decide +kernel)
private theorem p7998440459 : Nat.Prime 7998440459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (223, 1), (17933723, 1)]) (.cons p2 (.cons p223 (.cons p17933723 .nil))) (by decide +kernel)
private theorem row22357 : Covered 22357 22358 :=
  one (certified_pair (j:=22357) (d:=105) p7998440249 p7998440459 (by decide +kernel))
private theorem p68863 : Nat.Prime 68863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p499 .nil)))) (by decide +kernel)
private theorem p275453 : Nat.Prime 275453 :=
  certified_prime (a:=2) (f:=[(2, 2), (68863, 1)]) (.cons p2 (.cons p68863 .nil)) (by decide +kernel)
private theorem p36359797 : Nat.Prime 36359797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (275453, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p275453 .nil)))) (by decide +kernel)
private theorem p7999155341 : Nat.Prime 7999155341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (36359797, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p36359797 .nil)))) (by decide +kernel)
private theorem p43451 : Nat.Prime 43451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p7647377 : Nat.Prime 7647377 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (43451, 1)]) (.cons p2 (.cons p11 (.cons p43451 .nil))) (by decide +kernel)
private theorem p7999156343 : Nat.Prime 7999156343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (523, 1), (7647377, 1)]) (.cons p2 (.cons p523 (.cons p7647377 .nil))) (by decide +kernel)
private theorem row22358 : Covered 22358 22359 :=
  one (certified_pair (j:=22358) (d:=501) p7999155341 p7999156343 (by decide +kernel))
private theorem p357169 : Nat.Prime 357169 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p7999871263 : Nat.Prime 7999871263 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (3733, 1), (357169, 1)]) (.cons p2 (.cons p3 (.cons p3733 (.cons p357169 .nil)))) (by decide +kernel)
private theorem p19047313 : Nat.Prime 19047313 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 6), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p71 .nil)))) (by decide +kernel)
private theorem p7999871461 : Nat.Prime 7999871461 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (19047313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19047313 .nil))))) (by decide +kernel)
private theorem row22359 : Covered 22359 22360 :=
  one (certified_pair (j:=22359) (d:=99) p7999871263 p7999871461 (by decide +kernel))
private theorem p19181 : Nat.Prime 19181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p8000586911 : Nat.Prime 8000586911 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (53, 1), (787, 1), (19181, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p787 (.cons p19181 .nil))))) (by decide +kernel)
private theorem p8000586917 : Nat.Prime 8000586917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (6389, 2)]) (.cons p2 (.cons p7 (.cons p6389 .nil))) (by decide +kernel)
private theorem row22360 : Covered 22360 22361 :=
  one (certified_pair (j:=22360) (d:=3) p8000586911 p8000586917 (by decide +kernel))
private theorem p2000325469 : Nat.Prime 2000325469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (31, 1), (67, 1), (4721, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p67 (.cons p4721 .nil)))))) (by decide +kernel)
private theorem p8001301877 : Nat.Prime 8001301877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2000325469, 1)]) (.cons p2 (.cons p2000325469 .nil)) (by decide +kernel)
private theorem p15607 : Nat.Prime 15607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p256337 : Nat.Prime 256337 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (433, 1)]) (.cons p2 (.cons p37 (.cons p433 .nil))) (by decide +kernel)
private theorem p8001303119 : Nat.Prime 8001303119 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (15607, 1), (256337, 1)]) (.cons p2 (.cons p15607 (.cons p256337 .nil))) (by decide +kernel)
private theorem row22361 : Covered 22361 22362 :=
  one (certified_pair (j:=22361) (d:=621) p8001301877 p8001303119 (by decide +kernel))
private theorem p937883 : Nat.Prime 937883 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (89, 1), (479, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p479 .nil)))) (by decide +kernel)
private theorem p8002017757 : Nat.Prime 8002017757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (79, 1), (937883, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p937883 .nil)))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p32261 : Nat.Prime 32261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1613, 1)]) (.cons p2 (.cons p5 (.cons p1613 .nil))) (by decide +kernel)
private theorem p266733949 : Nat.Prime 266733949 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (53, 1), (32261, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p32261 .nil))))) (by decide +kernel)
private theorem p8002018471 : Nat.Prime 8002018471 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (3, 1), (5, 1), (266733949, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p266733949 .nil)))) (by decide +kernel)
private theorem row22362 : Covered 22362 22363 :=
  one (certified_pair (j:=22362) (d:=357) p8002017757 p8002018471 (by decide +kernel))
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7517 : Nat.Prime 7517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1879, 1)]) (.cons p2 (.cons p1879 .nil)) (by decide +kernel)
private theorem p8002733507 : Nat.Prime 8002733507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (89, 1), (5981, 1), (7517, 1)]) (.cons p2 (.cons p89 (.cons p5981 (.cons p7517 .nil)))) (by decide +kernel)
private theorem p218989 : Nat.Prime 218989 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p79 .nil))))) (by decide +kernel)
private theorem p8002734017 : Nat.Prime 8002734017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (571, 1), (218989, 1)]) (.cons p2 (.cons p571 (.cons p218989 .nil))) (by decide +kernel)
private theorem row22363 : Covered 22363 22364 :=
  one (certified_pair (j:=22363) (d:=255) p8002733507 p8002734017 (by decide +kernel))
private theorem p22993 : Nat.Prime 22993 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p8003449427 : Nat.Prime 8003449427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (23, 2), (47, 1), (22993, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47 (.cons p22993 .nil))))) (by decide +kernel)
private theorem p723901 : Nat.Prime 723901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p127 .nil))))) (by decide +kernel)
private theorem p8003449457 : Nat.Prime 8003449457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (691, 1), (723901, 1)]) (.cons p2 (.cons p691 (.cons p723901 .nil))) (by decide +kernel)
private theorem row22364 : Covered 22364 22365 :=
  one (certified_pair (j:=22364) (d:=15) p8003449427 p8003449457 (by decide +kernel))
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p19289 : Nat.Prime 19289 :=
  certified_prime (a:=3) (f:=[(2, 3), (2411, 1)]) (.cons p2 (.cons p2411 .nil)) (by decide +kernel)
private theorem p14042393 : Nat.Prime 14042393 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (13, 1), (19289, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19289 .nil)))) (by decide +kernel)
private theorem p8004164011 : Nat.Prime 8004164011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (14042393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p14042393 .nil))))) (by decide +kernel)
private theorem p7940641 : Nat.Prime 7940641 :=
  certified_prime (a:=26) (f:=[(2, 5), (3, 1), (5, 1), (71, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p233 .nil))))) (by decide +kernel)
private theorem p47643847 : Nat.Prime 47643847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7940641, 1)]) (.cons p2 (.cons p3 (.cons p7940641 .nil))) (by decide +kernel)
private theorem p8004166297 : Nat.Prime 8004166297 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (47643847, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47643847 .nil)))) (by decide +kernel)
private theorem row22365 : Covered 22365 22366 :=
  one (certified_pair (j:=22365) (d:=1143) p8004164011 p8004166297 (by decide +kernel))
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p85369 : Nat.Prime 85369 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (3557, 1)]) (.cons p2 (.cons p3 (.cons p3557 .nil))) (by decide +kernel)
private theorem p2001220099 : Nat.Prime 2001220099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3907, 1), (85369, 1)]) (.cons p2 (.cons p3 (.cons p3907 (.cons p85369 .nil)))) (by decide +kernel)
private theorem p8004880397 : Nat.Prime 8004880397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2001220099, 1)]) (.cons p2 (.cons p2001220099 .nil)) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p228737 : Nat.Prime 228737 :=
  certified_prime (a:=3) (f:=[(2, 7), (1787, 1)]) (.cons p2 (.cons p1787 .nil)) (by decide +kernel)
private theorem p5947163 : Nat.Prime 5947163 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (228737, 1)]) (.cons p2 (.cons p13 (.cons p228737 .nil))) (by decide +kernel)
private theorem p8004881399 : Nat.Prime 8004881399 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (673, 1), (5947163, 1)]) (.cons p2 (.cons p673 (.cons p5947163 .nil))) (by decide +kernel)
private theorem row22366 : Covered 22366 22367 :=
  one (certified_pair (j:=22366) (d:=501) p8004880397 p8004881399 (by decide +kernel))
private theorem p154883 : Nat.Prime 154883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p2168363 : Nat.Prime 2168363 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (154883, 1)]) (.cons p2 (.cons p7 (.cons p154883 .nil))) (by decide +kernel)
private theorem p8005596197 : Nat.Prime 8005596197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (71, 1), (2168363, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p2168363 .nil)))) (by decide +kernel)
private theorem p4421 : Nat.Prime 4421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p159157 : Nat.Prime 159157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4421, 1)]) (.cons p2 (.cons p3 (.cons p4421 .nil))) (by decide +kernel)
private theorem p160111943 : Nat.Prime 160111943 :=
  certified_prime (a:=5) (f:=[(2, 1), (503, 1), (159157, 1)]) (.cons p2 (.cons p503 (.cons p159157 .nil))) (by decide +kernel)
private theorem p8005597151 : Nat.Prime 8005597151 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (160111943, 1)]) (.cons p2 (.cons p5 (.cons p160111943 .nil))) (by decide +kernel)
private theorem row22367 : Covered 22367 22368 :=
  one (certified_pair (j:=22367) (d:=477) p8005596197 p8005597151 (by decide +kernel))
private theorem p424693 : Nat.Prime 424693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p251 .nil)))) (by decide +kernel)
private theorem p8006312437 : Nat.Prime 8006312437 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (1571, 1), (424693, 1)]) (.cons p2 (.cons p3 (.cons p1571 (.cons p424693 .nil)))) (by decide +kernel)
private theorem p43044691 : Nat.Prime 43044691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 1), (37, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p37 (.cons p157 .nil))))))) (by decide +kernel)
private theorem p8006312527 : Nat.Prime 8006312527 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (43044691, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p43044691 .nil)))) (by decide +kernel)
private theorem row22368 : Covered 22368 22369 :=
  one (certified_pair (j:=22368) (d:=45) p8006312437 p8006312527 (by decide +kernel))
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p8071601 : Nat.Prime 8071601 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (17, 1), (1187, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p8007028193 : Nat.Prime 8007028193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (31, 1), (8071601, 1)]) (.cons p2 (.cons p31 (.cons p8071601 .nil))) (by decide +kernel)
private theorem p9221 : Nat.Prime 9221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p461 .nil))) (by decide +kernel)
private theorem p18443 : Nat.Prime 18443 :=
  certified_prime (a:=2) (f:=[(2, 1), (9221, 1)]) (.cons p2 (.cons p9221 .nil)) (by decide +kernel)
private theorem p8007028451 : Nat.Prime 8007028451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (19, 1), (457, 1), (18443, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p457 (.cons p18443 .nil))))) (by decide +kernel)
private theorem row22369 : Covered 22369 22370 :=
  one (certified_pair (j:=22369) (d:=129) p8007028193 p8007028451 (by decide +kernel))
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p8007744089 : Nat.Prime 8007744089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (71, 1), (2593, 1), (5437, 1)]) (.cons p2 (.cons p71 (.cons p2593 (.cons p5437 .nil)))) (by decide +kernel)
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p104561 : Nat.Prime 104561 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (1307, 1)]) (.cons p2 (.cons p5 (.cons p1307 .nil))) (by decide +kernel)
private theorem p209123 : Nat.Prime 209123 :=
  certified_prime (a:=2) (f:=[(2, 1), (104561, 1)]) (.cons p2 (.cons p104561 .nil)) (by decide +kernel)
private theorem p1254739 : Nat.Prime 1254739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (209123, 1)]) (.cons p2 (.cons p3 (.cons p209123 .nil))) (by decide +kernel)
private theorem p8007744299 : Nat.Prime 8007744299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3191, 1), (1254739, 1)]) (.cons p2 (.cons p3191 (.cons p1254739 .nil))) (by decide +kernel)
private theorem row22370 : Covered 22370 22371 :=
  one (certified_pair (j:=22370) (d:=105) p8007744089 p8007744299 (by decide +kernel))
private theorem p37573 : Nat.Prime 37573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p8008459513 : Nat.Prime 8008459513 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (83, 1), (107, 1), (37573, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p107 (.cons p37573 .nil))))) (by decide +kernel)
private theorem p971429 : Nat.Prime 971429 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (10559, 1)]) (.cons p2 (.cons p23 (.cons p10559 .nil))) (by decide +kernel)
private theorem p1334743447 : Nat.Prime 1334743447 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (229, 1), (971429, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p971429 .nil)))) (by decide +kernel)
private theorem p8008460683 : Nat.Prime 8008460683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1334743447, 1)]) (.cons p2 (.cons p3 (.cons p1334743447 .nil))) (by decide +kernel)
private theorem row22371 : Covered 22371 22372 :=
  one (certified_pair (j:=22371) (d:=585) p8008459513 p8008460683 (by decide +kernel))
private theorem p469141 : Nat.Prime 469141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1117 .nil))))) (by decide +kernel)
private theorem p182026709 : Nat.Prime 182026709 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (469141, 1)]) (.cons p2 (.cons p97 (.cons p469141 .nil))) (by decide +kernel)
private theorem p8009175197 : Nat.Prime 8009175197 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (182026709, 1)]) (.cons p2 (.cons p11 (.cons p182026709 .nil))) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p4691 : Nat.Prime 4691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p178259 : Nat.Prime 178259 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (4691, 1)]) (.cons p2 (.cons p19 (.cons p4691 .nil))) (by decide +kernel)
private theorem p8009176871 : Nat.Prime 8009176871 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (4493, 1), (178259, 1)]) (.cons p2 (.cons p5 (.cons p4493 (.cons p178259 .nil)))) (by decide +kernel)
private theorem row22372 : Covered 22372 22373 :=
  one (certified_pair (j:=22372) (d:=837) p8009175197 p8009176871 (by decide +kernel))
private theorem p7499 : Nat.Prime 7499 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p23 (.cons p163 .nil))) (by decide +kernel)
private theorem p8009891873 : Nat.Prime 8009891873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (29, 1), (1151, 1), (7499, 1)]) (.cons p2 (.cons p29 (.cons p1151 (.cons p7499 .nil)))) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p44753 : Nat.Prime 44753 :=
  certified_prime (a:=3) (f:=[(2, 4), (2797, 1)]) (.cons p2 (.cons p2797 .nil)) (by decide +kernel)
private theorem p42157327 : Nat.Prime 42157327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (157, 1), (44753, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p44753 .nil)))) (by decide +kernel)
private theorem p8009892131 : Nat.Prime 8009892131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (42157327, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p42157327 .nil)))) (by decide +kernel)
private theorem row22373 : Covered 22373 22374 :=
  one (certified_pair (j:=22373) (d:=129) p8009891873 p8009892131 (by decide +kernel))
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p24007 : Nat.Prime 24007 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (4001, 1)]) (.cons p2 (.cons p3 (.cons p4001 .nil))) (by decide +kernel)
private theorem p8010607747 : Nat.Prime 8010607747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (2927, 1), (24007, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2927 (.cons p24007 .nil))))) (by decide +kernel)
private theorem p9371 : Nat.Prime 9371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p18743 : Nat.Prime 18743 :=
  certified_prime (a:=5) (f:=[(2, 1), (9371, 1)]) (.cons p2 (.cons p9371 .nil)) (by decide +kernel)
private theorem p8010608257 : Nat.Prime 8010608257 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 7), (3, 2), (7, 1), (53, 1), (18743, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p18743 .nil))))) (by decide +kernel)
private theorem row22374 : Covered 22374 22375 :=
  one (certified_pair (j:=22374) (d:=255) p8010607747 p8010608257 (by decide +kernel))
private theorem p39233 : Nat.Prime 39233 :=
  certified_prime (a:=3) (f:=[(2, 6), (613, 1)]) (.cons p2 (.cons p613 .nil)) (by decide +kernel)
private theorem p78467 : Nat.Prime 78467 :=
  certified_prime (a:=2) (f:=[(2, 1), (39233, 1)]) (.cons p2 (.cons p39233 .nil)) (by decide +kernel)
private theorem p8011323767 : Nat.Prime 8011323767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (71, 1), (719, 1), (78467, 1)]) (.cons p2 (.cons p71 (.cons p719 (.cons p78467 .nil)))) (by decide +kernel)
private theorem p136247 : Nat.Prime 136247 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (563, 1)]) (.cons p2 (.cons p11 (.cons p563 .nil))) (by decide +kernel)
private theorem p11444749 : Nat.Prime 11444749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (136247, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p136247 .nil)))) (by decide +kernel)
private theorem p8011324301 : Nat.Prime 8011324301 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11444749, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11444749 .nil)))) (by decide +kernel)
private theorem row22375 : Covered 22375 22376 :=
  one (certified_pair (j:=22375) (d:=267) p8011323767 p8011324301 (by decide +kernel))
private theorem p6906931 : Nat.Prime 6906931 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (29, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 (.cons p467 .nil)))))) (by decide +kernel)
private theorem p69069311 : Nat.Prime 69069311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (6906931, 1)]) (.cons p2 (.cons p5 (.cons p6906931 .nil))) (by decide +kernel)
private theorem p8012040077 : Nat.Prime 8012040077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (69069311, 1)]) (.cons p2 (.cons p29 (.cons p69069311 .nil))) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p340619 : Nat.Prime 340619 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (2333, 1)]) (.cons p2 (.cons p73 (.cons p2333 .nil))) (by decide +kernel)
private theorem p8012040119 : Nat.Prime 8012040119 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (19, 1), (619, 1), (340619, 1)]) (.cons p2 (.cons p19 (.cons p619 (.cons p340619 .nil)))) (by decide +kernel)
private theorem row22376 : Covered 22376 22377 :=
  one (certified_pair (j:=22376) (d:=21) p8012040077 p8012040119 (by decide +kernel))
private theorem p15107 : Nat.Prime 15107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p2568191 : Nat.Prime 2568191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (15107, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p15107 .nil)))) (by decide +kernel)
private theorem p8012755921 : Nat.Prime 8012755921 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (2568191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2568191 .nil))))) (by decide +kernel)
private theorem p1037653 : Nat.Prime 1037653 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p8012756467 : Nat.Prime 8012756467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (13, 1), (1037653, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p1037653 .nil))))) (by decide +kernel)
private theorem row22377 : Covered 22377 22378 :=
  one (certified_pair (j:=22377) (d:=273) p8012755921 p8012756467 (by decide +kernel))
private theorem p28825427 : Nat.Prime 28825427 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (223, 1), (1319, 1)]) (.cons p2 (.cons p7 (.cons p223 (.cons p1319 .nil)))) (by decide +kernel)
private theorem p8013468707 : Nat.Prime 8013468707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (139, 1), (28825427, 1)]) (.cons p2 (.cons p139 (.cons p28825427 .nil))) (by decide +kernel)
private theorem p33937 : Nat.Prime 33937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p8013475937 : Nat.Prime 8013475937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (47, 1), (157, 1), (33937, 1)]) (.cons p2 (.cons p47 (.cons p157 (.cons p33937 .nil)))) (by decide +kernel)
private theorem row22378 : Covered 22378 22379 :=
  one (certified_pair (j:=22378) (d:=3615) p8013468707 p8013475937 (by decide +kernel))
private theorem p4472203 : Nat.Prime 4472203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (233, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 (.cons p457 .nil))))) (by decide +kernel)
private theorem p17888813 : Nat.Prime 17888813 :=
  certified_prime (a:=2) (f:=[(2, 2), (4472203, 1)]) (.cons p2 (.cons p4472203 .nil)) (by decide +kernel)
private theorem p1001773529 : Nat.Prime 1001773529 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17888813, 1)]) (.cons p2 (.cons p7 (.cons p17888813 .nil))) (by decide +kernel)
private theorem p8014188233 : Nat.Prime 8014188233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1001773529, 1)]) (.cons p2 (.cons p1001773529 .nil)) (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p10163 : Nat.Prime 10163 :=
  certified_prime (a:=2) (f:=[(2, 1), (5081, 1)]) (.cons p2 (.cons p5081 .nil)) (by decide +kernel)
private theorem p20327 : Nat.Prime 20327 :=
  certified_prime (a:=5) (f:=[(2, 1), (10163, 1)]) (.cons p2 (.cons p10163 .nil)) (by decide +kernel)
private theorem p121963 : Nat.Prime 121963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20327, 1)]) (.cons p2 (.cons p3 (.cons p20327 .nil))) (by decide +kernel)
private theorem p8014188731 : Nat.Prime 8014188731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (6571, 1), (121963, 1)]) (.cons p2 (.cons p5 (.cons p6571 (.cons p121963 .nil)))) (by decide +kernel)
private theorem row22379 : Covered 22379 22380 :=
  one (certified_pair (j:=22379) (d:=249) p8014188233 p8014188731 (by decide +kernel))
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10686539 : Nat.Prime 10686539 :=
  certified_prime (a:=2) (f:=[(2, 1), (1319, 1), (4051, 1)]) (.cons p2 (.cons p1319 (.cons p4051 .nil))) (by decide +kernel)
private theorem p8014904251 : Nat.Prime 8014904251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (10686539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10686539 .nil)))) (by decide +kernel)
private theorem p300589 : Nat.Prime 300589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p677 .nil)))) (by decide +kernel)
private theorem p8014905097 : Nat.Prime 8014905097 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (101, 1), (300589, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p101 (.cons p300589 .nil))))) (by decide +kernel)
private theorem row22380 : Covered 22380 22381 :=
  one (certified_pair (j:=22380) (d:=423) p8014904251 p8014905097 (by decide +kernel))
private theorem p125244073 : Nat.Prime 125244073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (79, 1), (97, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p97 (.cons p227 .nil))))) (by decide +kernel)
private theorem p8015620673 : Nat.Prime 8015620673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (125244073, 1)]) (.cons p2 (.cons p125244073 .nil)) (by decide +kernel)
private theorem p20071 : Nat.Prime 20071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p120427 : Nat.Prime 120427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20071, 1)]) (.cons p2 (.cons p3 (.cons p20071 .nil))) (by decide +kernel)
private theorem p4007810561 : Nat.Prime 4007810561 :=
  certified_prime (a:=3) (f:=[(2, 9), (5, 1), (13, 1), (120427, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p120427 .nil)))) (by decide +kernel)
private theorem p8015621123 : Nat.Prime 8015621123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4007810561, 1)]) (.cons p2 (.cons p4007810561 .nil)) (by decide +kernel)
private theorem row22381 : Covered 22381 22382 :=
  one (certified_pair (j:=22381) (d:=225) p8015620673 p8015621123 (by decide +kernel))
private theorem p6577 : Nat.Prime 6577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p27701 : Nat.Prime 27701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (277, 1)]) (.cons p2 (.cons p5 (.cons p277 .nil))) (by decide +kernel)
private theorem p8016336989 : Nat.Prime 8016336989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (6577, 1), (27701, 1)]) (.cons p2 (.cons p11 (.cons p6577 (.cons p27701 .nil)))) (by decide +kernel)
private theorem p83401 : Nat.Prime 83401 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 .nil)))) (by decide +kernel)
private theorem p8016337319 : Nat.Prime 8016337319 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (17, 1), (257, 1), (83401, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p257 (.cons p83401 .nil))))) (by decide +kernel)
private theorem row22382 : Covered 22382 22383 :=
  one (certified_pair (j:=22382) (d:=165) p8016336989 p8016337319 (by decide +kernel))
private theorem p1953473 : Nat.Prime 1953473 :=
  certified_prime (a:=3) (f:=[(2, 6), (131, 1), (233, 1)]) (.cons p2 (.cons p131 (.cons p233 .nil))) (by decide +kernel)
private theorem p8017053193 : Nat.Prime 8017053193 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 3), (19, 1), (1953473, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1953473 .nil)))) (by decide +kernel)
private theorem p9377 : Nat.Prime 9377 :=
  certified_prime (a:=3) (f:=[(2, 5), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p14249 : Nat.Prime 14249 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (137, 1)]) (.cons p2 (.cons p13 (.cons p137 .nil))) (by decide +kernel)
private theorem p28499 : Nat.Prime 28499 :=
  certified_prime (a:=2) (f:=[(2, 1), (14249, 1)]) (.cons p2 (.cons p14249 .nil)) (by decide +kernel)
private theorem p8017053691 : Nat.Prime 8017053691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (9377, 1), (28499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9377 (.cons p28499 .nil))))) (by decide +kernel)
private theorem row22383 : Covered 22383 22384 :=
  one (certified_pair (j:=22383) (d:=249) p8017053193 p8017053691 (by decide +kernel))
private theorem p17011 : Nat.Prime 17011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p884573 : Nat.Prime 884573 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17011, 1)]) (.cons p2 (.cons p13 (.cons p17011 .nil))) (by decide +kernel)
private theorem p182222039 : Nat.Prime 182222039 :=
  certified_prime (a:=23) (f:=[(2, 1), (103, 1), (884573, 1)]) (.cons p2 (.cons p103 (.cons p884573 .nil))) (by decide +kernel)
private theorem p8017769717 : Nat.Prime 8017769717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (182222039, 1)]) (.cons p2 (.cons p11 (.cons p182222039 .nil))) (by decide +kernel)
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p8017769807 : Nat.Prime 8017769807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (239, 1), (251, 1), (3931, 1)]) (.cons p2 (.cons p17 (.cons p239 (.cons p251 (.cons p3931 .nil))))) (by decide +kernel)
private theorem row22384 : Covered 22384 22385 :=
  one (certified_pair (j:=22384) (d:=45) p8017769717 p8017769807 (by decide +kernel))
private theorem p18661 : Nat.Prime 18661 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 .nil)))) (by decide +kernel)
private theorem p2649863 : Nat.Prime 2649863 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (18661, 1)]) (.cons p2 (.cons p71 (.cons p18661 .nil))) (by decide +kernel)
private theorem p8018485439 : Nat.Prime 8018485439 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (17, 1), (89, 1), (2649863, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p2649863 .nil)))) (by decide +kernel)
private theorem p146719 : Nat.Prime 146719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (11, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p8018486789 : Nat.Prime 8018486789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (1051, 1), (146719, 1)]) (.cons p2 (.cons p13 (.cons p1051 (.cons p146719 .nil)))) (by decide +kernel)
private theorem row22385 : Covered 22385 22386 :=
  one (certified_pair (j:=22385) (d:=675) p8018485439 p8018486789 (by decide +kernel))
private theorem p12490969 : Nat.Prime 12490969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (149, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p499 .nil))))) (by decide +kernel)
private theorem p8019202099 : Nat.Prime 8019202099 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (107, 1), (12490969, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p12490969 .nil)))) (by decide +kernel)
private theorem p1265657 : Nat.Prime 1265657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (97, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p233 .nil)))) (by decide +kernel)
private theorem p55688909 : Nat.Prime 55688909 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1265657, 1)]) (.cons p2 (.cons p11 (.cons p1265657 .nil))) (by decide +kernel)
private theorem p8019202897 : Nat.Prime 8019202897 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (55688909, 1)]) (.cons p2 (.cons p3 (.cons p55688909 .nil))) (by decide +kernel)
private theorem row22386 : Covered 22386 22387 :=
  one (certified_pair (j:=22386) (d:=399) p8019202099 p8019202897 (by decide +kernel))
private theorem p8753 : Nat.Prime 8753 :=
  certified_prime (a:=3) (f:=[(2, 4), (547, 1)]) (.cons p2 (.cons p547 .nil)) (by decide +kernel)
private theorem p38177 : Nat.Prime 38177 :=
  certified_prime (a:=3) (f:=[(2, 5), (1193, 1)]) (.cons p2 (.cons p1193 .nil)) (by decide +kernel)
private theorem p2004979687 : Nat.Prime 2004979687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (8753, 1), (38177, 1)]) (.cons p2 (.cons p3 (.cons p8753 (.cons p38177 .nil)))) (by decide +kernel)
private theorem p8019918749 : Nat.Prime 8019918749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2004979687, 1)]) (.cons p2 (.cons p2004979687 .nil)) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p85009 : Nat.Prime 85009 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p8019919079 : Nat.Prime 8019919079 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (43, 1), (1097, 1), (85009, 1)]) (.cons p2 (.cons p43 (.cons p1097 (.cons p85009 .nil)))) (by decide +kernel)
private theorem row22387 : Covered 22387 22388 :=
  one (certified_pair (j:=22387) (d:=165) p8019918749 p8019919079 (by decide +kernel))
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p8020634651 : Nat.Prime 8020634651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (31, 1), (173, 1), (4273, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p173 (.cons p4273 .nil)))))) (by decide +kernel)
private theorem p397849 : Nat.Prime 397849 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (11, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 .nil)))) (by decide +kernel)
private theorem p35806411 : Nat.Prime 35806411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (397849, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p397849 .nil)))) (by decide +kernel)
private theorem p1002579509 : Nat.Prime 1002579509 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (35806411, 1)]) (.cons p2 (.cons p7 (.cons p35806411 .nil))) (by decide +kernel)
private theorem p8020636073 : Nat.Prime 8020636073 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1002579509, 1)]) (.cons p2 (.cons p1002579509 .nil)) (by decide +kernel)
private theorem row22388 : Covered 22388 22389 :=
  one (certified_pair (j:=22388) (d:=711) p8020634651 p8020636073 (by decide +kernel))
private theorem p36833 : Nat.Prime 36833 :=
  certified_prime (a:=3) (f:=[(2, 5), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p957659 : Nat.Prime 957659 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (36833, 1)]) (.cons p2 (.cons p13 (.cons p36833 .nil))) (by decide +kernel)
private theorem p668445983 : Nat.Prime 668445983 :=
  certified_prime (a:=5) (f:=[(2, 1), (349, 1), (957659, 1)]) (.cons p2 (.cons p349 (.cons p957659 .nil))) (by decide +kernel)
private theorem p8021351797 : Nat.Prime 8021351797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (668445983, 1)]) (.cons p2 (.cons p3 (.cons p668445983 .nil))) (by decide +kernel)
private theorem p8021351887 : Nat.Prime 8021351887 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (3049, 1), (8273, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p3049 (.cons p8273 .nil))))) (by decide +kernel)
private theorem row22389 : Covered 22389 22390 :=
  one (certified_pair (j:=22389) (d:=45) p8021351797 p8021351887 (by decide +kernel))
private theorem p9419 : Nat.Prime 9419 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (277, 1)]) (.cons p2 (.cons p17 (.cons p277 .nil))) (by decide +kernel)
private theorem p8022068111 : Nat.Prime 8022068111 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (23, 3), (9419, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p9419 .nil))))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p56123 : Nat.Prime 56123 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2551, 1)]) (.cons p2 (.cons p11 (.cons p2551 .nil))) (by decide +kernel)
private theorem p112247 : Nat.Prime 112247 :=
  certified_prime (a:=5) (f:=[(2, 1), (56123, 1)]) (.cons p2 (.cons p56123 .nil)) (by decide +kernel)
private theorem p8022068597 : Nat.Prime 8022068597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (1051, 1), (112247, 1)]) (.cons p2 (.cons p17 (.cons p1051 (.cons p112247 .nil)))) (by decide +kernel)
private theorem row22390 : Covered 22390 22391 :=
  one (certified_pair (j:=22390) (d:=243) p8022068111 p8022068597 (by decide +kernel))
private theorem p23736047 : Nat.Prime 23736047 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (127, 1), (239, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p127 (.cons p239 .nil))))) (by decide +kernel)
private theorem p8022783887 : Nat.Prime 8022783887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 2), (23736047, 1)]) (.cons p2 (.cons p13 (.cons p23736047 .nil))) (by decide +kernel)
private theorem p16937 : Nat.Prime 16937 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (73, 1)]) (.cons p2 (.cons p29 (.cons p73 .nil))) (by decide +kernel)
private theorem p8022785909 : Nat.Prime 8022785909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (79, 1), (1499, 1), (16937, 1)]) (.cons p2 (.cons p79 (.cons p1499 (.cons p16937 .nil)))) (by decide +kernel)
private theorem row22391 : Covered 22391 22392 :=
  one (certified_pair (j:=22391) (d:=1011) p8022783887 p8022785909 (by decide +kernel))
private theorem p8023501261 : Nat.Prime 8023501261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (19, 1), (71, 1), (173, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p71 (.cons p173 (.cons p191 .nil))))))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p8023501687 : Nat.Prime 8023501687 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (59, 1), (71, 1), (73, 1), (4373, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p71 (.cons p73 (.cons p4373 .nil)))))) (by decide +kernel)
private theorem row22392 : Covered 22392 22393 :=
  one (certified_pair (j:=22392) (d:=213) p8023501261 p8023501687 (by decide +kernel))
private theorem p4177 : Nat.Prime 4177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p240131 : Nat.Prime 240131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (37, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p59 .nil))))) (by decide +kernel)
private theorem p8024217497 : Nat.Prime 8024217497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (4177, 1), (240131, 1)]) (.cons p2 (.cons p4177 (.cons p240131 .nil))) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4012109333 : Nat.Prime 4012109333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (2269, 1), (5741, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2269 (.cons p5741 .nil))))) (by decide +kernel)
private theorem p8024218667 : Nat.Prime 8024218667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4012109333, 1)]) (.cons p2 (.cons p4012109333 .nil)) (by decide +kernel)
private theorem row22393 : Covered 22393 22394 :=
  one (certified_pair (j:=22393) (d:=585) p8024217497 p8024218667 (by decide +kernel))
private theorem p1337489 : Nat.Prime 1337489 :=
  certified_prime (a:=3) (f:=[(2, 4), (179, 1), (467, 1)]) (.cons p2 (.cons p179 (.cons p467 .nil))) (by decide +kernel)
private theorem p802493401 : Nat.Prime 802493401 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (1337489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1337489 .nil)))) (by decide +kernel)
private theorem p8024934011 : Nat.Prime 8024934011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (802493401, 1)]) (.cons p2 (.cons p5 (.cons p802493401 .nil))) (by decide +kernel)
private theorem p1003116929 : Nat.Prime 1003116929 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (491, 1), (1451, 1)]) (.cons p2 (.cons p11 (.cons p491 (.cons p1451 .nil)))) (by decide +kernel)
private theorem p8024935433 : Nat.Prime 8024935433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1003116929, 1)]) (.cons p2 (.cons p1003116929 .nil)) (by decide +kernel)
private theorem row22394 : Covered 22394 22395 :=
  one (certified_pair (j:=22394) (d:=711) p8024934011 p8024935433 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7027 : Nat.Prime 7027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p70271 : Nat.Prime 70271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7027, 1)]) (.cons p2 (.cons p5 (.cons p7027 .nil))) (by decide +kernel)
private theorem p8025650911 : Nat.Prime 8025650911 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (5, 1), (47, 1), (70271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p70271 .nil))))) (by decide +kernel)
private theorem p10957 : Nat.Prime 10957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p8025651877 : Nat.Prime 8025651877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1), (179, 1), (10957, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p179 (.cons p10957 .nil)))))) (by decide +kernel)
private theorem row22395 : Covered 22395 22396 :=
  one (certified_pair (j:=22395) (d:=483) p8025650911 p8025651877 (by decide +kernel))
private theorem p696491 : Nat.Prime 696491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 2), (241, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p241 .nil)))) (by decide +kernel)
private theorem p1392983 : Nat.Prime 1392983 :=
  certified_prime (a:=5) (f:=[(2, 1), (696491, 1)]) (.cons p2 (.cons p696491 .nil)) (by decide +kernel)
private theorem p8026368047 : Nat.Prime 8026368047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (67, 1), (1392983, 1)]) (.cons p2 (.cons p43 (.cons p67 (.cons p1392983 .nil)))) (by decide +kernel)
private theorem p31249 : Nat.Prime 31249 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8026368149 : Nat.Prime 8026368149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (157, 1), (409, 1), (31249, 1)]) (.cons p2 (.cons p157 (.cons p409 (.cons p31249 .nil)))) (by decide +kernel)
private theorem row22396 : Covered 22396 22397 :=
  one (certified_pair (j:=22396) (d:=51) p8026368047 p8026368149 (by decide +kernel))
private theorem p3017701 : Nat.Prime 3017701 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 2), (5, 2), (7, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p479 .nil))))) (by decide +kernel)
private theorem p211239071 : Nat.Prime 211239071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (3017701, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3017701 .nil)))) (by decide +kernel)
private theorem p8027084699 : Nat.Prime 8027084699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (211239071, 1)]) (.cons p2 (.cons p19 (.cons p211239071 .nil))) (by decide +kernel)
private theorem p262049 : Nat.Prime 262049 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (431, 1)]) (.cons p2 (.cons p19 (.cons p431 .nil))) (by decide +kernel)
private theorem p8027084969 : Nat.Prime 8027084969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (547, 1), (262049, 1)]) (.cons p2 (.cons p7 (.cons p547 (.cons p262049 .nil)))) (by decide +kernel)
private theorem row22397 : Covered 22397 22398 :=
  one (certified_pair (j:=22397) (d:=135) p8027084699 p8027084969 (by decide +kernel))
private theorem p8027801371 : Nat.Prime 8027801371 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (59, 1), (113, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p59 (.cons p113 (.cons p787 .nil))))))) (by decide +kernel)
private theorem p12713 : Nat.Prime 12713 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (227, 1)]) (.cons p2 (.cons p7 (.cons p227 .nil))) (by decide +kernel)
private theorem p8027801833 : Nat.Prime 8027801833 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (83, 1), (317, 1), (12713, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p317 (.cons p12713 .nil))))) (by decide +kernel)
private theorem row22398 : Covered 22398 22399 :=
  one (certified_pair (j:=22398) (d:=231) p8027801371 p8027801833 (by decide +kernel))
private theorem p8028518093 : Nat.Prime 8028518093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (23, 1), (571, 1), (3119, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p571 (.cons p3119 .nil))))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p13859 : Nat.Prime 13859 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (41, 1)]) (.cons p2 (.cons p13 (.cons p41 .nil))) (by decide +kernel)
private theorem p802851871 : Nat.Prime 802851871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1931, 1), (13859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1931 (.cons p13859 .nil))))) (by decide +kernel)
private theorem p8028518711 : Nat.Prime 8028518711 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (802851871, 1)]) (.cons p2 (.cons p5 (.cons p802851871 .nil))) (by decide +kernel)
private theorem row22399 : Covered 22399 22400 :=
  one (certified_pair (j:=22399) (d:=309) p8028518093 p8028518711 (by decide +kernel))
private theorem p17053 : Nat.Prime 17053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p401461727 : Nat.Prime 401461727 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (149, 1), (17053, 1)]) (.cons p2 (.cons p79 (.cons p149 (.cons p17053 .nil)))) (by decide +kernel)
private theorem p8029234541 : Nat.Prime 8029234541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (401461727, 1)]) (.cons p2 (.cons p5 (.cons p401461727 .nil))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p6659 : Nat.Prime 6659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3329, 1)]) (.cons p2 (.cons p3329 .nil)) (by decide +kernel)
private theorem p45108067 : Nat.Prime 45108067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1129, 1), (6659, 1)]) (.cons p2 (.cons p3 (.cons p1129 (.cons p6659 .nil)))) (by decide +kernel)
private theorem p8029235927 : Nat.Prime 8029235927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (89, 1), (45108067, 1)]) (.cons p2 (.cons p89 (.cons p45108067 .nil))) (by decide +kernel)
private theorem row22400 : Covered 22400 22401 :=
  one (certified_pair (j:=22400) (d:=693) p8029234541 p8029235927 (by decide +kernel))
private theorem p239243 : Nat.Prime 239243 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p37 (.cons p53 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1338325343 : Nat.Prime 1338325343 :=
  certified_prime (a:=5) (f:=[(2, 1), (2797, 1), (239243, 1)]) (.cons p2 (.cons p2797 (.cons p239243 .nil))) (by decide +kernel)
private theorem p8029952059 : Nat.Prime 8029952059 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1338325343, 1)]) (.cons p2 (.cons p3 (.cons p1338325343 .nil))) (by decide +kernel)
private theorem p8893 : Nat.Prime 8893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p12541 : Nat.Prime 12541 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p8029952137 : Nat.Prime 8029952137 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 3), (3, 2), (8893, 1), (12541, 1)]) (.cons p2 (.cons p3 (.cons p8893 (.cons p12541 .nil)))) (by decide +kernel)
private theorem row22401 : Covered 22401 22402 :=
  one (certified_pair (j:=22401) (d:=39) p8029952059 p8029952137 (by decide +kernel))
private theorem p19483 : Nat.Prime 19483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p191 .nil)))) (by decide +kernel)
private theorem p818287 : Nat.Prime 818287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19483, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19483 .nil)))) (by decide +kernel)
private theorem p8030668619 : Nat.Prime 8030668619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (701, 1), (818287, 1)]) (.cons p2 (.cons p7 (.cons p701 (.cons p818287 .nil)))) (by decide +kernel)
private theorem p3227761 : Nat.Prime 3227761 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (4483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4483 .nil)))) (by decide +kernel)
private theorem p8030669369 : Nat.Prime 8030669369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (311, 1), (3227761, 1)]) (.cons p2 (.cons p311 (.cons p3227761 .nil))) (by decide +kernel)
private theorem row22402 : Covered 22402 22403 :=
  one (certified_pair (j:=22402) (d:=375) p8030668619 p8030669369 (by decide +kernel))
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p464081 : Nat.Prime 464081 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (5801, 1)]) (.cons p2 (.cons p5 (.cons p5801 .nil))) (by decide +kernel)
private theorem p8031385787 : Nat.Prime 8031385787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (509, 1), (464081, 1)]) (.cons p2 (.cons p17 (.cons p509 (.cons p464081 .nil)))) (by decide +kernel)
private theorem p27133061 : Nat.Prime 27133061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (107, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p107 (.cons p409 .nil))))) (by decide +kernel)
private theorem p8031386057 : Nat.Prime 8031386057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (37, 1), (27133061, 1)]) (.cons p2 (.cons p37 (.cons p27133061 .nil))) (by decide +kernel)
private theorem row22403 : Covered 22403 22404 :=
  one (certified_pair (j:=22403) (d:=135) p8031385787 p8031386057 (by decide +kernel))
private theorem p18854701 : Nat.Prime 18854701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (17, 1), (3697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p3697 .nil))))) (by decide +kernel)
private theorem p8032102627 : Nat.Prime 8032102627 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (18854701, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p18854701 .nil)))) (by decide +kernel)
private theorem p8032103137 : Nat.Prime 8032103137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (151, 1), (191, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p191 (.cons p967 .nil))))) (by decide +kernel)
private theorem row22404 : Covered 22404 22405 :=
  one (certified_pair (j:=22404) (d:=255) p8032102627 p8032103137 (by decide +kernel))
private theorem p95311 : Nat.Prime 95311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p353 .nil)))) (by decide +kernel)
private theorem p953111 : Nat.Prime 953111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (95311, 1)]) (.cons p2 (.cons p5 (.cons p95311 .nil))) (by decide +kernel)
private theorem p81967547 : Nat.Prime 81967547 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (953111, 1)]) (.cons p2 (.cons p43 (.cons p953111 .nil))) (by decide +kernel)
private theorem p8032819607 : Nat.Prime 8032819607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (81967547, 1)]) (.cons p2 (.cons p7 (.cons p81967547 .nil))) (by decide +kernel)
private theorem p54013 : Nat.Prime 54013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p643 .nil)))) (by decide +kernel)
private theorem p1188287 : Nat.Prime 1188287 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (54013, 1)]) (.cons p2 (.cons p11 (.cons p54013 .nil))) (by decide +kernel)
private theorem p401641007 : Nat.Prime 401641007 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (1188287, 1)]) (.cons p2 (.cons p13 (.cons p1188287 .nil))) (by decide +kernel)
private theorem p8032820141 : Nat.Prime 8032820141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (401641007, 1)]) (.cons p2 (.cons p5 (.cons p401641007 .nil))) (by decide +kernel)
private theorem row22405 : Covered 22405 22406 :=
  one (certified_pair (j:=22405) (d:=267) p8032819607 p8032820141 (by decide +kernel))
private theorem p17351 : Nat.Prime 17351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (347, 1)]) (.cons p2 (.cons p5 (.cons p347 .nil))) (by decide +kernel)
private theorem p34703 : Nat.Prime 34703 :=
  certified_prime (a:=5) (f:=[(2, 1), (17351, 1)]) (.cons p2 (.cons p17351 .nil)) (by decide +kernel)
private theorem p8033536283 : Nat.Prime 8033536283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (283, 1), (409, 1), (34703, 1)]) (.cons p2 (.cons p283 (.cons p409 (.cons p34703 .nil)))) (by decide +kernel)
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p45599 : Nat.Prime 45599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (3257, 1)]) (.cons p2 (.cons p7 (.cons p3257 .nil))) (by decide +kernel)
private theorem p91199 : Nat.Prime 91199 :=
  certified_prime (a:=11) (f:=[(2, 1), (45599, 1)]) (.cons p2 (.cons p45599 .nil)) (by decide +kernel)
private theorem p8033537513 : Nat.Prime 8033537513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (11, 2), (13, 1), (91199, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p91199 .nil))))) (by decide +kernel)
private theorem row22406 : Covered 22406 22407 :=
  one (certified_pair (j:=22406) (d:=615) p8033536283 p8033537513 (by decide +kernel))
private theorem p2231737 : Nat.Prime 2231737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (23, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p311 .nil))))) (by decide +kernel)
private theorem p22317371 : Nat.Prime 22317371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2231737, 1)]) (.cons p2 (.cons p5 (.cons p2231737 .nil))) (by decide +kernel)
private theorem p133904227 : Nat.Prime 133904227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (22317371, 1)]) (.cons p2 (.cons p3 (.cons p22317371 .nil))) (by decide +kernel)
private theorem p8034253621 : Nat.Prime 8034253621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (133904227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p133904227 .nil)))) (by decide +kernel)
private theorem p1339042381 : Nat.Prime 1339042381 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (89, 1), (19289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p89 (.cons p19289 .nil)))))) (by decide +kernel)
private theorem p8034254287 : Nat.Prime 8034254287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (1339042381, 1)]) (.cons p2 (.cons p3 (.cons p1339042381 .nil))) (by decide +kernel)
private theorem row22407 : Covered 22407 22408 :=
  one (certified_pair (j:=22407) (d:=333) p8034253621 p8034254287 (by decide +kernel))
private theorem p39971 : Nat.Prime 39971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p571 .nil)))) (by decide +kernel)
private theorem p8034970421 : Nat.Prime 8034970421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 2), (39971, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p39971 .nil))))) (by decide +kernel)
private theorem p174673297 : Nat.Prime 174673297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (149, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p1163 .nil))))) (by decide +kernel)
private theorem p8034971663 : Nat.Prime 8034971663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (174673297, 1)]) (.cons p2 (.cons p23 (.cons p174673297 .nil))) (by decide +kernel)
private theorem row22408 : Covered 22408 22409 :=
  one (certified_pair (j:=22408) (d:=621) p8034970421 p8034971663 (by decide +kernel))
private theorem p30133 : Nat.Prime 30133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 5), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p133337 : Nat.Prime 133337 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2381, 1)]) (.cons p2 (.cons p7 (.cons p2381 .nil))) (by decide +kernel)
private theorem p8035687643 : Nat.Prime 8035687643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (30133, 1), (133337, 1)]) (.cons p2 (.cons p30133 (.cons p133337 .nil))) (by decide +kernel)
private theorem p27809 : Nat.Prime 27809 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (79, 1)]) (.cons p2 (.cons p11 (.cons p79 .nil))) (by decide +kernel)
private theorem p200892217 : Nat.Prime 200892217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (43, 1), (27809, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p27809 .nil))))) (by decide +kernel)
private theorem p8035688681 : Nat.Prime 8035688681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (200892217, 1)]) (.cons p2 (.cons p5 (.cons p200892217 .nil))) (by decide +kernel)
private theorem row22409 : Covered 22409 22410 :=
  one (certified_pair (j:=22409) (d:=519) p8035687643 p8035688681 (by decide +kernel))
private theorem p8929339 : Nat.Prime 8929339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (193, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 (.cons p701 .nil))))) (by decide +kernel)
private theorem p8036405101 : Nat.Prime 8036405101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (8929339, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8929339 .nil)))) (by decide +kernel)
private theorem p234161 : Nat.Prime 234161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (2927, 1)]) (.cons p2 (.cons p5 (.cons p2927 .nil))) (by decide +kernel)
private theorem p1339400921 : Nat.Prime 1339400921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (13, 1), (234161, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p234161 .nil))))) (by decide +kernel)
private theorem p8036405527 : Nat.Prime 8036405527 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1339400921, 1)]) (.cons p2 (.cons p3 (.cons p1339400921 .nil))) (by decide +kernel)
private theorem row22410 : Covered 22410 22411 :=
  one (certified_pair (j:=22410) (d:=213) p8036405101 p8036405527 (by decide +kernel))
private theorem p26759 : Nat.Prime 26759 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (787, 1)]) (.cons p2 (.cons p17 (.cons p787 .nil))) (by decide +kernel)
private theorem p2782937 : Nat.Prime 2782937 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (26759, 1)]) (.cons p2 (.cons p13 (.cons p26759 .nil))) (by decide +kernel)
private theorem p8037122057 : Nat.Prime 8037122057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 2), (2782937, 1)]) (.cons p2 (.cons p19 (.cons p2782937 .nil))) (by decide +kernel)
private theorem p309120113 : Nat.Prime 309120113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (17, 1), (179, 1), (907, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p179 (.cons p907 .nil))))) (by decide +kernel)
private theorem p8037122939 : Nat.Prime 8037122939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (309120113, 1)]) (.cons p2 (.cons p13 (.cons p309120113 .nil))) (by decide +kernel)
private theorem row22411 : Covered 22411 22412 :=
  one (certified_pair (j:=22411) (d:=441) p8037122057 p8037122939 (by decide +kernel))
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p35171 : Nat.Prime 35171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3517, 1)]) (.cons p2 (.cons p5 (.cons p3517 .nil))) (by decide +kernel)
private theorem p287065703 : Nat.Prime 287065703 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (53, 1), (35171, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p53 (.cons p35171 .nil))))) (by decide +kernel)
private theorem p574131407 : Nat.Prime 574131407 :=
  certified_prime (a:=5) (f:=[(2, 1), (287065703, 1)]) (.cons p2 (.cons p287065703 .nil)) (by decide +kernel)
private theorem p8037839699 : Nat.Prime 8037839699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (574131407, 1)]) (.cons p2 (.cons p7 (.cons p574131407 .nil))) (by decide +kernel)
private theorem p15121 : Nat.Prime 15121 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p33223 : Nat.Prime 33223 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (7, 2), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 .nil)))) (by decide +kernel)
private theorem p8037839729 : Nat.Prime 8037839729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (15121, 1), (33223, 1)]) (.cons p2 (.cons p15121 (.cons p33223 .nil))) (by decide +kernel)
private theorem row22412 : Covered 22412 22413 :=
  one (certified_pair (j:=22412) (d:=15) p8037839699 p8037839729 (by decide +kernel))
private theorem p23473 : Nat.Prime 23473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p93893 : Nat.Prime 93893 :=
  certified_prime (a:=2) (f:=[(2, 2), (23473, 1)]) (.cons p2 (.cons p23473 .nil)) (by decide +kernel)
private theorem p8038555303 : Nat.Prime 8038555303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (751, 1), (93893, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p751 (.cons p93893 .nil))))) (by decide +kernel)
private theorem p338323 : Nat.Prime 338323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p499 .nil)))) (by decide +kernel)
private theorem p2029939 : Nat.Prime 2029939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (338323, 1)]) (.cons p2 (.cons p3 (.cons p338323 .nil))) (by decide +kernel)
private theorem p44658659 : Nat.Prime 44658659 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2029939, 1)]) (.cons p2 (.cons p11 (.cons p2029939 .nil))) (by decide +kernel)
private theorem p8038558621 : Nat.Prime 8038558621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (44658659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p44658659 .nil)))) (by decide +kernel)
private theorem row22413 : Covered 22413 22414 :=
  one (certified_pair (j:=22413) (d:=1659) p8038555303 p8038558621 (by decide +kernel))
private theorem p25303 : Nat.Prime 25303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4217, 1)]) (.cons p2 (.cons p3 (.cons p4217 .nil))) (by decide +kernel)
private theorem p2378483 : Nat.Prime 2378483 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (25303, 1)]) (.cons p2 (.cons p47 (.cons p25303 .nil))) (by decide +kernel)
private theorem p8039272541 : Nat.Prime 8039272541 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 2), (5, 1), (13, 2), (2378483, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2378483 .nil)))) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p44119 : Nat.Prime 44119 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p8039275943 : Nat.Prime 8039275943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (2939, 1), (44119, 1)]) (.cons p2 (.cons p31 (.cons p2939 (.cons p44119 .nil)))) (by decide +kernel)
private theorem row22414 : Covered 22414 22415 :=
  one (certified_pair (j:=22414) (d:=1701) p8039272541 p8039275943 (by decide +kernel))
private theorem p134089 : Nat.Prime 134089 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (37, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p151 .nil)))) (by decide +kernel)
private theorem p536357 : Nat.Prime 536357 :=
  certified_prime (a:=2) (f:=[(2, 2), (134089, 1)]) (.cons p2 (.cons p134089 .nil)) (by decide +kernel)
private theorem p8039991431 : Nat.Prime 8039991431 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (1499, 1), (536357, 1)]) (.cons p2 (.cons p5 (.cons p1499 (.cons p536357 .nil)))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p15299 : Nat.Prime 15299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7649, 1)]) (.cons p2 (.cons p7649 .nil)) (by decide +kernel)
private theorem p6569 : Nat.Prime 6569 :=
  certified_prime (a:=3) (f:=[(2, 3), (821, 1)]) (.cons p2 (.cons p821 .nil)) (by decide +kernel)
private theorem p131381 : Nat.Prime 131381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6569, 1)]) (.cons p2 (.cons p5 (.cons p6569 .nil))) (by decide +kernel)
private theorem p8039991677 : Nat.Prime 8039991677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (15299, 1), (131381, 1)]) (.cons p2 (.cons p15299 (.cons p131381 .nil))) (by decide +kernel)
private theorem row22415 : Covered 22415 22416 :=
  one (certified_pair (j:=22415) (d:=123) p8039991431 p8039991677 (by decide +kernel))
private theorem p881077 : Nat.Prime 881077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p617 .nil))))) (by decide +kernel)
private theorem p8040708703 : Nat.Prime 8040708703 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 3), (13, 2), (881077, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p881077 .nil)))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p370813 : Nat.Prime 370813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (2377, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2377 .nil)))) (by decide +kernel)
private theorem p8040709093 : Nat.Prime 8040709093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (139, 1), (370813, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p139 (.cons p370813 .nil))))) (by decide +kernel)
private theorem row22416 : Covered 22416 22417 :=
  one (certified_pair (j:=22416) (d:=195) p8040708703 p8040709093 (by decide +kernel))
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p36067 : Nat.Prime 36067 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (6011, 1)]) (.cons p2 (.cons p3 (.cons p6011 .nil))) (by decide +kernel)
private theorem p8041426187 : Nat.Prime 8041426187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (2719, 1), (36067, 1)]) (.cons p2 (.cons p41 (.cons p2719 (.cons p36067 .nil)))) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p8041426361 : Nat.Prime 8041426361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (17, 1), (271, 1), (3967, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p271 (.cons p3967 .nil)))))) (by decide +kernel)
private theorem row22417 : Covered 22417 22418 :=
  one (certified_pair (j:=22417) (d:=87) p8041426187 p8041426361 (by decide +kernel))
private theorem p2532161 : Nat.Prime 2532161 :=
  certified_prime (a:=15) (f:=[(2, 6), (5, 1), (41, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p193 .nil)))) (by decide +kernel)
private theorem p8042143337 : Nat.Prime 8042143337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (397, 1), (2532161, 1)]) (.cons p2 (.cons p397 (.cons p2532161 .nil))) (by decide +kernel)
private theorem p260753 : Nat.Prime 260753 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (379, 1)]) (.cons p2 (.cons p43 (.cons p379 .nil))) (by decide +kernel)
private theorem p8042144027 : Nat.Prime 8042144027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (2203, 1), (260753, 1)]) (.cons p2 (.cons p7 (.cons p2203 (.cons p260753 .nil)))) (by decide +kernel)
private theorem row22418 : Covered 22418 22419 :=
  one (certified_pair (j:=22418) (d:=345) p8042143337 p8042144027 (by decide +kernel))
private theorem p8042860867 : Nat.Prime 8042860867 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (1123, 1), (32261, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1123 (.cons p32261 .nil))))) (by decide +kernel)
private theorem p1269391 : Nat.Prime 1269391 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (19, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p8042861377 : Nat.Prime 8042861377 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 2), (11, 1), (1269391, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1269391 .nil)))) (by decide +kernel)
private theorem row22419 : Covered 22419 22420 :=
  one (certified_pair (j:=22419) (d:=255) p8042860867 p8042861377 (by decide +kernel))
private theorem p8043578369 : Nat.Prime 8043578369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 10), (7, 1), (179, 1), (6269, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p6269 .nil)))) (by decide +kernel)
private theorem p4154741 : Nat.Prime 4154741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (293, 1), (709, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p709 .nil)))) (by decide +kernel)
private theorem p33237929 : Nat.Prime 33237929 :=
  certified_prime (a:=3) (f:=[(2, 3), (4154741, 1)]) (.cons p2 (.cons p4154741 .nil)) (by decide +kernel)
private theorem p8043578819 : Nat.Prime 8043578819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 2), (33237929, 1)]) (.cons p2 (.cons p11 (.cons p33237929 .nil))) (by decide +kernel)
private theorem row22420 : Covered 22420 22421 :=
  one (certified_pair (j:=22420) (d:=225) p8043578369 p8043578819 (by decide +kernel))
private theorem p71824069 : Nat.Prime 71824069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (89, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p89 (.cons p773 .nil))))) (by decide +kernel)
private theorem p8044295729 : Nat.Prime 8044295729 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (7, 1), (71824069, 1)]) (.cons p2 (.cons p7 (.cons p71824069 .nil))) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p34631 : Nat.Prime 34631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3463, 1)]) (.cons p2 (.cons p5 (.cons p3463 .nil))) (by decide +kernel)
private theorem p8044296467 : Nat.Prime 8044296467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (43, 1), (73, 1), (34631, 1)]) (.cons p2 (.cons p37 (.cons p43 (.cons p73 (.cons p34631 .nil))))) (by decide +kernel)
private theorem row22421 : Covered 22421 22422 :=
  one (certified_pair (j:=22421) (d:=369) p8044295729 p8044296467 (by decide +kernel))
private theorem p521929 : Nat.Prime 521929 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (11, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p659 .nil)))) (by decide +kernel)
private theorem p8045013607 : Nat.Prime 8045013607 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (367, 1), (521929, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 (.cons p521929 .nil))))) (by decide +kernel)
private theorem p71359 : Nat.Prime 71359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1699 .nil)))) (by decide +kernel)
private theorem p8045013661 : Nat.Prime 8045013661 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 2), (3, 1), (5, 1), (1879, 1), (71359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1879 (.cons p71359 .nil))))) (by decide +kernel)
private theorem row22422 : Covered 22422 22423 :=
  one (certified_pair (j:=22422) (d:=27) p8045013607 p8045013661 (by decide +kernel))
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p67181 : Nat.Prime 67181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3359, 1)]) (.cons p2 (.cons p5 (.cons p3359 .nil))) (by decide +kernel)
private theorem p8045730923 : Nat.Prime 8045730923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (233, 1), (257, 1), (67181, 1)]) (.cons p2 (.cons p233 (.cons p257 (.cons p67181 .nil)))) (by decide +kernel)
private theorem p43889 : Nat.Prime 43889 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (211, 1)]) (.cons p2 (.cons p13 (.cons p211 .nil))) (by decide +kernel)
private theorem p8045731481 : Nat.Prime 8045731481 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (4583, 1), (43889, 1)]) (.cons p2 (.cons p5 (.cons p4583 (.cons p43889 .nil)))) (by decide +kernel)
private theorem row22423 : Covered 22423 22424 :=
  one (certified_pair (j:=22423) (d:=279) p8045730923 p8045731481 (by decide +kernel))
private theorem p9283 : Nat.Prime 9283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p10079 : Nat.Prime 10079 :=
  certified_prime (a:=11) (f:=[(2, 1), (5039, 1)]) (.cons p2 (.cons p5039 .nil)) (by decide +kernel)
private theorem p8046448703 : Nat.Prime 8046448703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (9283, 1), (10079, 1)]) (.cons p2 (.cons p43 (.cons p9283 (.cons p10079 .nil)))) (by decide +kernel)
private theorem p18217 : Nat.Prime 18217 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8046448901 : Nat.Prime 8046448901 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (631, 1), (18217, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p631 (.cons p18217 .nil))))) (by decide +kernel)
private theorem row22424 : Covered 22424 22425 :=
  one (certified_pair (j:=22424) (d:=99) p8046448703 p8046448901 (by decide +kernel))
private theorem p15139 : Nat.Prime 15139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p13685657 : Nat.Prime 13685657 :=
  certified_prime (a:=3) (f:=[(2, 3), (113, 1), (15139, 1)]) (.cons p2 (.cons p113 (.cons p15139 .nil))) (by decide +kernel)
private theorem p8047166317 : Nat.Prime 8047166317 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (13685657, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13685657 .nil)))) (by decide +kernel)
private theorem p53647777 : Nat.Prime 53647777 :=
  certified_prime (a:=15) (f:=[(2, 5), (3, 2), (7, 1), (13, 1), (23, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p8047166551 : Nat.Prime 8047166551 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (53647777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53647777 .nil)))) (by decide +kernel)
private theorem row22425 : Covered 22425 22426 :=
  one (certified_pair (j:=22425) (d:=117) p8047166317 p8047166551 (by decide +kernel))
private theorem p11393 : Nat.Prime 11393 :=
  certified_prime (a:=3) (f:=[(2, 7), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p159503 : Nat.Prime 159503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11393, 1)]) (.cons p2 (.cons p7 (.cons p11393 .nil))) (by decide +kernel)
private theorem p8047883369 : Nat.Prime 8047883369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (53, 1), (159503, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p53 (.cons p159503 .nil))))) (by decide +kernel)
private theorem p9511 : Nat.Prime 9511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p317 .nil)))) (by decide +kernel)
private theorem p19231 : Nat.Prime 19231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p641 .nil)))) (by decide +kernel)
private theorem p423083 : Nat.Prime 423083 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19231, 1)]) (.cons p2 (.cons p11 (.cons p19231 .nil))) (by decide +kernel)
private theorem p8047884827 : Nat.Prime 8047884827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (9511, 1), (423083, 1)]) (.cons p2 (.cons p9511 (.cons p423083 .nil))) (by decide +kernel)
private theorem row22426 : Covered 22426 22427 :=
  one (certified_pair (j:=22426) (d:=729) p8047883369 p8047884827 (by decide +kernel))
private theorem p42437 : Nat.Prime 42437 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 2)]) (.cons p2 (.cons p103 .nil)) (by decide +kernel)
private theorem p138768991 : Nat.Prime 138768991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1), (42437, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p42437 .nil))))) (by decide +kernel)
private theorem p8048601479 : Nat.Prime 8048601479 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (29, 1), (138768991, 1)]) (.cons p2 (.cons p29 (.cons p138768991 .nil))) (by decide +kernel)
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p33871 : Nat.Prime 33871 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p203227 : Nat.Prime 203227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (33871, 1)]) (.cons p2 (.cons p3 (.cons p33871 .nil))) (by decide +kernel)
private theorem p8048602109 : Nat.Prime 8048602109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (9901, 1), (203227, 1)]) (.cons p2 (.cons p9901 (.cons p203227 .nil))) (by decide +kernel)
private theorem row22427 : Covered 22427 22428 :=
  one (certified_pair (j:=22427) (d:=315) p8048601479 p8048602109 (by decide +kernel))
private theorem p113537 : Nat.Prime 113537 :=
  certified_prime (a:=3) (f:=[(2, 7), (887, 1)]) (.cons p2 (.cons p887 .nil)) (by decide +kernel)
private theorem p8049319153 : Nat.Prime 8049319153 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (211, 1), (113537, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 (.cons p113537 .nil))))) (by decide +kernel)
private theorem p89051 : Nat.Prime 89051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p137 .nil)))) (by decide +kernel)
private theorem p8049319891 : Nat.Prime 8049319891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (131, 1), (89051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p131 (.cons p89051 .nil)))))) (by decide +kernel)
private theorem row22428 : Covered 22428 22429 :=
  one (certified_pair (j:=22428) (d:=369) p8049319153 p8049319891 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p13110809 : Nat.Prime 13110809 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (149, 1), (647, 1)]) (.cons p2 (.cons p17 (.cons p149 (.cons p647 .nil)))) (by decide +kernel)
private theorem p8050036727 : Nat.Prime 8050036727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (307, 1), (13110809, 1)]) (.cons p2 (.cons p307 (.cons p13110809 .nil))) (by decide +kernel)
private theorem p16567 : Nat.Prime 16567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p251 .nil)))) (by decide +kernel)
private theorem p8050037837 : Nat.Prime 8050037837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (331, 1), (367, 1), (16567, 1)]) (.cons p2 (.cons p331 (.cons p367 (.cons p16567 .nil)))) (by decide +kernel)
private theorem row22429 : Covered 22429 22430 :=
  one (certified_pair (j:=22429) (d:=555) p8050036727 p8050037837 (by decide +kernel))
private theorem p63067 : Nat.Prime 63067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p457 .nil)))) (by decide +kernel)
private theorem p8050754819 : Nat.Prime 8050754819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (83, 1), (769, 1), (63067, 1)]) (.cons p2 (.cons p83 (.cons p769 (.cons p63067 .nil)))) (by decide +kernel)
private theorem p8050755329 : Nat.Prime 8050755329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (7, 1), (11, 2), (107, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p107 (.cons p347 .nil))))) (by decide +kernel)
private theorem row22430 : Covered 22430 22431 :=
  one (certified_pair (j:=22430) (d:=255) p8050754819 p8050755329 (by decide +kernel))
private theorem p8923 : Nat.Prime 8923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p1487 .nil))) (by decide +kernel)
private theorem p191701733 : Nat.Prime 191701733 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (131, 1), (8923, 1)]) (.cons p2 (.cons p41 (.cons p131 (.cons p8923 .nil)))) (by decide +kernel)
private theorem p8051472787 : Nat.Prime 8051472787 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (191701733, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p191701733 .nil)))) (by decide +kernel)
private theorem p18637669 : Nat.Prime 18637669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (89, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p277 .nil))))) (by decide +kernel)
private theorem p8051473009 : Nat.Prime 8051473009 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 3), (18637669, 1)]) (.cons p2 (.cons p3 (.cons p18637669 .nil))) (by decide +kernel)
private theorem row22431 : Covered 22431 22432 :=
  one (certified_pair (j:=22431) (d:=111) p8051472787 p8051473009 (by decide +kernel))
private theorem p66161 : Nat.Prime 66161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p827 .nil))) (by decide +kernel)
private theorem p8052190667 : Nat.Prime 8052190667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (31, 1), (151, 1), (66161, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p151 (.cons p66161 .nil))))) (by decide +kernel)
private theorem p6421 : Nat.Prime 6421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p8052190841 : Nat.Prime 8052190841 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (5, 1), (107, 1), (293, 1), (6421, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p293 (.cons p6421 .nil))))) (by decide +kernel)
private theorem row22432 : Covered 22432 22433 :=
  one (certified_pair (j:=22432) (d:=87) p8052190667 p8052190841 (by decide +kernel))
private theorem p25951 : Nat.Prime 25951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 .nil)))) (by decide +kernel)
private theorem p8052906713 : Nat.Prime 8052906713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (79, 1), (491, 1), (25951, 1)]) (.cons p2 (.cons p79 (.cons p491 (.cons p25951 .nil)))) (by decide +kernel)
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p18727699 : Nat.Prime 18727699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (37, 1), (7669, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p7669 .nil))))) (by decide +kernel)
private theorem p8052910571 : Nat.Prime 8052910571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (18727699, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p18727699 .nil)))) (by decide +kernel)
private theorem row22433 : Covered 22433 22434 :=
  one (certified_pair (j:=22433) (d:=1929) p8052906713 p8052910571 (by decide +kernel))
private theorem p4863301 : Nat.Prime 4863301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (13, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p8053626457 : Nat.Prime 8053626457 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (23, 1), (4863301, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p4863301 .nil)))) (by decide +kernel)
private theorem p2911651 : Nat.Prime 2911651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (47, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p8053626667 : Nat.Prime 8053626667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (461, 1), (2911651, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p2911651 .nil)))) (by decide +kernel)
private theorem row22434 : Covered 22434 22435 :=
  one (certified_pair (j:=22434) (d:=105) p8053626457 p8053626667 (by decide +kernel))
private theorem p8054344241 : Nat.Prime 8054344241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (1987, 1), (2203, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1987 (.cons p2203 .nil))))) (by decide +kernel)
private theorem p4760251 : Nat.Prime 4760251 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 3), (11, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p577 .nil))))) (by decide +kernel)
private theorem p85684519 : Nat.Prime 85684519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4760251, 1)]) (.cons p2 (.cons p3 (.cons p4760251 .nil))) (by decide +kernel)
private theorem p8054344787 : Nat.Prime 8054344787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (85684519, 1)]) (.cons p2 (.cons p47 (.cons p85684519 .nil))) (by decide +kernel)
private theorem row22435 : Covered 22435 22436 :=
  one (certified_pair (j:=22435) (d:=273) p8054344241 p8054344787 (by decide +kernel))
private theorem p39103 : Nat.Prime 39103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p8055061589 : Nat.Prime 8055061589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (1051, 1), (39103, 1)]) (.cons p2 (.cons p7 (.cons p1051 (.cons p39103 .nil)))) (by decide +kernel)
private theorem p12791 : Nat.Prime 12791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1279, 1)]) (.cons p2 (.cons p5 (.cons p1279 .nil))) (by decide +kernel)
private theorem p25583 : Nat.Prime 25583 :=
  certified_prime (a:=5) (f:=[(2, 1), (12791, 1)]) (.cons p2 (.cons p12791 .nil)) (by decide +kernel)
private theorem p309810131 : Nat.Prime 309810131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (173, 1), (25583, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p173 (.cons p25583 .nil))))) (by decide +kernel)
private theorem p8055063407 : Nat.Prime 8055063407 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (13, 1), (309810131, 1)]) (.cons p2 (.cons p13 (.cons p309810131 .nil))) (by decide +kernel)
private theorem row22436 : Covered 22436 22437 :=
  one (certified_pair (j:=22436) (d:=909) p8055061589 p8055063407 (by decide +kernel))
private theorem p49727039 : Nat.Prime 49727039 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (37, 1), (53, 1), (409, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p53 (.cons p409 .nil))))) (by decide +kernel)
private theorem p8055780319 : Nat.Prime 8055780319 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (49727039, 1)]) (.cons p2 (.cons p3 (.cons p49727039 .nil))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p211039 : Nat.Prime 211039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2069 .nil)))) (by decide +kernel)
private theorem p8055780709 : Nat.Prime 8055780709 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (3181, 1), (211039, 1)]) (.cons p2 (.cons p3 (.cons p3181 (.cons p211039 .nil)))) (by decide +kernel)
private theorem row22437 : Covered 22437 22438 :=
  one (certified_pair (j:=22437) (d:=195) p8055780319 p8055780709 (by decide +kernel))
private theorem p13327 : Nat.Prime 13327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p2221 .nil))) (by decide +kernel)
private theorem p133271 : Nat.Prime 133271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (13327, 1)]) (.cons p2 (.cons p5 (.cons p13327 .nil))) (by decide +kernel)
private theorem p8056498493 : Nat.Prime 8056498493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (127, 1), (133271, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p127 (.cons p133271 .nil))))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p134274977 : Nat.Prime 134274977 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (17, 1), (19, 1), (1181, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19 (.cons p1181 .nil))))) (by decide +kernel)
private theorem p805649863 : Nat.Prime 805649863 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (134274977, 1)]) (.cons p2 (.cons p3 (.cons p134274977 .nil))) (by decide +kernel)
private theorem p8056498631 : Nat.Prime 8056498631 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (805649863, 1)]) (.cons p2 (.cons p5 (.cons p805649863 .nil))) (by decide +kernel)
private theorem row22438 : Covered 22438 22439 :=
  one (certified_pair (j:=22438) (d:=69) p8056498493 p8056498631 (by decide +kernel))
private theorem p33021379 : Nat.Prime 33021379 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (13, 1), (17, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p2767 .nil))))) (by decide +kernel)
private theorem p8057216477 : Nat.Prime 8057216477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (33021379, 1)]) (.cons p2 (.cons p61 (.cons p33021379 .nil))) (by decide +kernel)
private theorem p209801 : Nat.Prime 209801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (1049, 1)]) (.cons p2 (.cons p5 (.cons p1049 .nil))) (by decide +kernel)
private theorem p419603 : Nat.Prime 419603 :=
  certified_prime (a:=2) (f:=[(2, 1), (209801, 1)]) (.cons p2 (.cons p209801 .nil)) (by decide +kernel)
private theorem p8057216807 : Nat.Prime 8057216807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (9601, 1), (419603, 1)]) (.cons p2 (.cons p9601 (.cons p419603 .nil))) (by decide +kernel)
private theorem row22439 : Covered 22439 22440 :=
  one (certified_pair (j:=22439) (d:=165) p8057216477 p8057216807 (by decide +kernel))
private theorem p111581 : Nat.Prime 111581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p797 .nil)))) (by decide +kernel)
private theorem p7587509 : Nat.Prime 7587509 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (111581, 1)]) (.cons p2 (.cons p17 (.cons p111581 .nil))) (by decide +kernel)
private theorem p8057934559 : Nat.Prime 8057934559 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (59, 1), (7587509, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p7587509 .nil)))) (by decide +kernel)
private theorem p8057934949 : Nat.Prime 8057934949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (43, 1), (421, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p421 (.cons p757 .nil)))))) (by decide +kernel)
private theorem row22440 : Covered 22440 22441 :=
  one (certified_pair (j:=22440) (d:=195) p8057934559 p8057934949 (by decide +kernel))
private theorem p325681 : Nat.Prime 325681 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p59 .nil))))) (by decide +kernel)
private theorem p3908173 : Nat.Prime 3908173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (325681, 1)]) (.cons p2 (.cons p3 (.cons p325681 .nil))) (by decide +kernel)
private theorem p8058652727 : Nat.Prime 8058652727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1031, 1), (3908173, 1)]) (.cons p2 (.cons p1031 (.cons p3908173 .nil))) (by decide +kernel)
private theorem p30069601 : Nat.Prime 30069601 :=
  certified_prime (a:=43) (f:=[(2, 5), (3, 1), (5, 2), (11, 1), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p8058653069 : Nat.Prime 8058653069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (30069601, 1)]) (.cons p2 (.cons p67 (.cons p30069601 .nil))) (by decide +kernel)
private theorem row22441 : Covered 22441 22442 :=
  one (certified_pair (j:=22441) (d:=171) p8058652727 p8058653069 (by decide +kernel))
private theorem p805937107 : Nat.Prime 805937107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (47, 1), (191, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p191 (.cons p1151 .nil)))))) (by decide +kernel)
private theorem p8059371071 : Nat.Prime 8059371071 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (805937107, 1)]) (.cons p2 (.cons p5 (.cons p805937107 .nil))) (by decide +kernel)
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p44887 : Nat.Prime 44887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7481, 1)]) (.cons p2 (.cons p3 (.cons p7481 .nil))) (by decide +kernel)
private theorem p8059371077 : Nat.Prime 8059371077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (44887, 2)]) (.cons p2 (.cons p44887 .nil)) (by decide +kernel)
private theorem row22442 : Covered 22442 22443 :=
  one (certified_pair (j:=22442) (d:=3) p8059371071 p8059371077 (by decide +kernel))
private theorem p17117 : Nat.Prime 17117 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (389, 1)]) (.cons p2 (.cons p11 (.cons p389 .nil))) (by decide +kernel)
private theorem p342341 : Nat.Prime 342341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17117, 1)]) (.cons p2 (.cons p5 (.cons p17117 .nil))) (by decide +kernel)
private theorem p684683 : Nat.Prime 684683 :=
  certified_prime (a:=2) (f:=[(2, 1), (342341, 1)]) (.cons p2 (.cons p342341 .nil)) (by decide +kernel)
private theorem p8060088277 : Nat.Prime 8060088277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (109, 1), (684683, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p684683 .nil)))) (by decide +kernel)
private theorem p2135689 : Nat.Prime 2135689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (53, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 (.cons p73 .nil))))) (by decide +kernel)
private theorem p8060090287 : Nat.Prime 8060090287 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (37, 1), (2135689, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p2135689 .nil))))) (by decide +kernel)
private theorem row22443 : Covered 22443 22444 :=
  one (certified_pair (j:=22443) (d:=1005) p8060088277 p8060090287 (by decide +kernel))
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p16987 : Nat.Prime 16987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p149 .nil)))) (by decide +kernel)
private theorem p167933483 : Nat.Prime 167933483 :=
  certified_prime (a:=2) (f:=[(2, 1), (4943, 1), (16987, 1)]) (.cons p2 (.cons p4943 (.cons p16987 .nil))) (by decide +kernel)
private theorem p335866967 : Nat.Prime 335866967 :=
  certified_prime (a:=5) (f:=[(2, 1), (167933483, 1)]) (.cons p2 (.cons p167933483 .nil)) (by decide +kernel)
private theorem p2015201803 : Nat.Prime 2015201803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (335866967, 1)]) (.cons p2 (.cons p3 (.cons p335866967 .nil))) (by decide +kernel)
private theorem p8060807213 : Nat.Prime 8060807213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2015201803, 1)]) (.cons p2 (.cons p2015201803 .nil)) (by decide +kernel)
private theorem p10334369 : Nat.Prime 10334369 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 2), (17, 1), (157, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p157 .nil)))) (by decide +kernel)
private theorem p806080783 : Nat.Prime 806080783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (10334369, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p10334369 .nil)))) (by decide +kernel)
private theorem p8060807831 : Nat.Prime 8060807831 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 1), (806080783, 1)]) (.cons p2 (.cons p5 (.cons p806080783 .nil))) (by decide +kernel)
private theorem row22444 : Covered 22444 22445 :=
  one (certified_pair (j:=22444) (d:=309) p8060807213 p8060807831 (by decide +kernel))
private theorem p288241 : Nat.Prime 288241 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p21906317 : Nat.Prime 21906317 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (288241, 1)]) (.cons p2 (.cons p19 (.cons p288241 .nil))) (by decide +kernel)
private theorem p8061524657 : Nat.Prime 8061524657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (23, 1), (21906317, 1)]) (.cons p2 (.cons p23 (.cons p21906317 .nil))) (by decide +kernel)
private theorem p11887 : Nat.Prime 11887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 .nil)))) (by decide +kernel)
private theorem p6347659 : Nat.Prime 6347659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (11887, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p11887 .nil)))) (by decide +kernel)
private theorem p8061526931 : Nat.Prime 8061526931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (6347659, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p6347659 .nil)))) (by decide +kernel)
private theorem row22445 : Covered 22445 22446 :=
  one (certified_pair (j:=22445) (d:=1137) p8061524657 p8061526931 (by decide +kernel))
private theorem p17519 : Nat.Prime 17519 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (461, 1)]) (.cons p2 (.cons p19 (.cons p461 .nil))) (by decide +kernel)
private theorem p103362101 : Nat.Prime 103362101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (59, 1), (17519, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p17519 .nil)))) (by decide +kernel)
private theorem p8062243879 : Nat.Prime 8062243879 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (103362101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103362101 .nil)))) (by decide +kernel)
private theorem p53233 : Nat.Prime 53233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p8062244317 : Nat.Prime 8062244317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (601, 1), (53233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p601 (.cons p53233 .nil))))) (by decide +kernel)
private theorem row22446 : Covered 22446 22447 :=
  one (certified_pair (j:=22446) (d:=219) p8062243879 p8062244317 (by decide +kernel))
private theorem p82141 : Nat.Prime 82141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (37, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4928461 : Nat.Prime 4928461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (82141, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p82141 .nil)))) (by decide +kernel)
private theorem p8062962197 : Nat.Prime 8062962197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (409, 1), (4928461, 1)]) (.cons p2 (.cons p409 (.cons p4928461 .nil))) (by decide +kernel)
private theorem p8062962671 : Nat.Prime 8062962671 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (37, 1), (233, 1), (431, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p37 (.cons p233 (.cons p431 .nil))))))) (by decide +kernel)
private theorem row22447 : Covered 22447 22448 :=
  one (certified_pair (j:=22447) (d:=237) p8062962197 p8062962671 (by decide +kernel))
private theorem p251990021 : Nat.Prime 251990021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1033, 1), (12197, 1)]) (.cons p2 (.cons p5 (.cons p1033 (.cons p12197 .nil)))) (by decide +kernel)
private theorem p8063680673 : Nat.Prime 8063680673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (251990021, 1)]) (.cons p2 (.cons p251990021 .nil)) (by decide +kernel)
private theorem p38671 : Nat.Prime 38671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p2010893 : Nat.Prime 2010893 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (38671, 1)]) (.cons p2 (.cons p13 (.cons p38671 .nil))) (by decide +kernel)
private theorem p8063680931 : Nat.Prime 8063680931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (401, 1), (2010893, 1)]) (.cons p2 (.cons p5 (.cons p401 (.cons p2010893 .nil)))) (by decide +kernel)
private theorem row22448 : Covered 22448 22449 :=
  one (certified_pair (j:=22448) (d:=129) p8063680673 p8063680931 (by decide +kernel))
private theorem p9241 : Nat.Prime 9241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p8064398917 : Nat.Prime 8064398917 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (3463, 1), (9241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3463 (.cons p9241 .nil))))) (by decide +kernel)
private theorem p47711 : Nat.Prime 47711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p367 .nil)))) (by decide +kernel)
private theorem p8064399487 : Nat.Prime 8064399487 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (197, 1), (47711, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p197 (.cons p47711 .nil)))))) (by decide +kernel)
private theorem row22449 : Covered 22449 22450 :=
  one (certified_pair (j:=22449) (d:=285) p8064398917 p8064399487 (by decide +kernel))
private theorem p64901 : Nat.Prime 64901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p8065117469 : Nat.Prime 8065117469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (47, 1), (661, 1), (64901, 1)]) (.cons p2 (.cons p47 (.cons p661 (.cons p64901 .nil)))) (by decide +kernel)
private theorem p10987 : Nat.Prime 10987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p1831 .nil))) (by decide +kernel)
private theorem p13953491 : Nat.Prime 13953491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (10987, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p10987 .nil)))) (by decide +kernel)
private theorem p8065117799 : Nat.Prime 8065117799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 2), (13953491, 1)]) (.cons p2 (.cons p17 (.cons p13953491 .nil))) (by decide +kernel)
private theorem row22450 : Covered 22450 22451 :=
  one (certified_pair (j:=22450) (d:=165) p8065117469 p8065117799 (by decide +kernel))
private theorem p10870399 : Nat.Prime 10870399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (11, 2), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p8065836059 : Nat.Prime 8065836059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (10870399, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p10870399 .nil)))) (by decide +kernel)
private theorem p47947 : Nat.Prime 47947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p131 .nil)))) (by decide +kernel)
private theorem p1008229517 : Nat.Prime 1008229517 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (751, 1), (47947, 1)]) (.cons p2 (.cons p7 (.cons p751 (.cons p47947 .nil)))) (by decide +kernel)
private theorem p8065836137 : Nat.Prime 8065836137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1008229517, 1)]) (.cons p2 (.cons p1008229517 .nil)) (by decide +kernel)
private theorem row22451 : Covered 22451 22452 :=
  one (certified_pair (j:=22451) (d:=39) p8065836059 p8065836137 (by decide +kernel))
private theorem p141073 : Nat.Prime 141073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (2939, 1)]) (.cons p2 (.cons p3 (.cons p2939 .nil))) (by decide +kernel)
private theorem p8066554141 : Nat.Prime 8066554141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (953, 1), (141073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p953 (.cons p141073 .nil))))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p8066555047 : Nat.Prime 8066555047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (17, 1), (193, 1), (4139, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p193 (.cons p4139 .nil)))))) (by decide +kernel)
private theorem row22452 : Covered 22452 22453 :=
  one (certified_pair (j:=22452) (d:=453) p8066554141 p8066555047 (by decide +kernel))
private theorem p76831 : Nat.Prime 76831 :=
  certified_prime (a:=29) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p197 .nil))))) (by decide +kernel)
private theorem p460987 : Nat.Prime 460987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (76831, 1)]) (.cons p2 (.cons p3 (.cons p76831 .nil))) (by decide +kernel)
private theorem p8067272501 : Nat.Prime 8067272501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 4), (7, 1), (460987, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p460987 .nil)))) (by decide +kernel)
private theorem p256609 : Nat.Prime 256609 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 6), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8067273743 : Nat.Prime 8067273743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (1429, 1), (256609, 1)]) (.cons p2 (.cons p11 (.cons p1429 (.cons p256609 .nil)))) (by decide +kernel)
private theorem row22453 : Covered 22453 22454 :=
  one (certified_pair (j:=22453) (d:=621) p8067272501 p8067273743 (by decide +kernel))
private theorem p18803 : Nat.Prime 18803 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p8067991241 : Nat.Prime 8067991241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (631, 1), (18803, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p631 (.cons p18803 .nil))))) (by decide +kernel)
private theorem p16253 : Nat.Prime 16253 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (239, 1)]) (.cons p2 (.cons p17 (.cons p239 .nil))) (by decide +kernel)
private theorem p2763011 : Nat.Prime 2763011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (16253, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p16253 .nil)))) (by decide +kernel)
private theorem p4033996061 : Nat.Prime 4033996061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (2763011, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p2763011 .nil)))) (by decide +kernel)
private theorem p8067992123 : Nat.Prime 8067992123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4033996061, 1)]) (.cons p2 (.cons p4033996061 .nil)) (by decide +kernel)
private theorem row22454 : Covered 22454 22455 :=
  one (certified_pair (j:=22454) (d:=441) p8067991241 p8067992123 (by decide +kernel))
private theorem p99761 : Nat.Prime 99761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p199523 : Nat.Prime 199523 :=
  certified_prime (a:=2) (f:=[(2, 1), (99761, 1)]) (.cons p2 (.cons p99761 .nil)) (by decide +kernel)
private theorem p8068710121 : Nat.Prime 8068710121 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (337, 1), (199523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 (.cons p199523 .nil))))) (by decide +kernel)
private theorem p8068710427 : Nat.Prime 8068710427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (29, 3), (7877, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p7877 .nil))))) (by decide +kernel)
private theorem row22455 : Covered 22455 22456 :=
  one (certified_pair (j:=22455) (d:=153) p8068710121 p8068710427 (by decide +kernel))
private theorem p8069428823 : Nat.Prime 8069428823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (53, 1), (83, 1), (10079, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p53 (.cons p83 (.cons p10079 .nil)))))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p8069428973 : Nat.Prime 8069428973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (1579, 1), (6113, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1579 (.cons p6113 .nil))))) (by decide +kernel)
private theorem row22456 : Covered 22456 22457 :=
  one (certified_pair (j:=22456) (d:=75) p8069428823 p8069428973 (by decide +kernel))
private theorem p2017536847 : Nat.Prime 2017536847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (211, 1), (7211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p211 (.cons p7211 .nil)))))) (by decide +kernel)
private theorem p8070147389 : Nat.Prime 8070147389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2017536847, 1)]) (.cons p2 (.cons p2017536847 .nil)) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p4035073859 : Nat.Prime 4035073859 :=
  certified_prime (a:=2) (f:=[(2, 1), (397, 1), (1489, 1), (3413, 1)]) (.cons p2 (.cons p397 (.cons p1489 (.cons p3413 .nil)))) (by decide +kernel)
private theorem p8070147719 : Nat.Prime 8070147719 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (4035073859, 1)]) (.cons p2 (.cons p4035073859 .nil)) (by decide +kernel)
private theorem row22457 : Covered 22457 22458 :=
  one (certified_pair (j:=22457) (d:=165) p8070147389 p8070147719 (by decide +kernel))
private theorem p2176609 : Nat.Prime 2176609 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (41, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p79 .nil))))) (by decide +kernel)
private theorem p8070866173 : Nat.Prime 8070866173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (103, 1), (2176609, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p2176609 .nil)))) (by decide +kernel)
private theorem p20694529 : Nat.Prime 20694529 :=
  certified_prime (a:=19) (f:=[(2, 9), (3, 4), (499, 1)]) (.cons p2 (.cons p3 (.cons p499 .nil))) (by decide +kernel)
private theorem p8070866311 : Nat.Prime 8070866311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (20694529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p20694529 .nil))))) (by decide +kernel)
private theorem row22458 : Covered 22458 22459 :=
  one (certified_pair (j:=22458) (d:=69) p8070866173 p8070866311 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p504474059 : Nat.Prime 504474059 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (607, 1), (1021, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p607 (.cons p1021 .nil))))) (by decide +kernel)
private theorem p4035792473 : Nat.Prime 4035792473 :=
  certified_prime (a:=3) (f:=[(2, 3), (504474059, 1)]) (.cons p2 (.cons p504474059 .nil)) (by decide +kernel)
private theorem p8071584947 : Nat.Prime 8071584947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4035792473, 1)]) (.cons p2 (.cons p4035792473 .nil)) (by decide +kernel)
private theorem p8071584977 : Nat.Prime 8071584977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 2), (13, 1), (709, 1), (1117, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p709 (.cons p1117 .nil))))) (by decide +kernel)
private theorem row22459 : Covered 22459 22460 :=
  one (certified_pair (j:=22459) (d:=15) p8071584947 p8071584977 (by decide +kernel))
private theorem p9833 : Nat.Prime 9833 :=
  certified_prime (a:=3) (f:=[(2, 3), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p6841 : Nat.Prime 6841 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p41047 : Nat.Prime 41047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (6841, 1)]) (.cons p2 (.cons p3 (.cons p6841 .nil))) (by decide +kernel)
private theorem p8072303021 : Nat.Prime 8072303021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (9833, 1), (41047, 1)]) (.cons p2 (.cons p5 (.cons p9833 (.cons p41047 .nil)))) (by decide +kernel)
private theorem p15241 : Nat.Prime 15241 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p39961903 : Nat.Prime 39961903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (23, 1), (15241, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p15241 .nil))))) (by decide +kernel)
private theorem p8072304407 : Nat.Prime 8072304407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (101, 1), (39961903, 1)]) (.cons p2 (.cons p101 (.cons p39961903 .nil))) (by decide +kernel)
private theorem row22460 : Covered 22460 22461 :=
  one (certified_pair (j:=22460) (d:=693) p8072303021 p8072304407 (by decide +kernel))
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p11423 : Nat.Prime 11423 :=
  certified_prime (a:=5) (f:=[(2, 1), (5711, 1)]) (.cons p2 (.cons p5711 .nil)) (by decide +kernel)
private theorem p8073022483 : Nat.Prime 8073022483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (71, 1), (79, 1), (11423, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p79 (.cons p11423 .nil)))))) (by decide +kernel)
private theorem p168187969 : Nat.Prime 168187969 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 3), (13, 1), (7487, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p7487 .nil)))) (by decide +kernel)
private theorem p8073022513 : Nat.Prime 8073022513 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (168187969, 1)]) (.cons p2 (.cons p3 (.cons p168187969 .nil))) (by decide +kernel)
private theorem row22461 : Covered 22461 22462 :=
  one (certified_pair (j:=22461) (d:=15) p8073022483 p8073022513 (by decide +kernel))
private theorem p468967 : Nat.Prime 468967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p1875869 : Nat.Prime 1875869 :=
  certified_prime (a:=2) (f:=[(2, 2), (468967, 1)]) (.cons p2 (.cons p468967 .nil)) (by decide +kernel)
private theorem p8073740177 : Nat.Prime 8073740177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (269, 1), (1875869, 1)]) (.cons p2 (.cons p269 (.cons p1875869 .nil))) (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p57649 : Nat.Prime 57649 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p8073742451 : Nat.Prime 8073742451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (2801, 1), (57649, 1)]) (.cons p2 (.cons p5 (.cons p2801 (.cons p57649 .nil)))) (by decide +kernel)
private theorem row22462 : Covered 22462 22463 :=
  one (certified_pair (j:=22462) (d:=1137) p8073740177 p8073742451 (by decide +kernel))
private theorem p169489 : Nat.Prime 169489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 .nil)))) (by decide +kernel)
private theorem p2033869 : Nat.Prime 2033869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (169489, 1)]) (.cons p2 (.cons p3 (.cons p169489 .nil))) (by decide +kernel)
private theorem p8074459931 : Nat.Prime 8074459931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (397, 1), (2033869, 1)]) (.cons p2 (.cons p5 (.cons p397 (.cons p2033869 .nil)))) (by decide +kernel)
private theorem p2247901 : Nat.Prime 2247901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (59, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p127 .nil))))) (by decide +kernel)
private theorem p8074460393 : Nat.Prime 8074460393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (449, 1), (2247901, 1)]) (.cons p2 (.cons p449 (.cons p2247901 .nil))) (by decide +kernel)
private theorem row22463 : Covered 22463 22464 :=
  one (certified_pair (j:=22463) (d:=231) p8074459931 p8074460393 (by decide +kernel))
private theorem p30677 : Nat.Prime 30677 :=
  certified_prime (a:=2) (f:=[(2, 2), (7669, 1)]) (.cons p2 (.cons p7669 .nil)) (by decide +kernel)
private theorem p736249 : Nat.Prime 736249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (30677, 1)]) (.cons p2 (.cons p3 (.cons p30677 .nil))) (by decide +kernel)
private theorem p8075179033 : Nat.Prime 8075179033 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (457, 1), (736249, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p736249 .nil)))) (by decide +kernel)
private theorem p10429 : Nat.Prime 10429 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1856363 : Nat.Prime 1856363 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (10429, 1)]) (.cons p2 (.cons p89 (.cons p10429 .nil))) (by decide +kernel)
private theorem p8075179051 : Nat.Prime 8075179051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (29, 1), (1856363, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p1856363 .nil))))) (by decide +kernel)
private theorem row22464 : Covered 22464 22465 :=
  one (certified_pair (j:=22464) (d:=9) p8075179033 p8075179051 (by decide +kernel))
private theorem p201897433 : Nat.Prime 201897433 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (11, 1), (227, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p227 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p8075897321 : Nat.Prime 8075897321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (201897433, 1)]) (.cons p2 (.cons p5 (.cons p201897433 .nil))) (by decide +kernel)
private theorem p74413 : Nat.Prime 74413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1785913 : Nat.Prime 1785913 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (74413, 1)]) (.cons p2 (.cons p3 (.cons p74413 .nil))) (by decide +kernel)
private theorem p8075898587 : Nat.Prime 8075898587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (19, 1), (1785913, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p1785913 .nil))))) (by decide +kernel)
private theorem row22465 : Covered 22465 22466 :=
  one (certified_pair (j:=22465) (d:=633) p8075897321 p8075898587 (by decide +kernel))
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p211297 : Nat.Prime 211297 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (31, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p71 .nil)))) (by decide +kernel)
private theorem p8076616529 : Nat.Prime 8076616529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (2389, 1), (211297, 1)]) (.cons p2 (.cons p2389 (.cons p211297 .nil))) (by decide +kernel)
private theorem p24793 : Nat.Prime 24793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p162881 : Nat.Prime 162881 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p509 .nil))) (by decide +kernel)
private theorem p8076617267 : Nat.Prime 8076617267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (24793, 1), (162881, 1)]) (.cons p2 (.cons p24793 (.cons p162881 .nil))) (by decide +kernel)
private theorem row22466 : Covered 22466 22467 :=
  one (certified_pair (j:=22466) (d:=369) p8076616529 p8076617267 (by decide +kernel))
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p8077335619 : Nat.Prime 8077335619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (61, 1), (317, 1), (6329, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 (.cons p317 (.cons p6329 .nil)))))) (by decide +kernel)
private theorem p120889 : Nat.Prime 120889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p483557 : Nat.Prime 483557 :=
  certified_prime (a:=2) (f:=[(2, 2), (120889, 1)]) (.cons p2 (.cons p120889 .nil)) (by decide +kernel)
private theorem p8077336129 : Nat.Prime 8077336129 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 6), (3, 2), (29, 1), (483557, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p483557 .nil)))) (by decide +kernel)
private theorem row22467 : Covered 22467 22468 :=
  one (certified_pair (j:=22467) (d:=255) p8077335619 p8077336129 (by decide +kernel))
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p2019513679 : Nat.Prime 2019513679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (1301, 1), (2843, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1301 (.cons p2843 .nil)))))) (by decide +kernel)
private theorem p8078054717 : Nat.Prime 8078054717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2019513679, 1)]) (.cons p2 (.cons p2019513679 .nil)) (by decide +kernel)
private theorem p19697 : Nat.Prime 19697 :=
  certified_prime (a:=3) (f:=[(2, 4), (1231, 1)]) (.cons p2 (.cons p1231 .nil)) (by decide +kernel)
private theorem p41639459 : Nat.Prime 41639459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (151, 1), (19697, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p19697 .nil)))) (by decide +kernel)
private theorem p8078055047 : Nat.Prime 8078055047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (97, 1), (41639459, 1)]) (.cons p2 (.cons p97 (.cons p41639459 .nil))) (by decide +kernel)
private theorem row22468 : Covered 22468 22469 :=
  one (certified_pair (j:=22468) (d:=165) p8078054717 p8078055047 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p4797371 : Nat.Prime 4797371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (593, 1), (809, 1)]) (.cons p2 (.cons p5 (.cons p593 (.cons p809 .nil)))) (by decide +kernel)
private theorem p9594743 : Nat.Prime 9594743 :=
  certified_prime (a:=5) (f:=[(2, 1), (4797371, 1)]) (.cons p2 (.cons p4797371 .nil)) (by decide +kernel)
private theorem p8078773607 : Nat.Prime 8078773607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (421, 1), (9594743, 1)]) (.cons p2 (.cons p421 (.cons p9594743 .nil))) (by decide +kernel)
private theorem p8078774237 : Nat.Prime 8078774237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (19, 2), (607, 1), (709, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p607 (.cons p709 .nil))))) (by decide +kernel)
private theorem row22469 : Covered 22469 22470 :=
  one (certified_pair (j:=22469) (d:=315) p8078773607 p8078774237 (by decide +kernel))
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p8079492931 : Nat.Prime 8079492931 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (19, 1), (223, 1), (3739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p223 (.cons p3739 .nil))))))) (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p8079493057 : Nat.Prime 8079493057 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 6), (3, 1), (79, 1), (173, 1), (3079, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p173 (.cons p3079 .nil))))) (by decide +kernel)
private theorem row22470 : Covered 22470 22471 :=
  one (certified_pair (j:=22470) (d:=63) p8079492931 p8079493057 (by decide +kernel))
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p6529 : Nat.Prime 6529 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p8080212053 : Nat.Prime 8080212053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (2557, 1), (6529, 1)]) (.cons p2 (.cons p11 (.cons p2557 (.cons p6529 .nil)))) (by decide +kernel)
private theorem p403607 : Nat.Prime 403607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (127, 1), (227, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p227 .nil)))) (by decide +kernel)
private theorem p4040106071 : Nat.Prime 4040106071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (13, 1), (403607, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p403607 .nil)))))) (by decide +kernel)
private theorem p8080212143 : Nat.Prime 8080212143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4040106071, 1)]) (.cons p2 (.cons p4040106071 .nil)) (by decide +kernel)
private theorem row22471 : Covered 22471 22472 :=
  one (certified_pair (j:=22471) (d:=45) p8080212053 p8080212143 (by decide +kernel))
private theorem p7063751 : Nat.Prime 7063751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 4), (5651, 1)]) (.cons p2 (.cons p5 (.cons p5651 .nil))) (by decide +kernel)
private theorem p183657527 : Nat.Prime 183657527 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (7063751, 1)]) (.cons p2 (.cons p13 (.cons p7063751 .nil))) (by decide +kernel)
private theorem p8080931189 : Nat.Prime 8080931189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (183657527, 1)]) (.cons p2 (.cons p11 (.cons p183657527 .nil))) (by decide +kernel)
private theorem p41669 : Nat.Prime 41669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (947, 1)]) (.cons p2 (.cons p11 (.cons p947 .nil))) (by decide +kernel)
private theorem p83339 : Nat.Prime 83339 :=
  certified_prime (a:=2) (f:=[(2, 1), (41669, 1)]) (.cons p2 (.cons p41669 .nil)) (by decide +kernel)
private theorem p166679 : Nat.Prime 166679 :=
  certified_prime (a:=7) (f:=[(2, 1), (83339, 1)]) (.cons p2 (.cons p83339 .nil)) (by decide +kernel)
private theorem p8080931279 : Nat.Prime 8080931279 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (3463, 1), (166679, 1)]) (.cons p2 (.cons p7 (.cons p3463 (.cons p166679 .nil)))) (by decide +kernel)
private theorem row22472 : Covered 22472 22473 :=
  one (certified_pair (j:=22472) (d:=45) p8080931189 p8080931279 (by decide +kernel))
private theorem p33673543 : Nat.Prime 33673543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (107, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p107 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p1346941721 : Nat.Prime 1346941721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (33673543, 1)]) (.cons p2 (.cons p5 (.cons p33673543 .nil))) (by decide +kernel)
private theorem p8081650327 : Nat.Prime 8081650327 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1346941721, 1)]) (.cons p2 (.cons p3 (.cons p1346941721 .nil))) (by decide +kernel)
private theorem p74830097 : Nat.Prime 74830097 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (227, 1), (1873, 1)]) (.cons p2 (.cons p11 (.cons p227 (.cons p1873 .nil)))) (by decide +kernel)
private theorem p8081650477 : Nat.Prime 8081650477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (74830097, 1)]) (.cons p2 (.cons p3 (.cons p74830097 .nil))) (by decide +kernel)
private theorem row22473 : Covered 22473 22474 :=
  one (certified_pair (j:=22473) (d:=75) p8081650327 p8081650477 (by decide +kernel))
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p8082368597 : Nat.Prime 8082368597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (227, 1), (2269, 1), (3923, 1)]) (.cons p2 (.cons p227 (.cons p2269 (.cons p3923 .nil)))) (by decide +kernel)
private theorem p4041185303 : Nat.Prime 4041185303 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (47, 1), (601, 1), (929, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p47 (.cons p601 (.cons p929 .nil)))))) (by decide +kernel)
private theorem p8082370607 : Nat.Prime 8082370607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4041185303, 1)]) (.cons p2 (.cons p4041185303 .nil)) (by decide +kernel)
private theorem row22474 : Covered 22474 22475 :=
  one (certified_pair (j:=22474) (d:=1005) p8082368597 p8082370607 (by decide +kernel))
private theorem p428039 : Nat.Prime 428039 :=
  certified_prime (a:=19) (f:=[(2, 1), (13, 1), (101, 1), (163, 1)]) (.cons p2 (.cons p13 (.cons p101 (.cons p163 .nil)))) (by decide +kernel)
private theorem p8083088477 : Nat.Prime 8083088477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (4721, 1), (428039, 1)]) (.cons p2 (.cons p4721 (.cons p428039 .nil))) (by decide +kernel)
private theorem p30091 : Nat.Prime 30091 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p59 .nil))))) (by decide +kernel)
private theorem p180547 : Nat.Prime 180547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (30091, 1)]) (.cons p2 (.cons p3 (.cons p30091 .nil))) (by decide +kernel)
private theorem p8083089191 : Nat.Prime 8083089191 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 2), (37, 1), (180547, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p180547 .nil))))) (by decide +kernel)
private theorem row22475 : Covered 22475 22476 :=
  one (certified_pair (j:=22475) (d:=357) p8083088477 p8083089191 (by decide +kernel))
private theorem p59473 : Nat.Prime 59473 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p8083808053 : Nat.Prime 8083808053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (241, 1), (59473, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p241 (.cons p59473 .nil))))) (by decide +kernel)
private theorem p79253021 : Nat.Prime 79253021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (53, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p53 (.cons p971 .nil)))))) (by decide +kernel)
private theorem p8083808143 : Nat.Prime 8083808143 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (79253021, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79253021 .nil)))) (by decide +kernel)
private theorem row22476 : Covered 22476 22477 :=
  one (certified_pair (j:=22476) (d:=45) p8083808053 p8083808143 (by decide +kernel))
private theorem p5290921 : Nat.Prime 5290921 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 4), (5, 1), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p71 .nil))))) (by decide +kernel)
private theorem p8084527289 : Nat.Prime 8084527289 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (191, 1), (5290921, 1)]) (.cons p2 (.cons p191 (.cons p5290921 .nil))) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p949111 : Nat.Prime 949111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (1861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1861 .nil))))) (by decide +kernel)
private theorem p8084527499 : Nat.Prime 8084527499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4259, 1), (949111, 1)]) (.cons p2 (.cons p4259 (.cons p949111 .nil))) (by decide +kernel)
private theorem row22477 : Covered 22477 22478 :=
  one (certified_pair (j:=22477) (d:=105) p8084527289 p8084527499 (by decide +kernel))
private theorem p4042623353 : Nat.Prime 4042623353 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1), (349, 1), (8089, 1)]) (.cons p2 (.cons p179 (.cons p349 (.cons p8089 .nil)))) (by decide +kernel)
private theorem p8085246707 : Nat.Prime 8085246707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4042623353, 1)]) (.cons p2 (.cons p4042623353 .nil)) (by decide +kernel)
private theorem p72189703 : Nat.Prime 72189703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 2), (19, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p1249 .nil))))) (by decide +kernel)
private theorem p8085246737 : Nat.Prime 8085246737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (72189703, 1)]) (.cons p2 (.cons p7 (.cons p72189703 .nil))) (by decide +kernel)
private theorem row22478 : Covered 22478 22479 :=
  one (certified_pair (j:=22478) (d:=15) p8085246707 p8085246737 (by decide +kernel))
private theorem p8085965053 : Nat.Prime 8085965053 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (37, 1), (79, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p37 (.cons p79 (.cons p1103 .nil))))))) (by decide +kernel)
private theorem p8085967111 : Nat.Prime 8085967111 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (41, 1), (59, 1), (2857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 (.cons p59 (.cons p2857 .nil))))))) (by decide +kernel)
private theorem row22479 : Covered 22479 22480 :=
  one (certified_pair (j:=22479) (d:=1029) p8085965053 p8085967111 (by decide +kernel))
private theorem p144405097 : Nat.Prime 144405097 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (59, 1), (73, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p73 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p577620389 : Nat.Prime 577620389 :=
  certified_prime (a:=2) (f:=[(2, 2), (144405097, 1)]) (.cons p2 (.cons p144405097 .nil)) (by decide +kernel)
private theorem p8086685447 : Nat.Prime 8086685447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (577620389, 1)]) (.cons p2 (.cons p7 (.cons p577620389 .nil))) (by decide +kernel)
private theorem p151153 : Nat.Prime 151153 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p67 .nil)))) (by decide +kernel)
private theorem p8086685501 : Nat.Prime 8086685501 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 3), (107, 1), (151153, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p151153 .nil)))) (by decide +kernel)
private theorem row22480 : Covered 22480 22481 :=
  one (certified_pair (j:=22480) (d:=27) p8086685447 p8086685501 (by decide +kernel))
private theorem p1858319 : Nat.Prime 1858319 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 2), (1097, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1097 .nil)))) (by decide +kernel)
private theorem p8087404289 : Nat.Prime 8087404289 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (17, 1), (1858319, 1)]) (.cons p2 (.cons p17 (.cons p1858319 .nil))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p287849 : Nat.Prime 287849 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (3271, 1)]) (.cons p2 (.cons p11 (.cons p3271 .nil))) (by decide +kernel)
private theorem p4043702753 : Nat.Prime 4043702753 :=
  certified_prime (a:=3) (f:=[(2, 5), (439, 1), (287849, 1)]) (.cons p2 (.cons p439 (.cons p287849 .nil))) (by decide +kernel)
private theorem p8087405507 : Nat.Prime 8087405507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4043702753, 1)]) (.cons p2 (.cons p4043702753 .nil)) (by decide +kernel)
private theorem row22481 : Covered 22481 22482 :=
  one (certified_pair (j:=22481) (d:=609) p8087404289 p8087405507 (by decide +kernel))
private theorem p8088123409 : Nat.Prime 8088123409 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 1), (197, 1), (233, 1), (3671, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p233 (.cons p3671 .nil))))) (by decide +kernel)
private theorem p2008973 : Nat.Prime 2008973 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1), (457, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p457 .nil)))) (by decide +kernel)
private theorem p8088125299 : Nat.Prime 8088125299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (61, 1), (2008973, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 (.cons p2008973 .nil))))) (by decide +kernel)
private theorem row22482 : Covered 22482 22483 :=
  one (certified_pair (j:=22482) (d:=945) p8088123409 p8088125299 (by decide +kernel))
private theorem p4044421613 : Nat.Prime 4044421613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 2), (1063, 1), (1123, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1063 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p8088843227 : Nat.Prime 8088843227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4044421613, 1)]) (.cons p2 (.cons p4044421613 .nil)) (by decide +kernel)
private theorem p13131241 : Nat.Prime 13131241 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (73, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p1499 .nil))))) (by decide +kernel)
private theorem p8088844457 : Nat.Prime 8088844457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13131241, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13131241 .nil)))) (by decide +kernel)
private theorem row22483 : Covered 22483 22484 :=
  one (certified_pair (j:=22483) (d:=615) p8088843227 p8088844457 (by decide +kernel))
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p29131 : Nat.Prime 29131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p971 .nil)))) (by decide +kernel)
private theorem p8089562177 : Nat.Prime 8089562177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (4339, 1), (29131, 1)]) (.cons p2 (.cons p4339 (.cons p29131 .nil))) (by decide +kernel)
private theorem p4855681 : Nat.Prime 4855681 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 3), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p8089564547 : Nat.Prime 8089564547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (17, 1), (4855681, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p4855681 .nil)))) (by decide +kernel)
private theorem row22484 : Covered 22484 22485 :=
  one (certified_pair (j:=22484) (d:=1185) p8089562177 p8089564547 (by decide +kernel))
private theorem p1268467 : Nat.Prime 1268467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (1297, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1297 .nil)))) (by decide +kernel)
private theorem p8090282527 : Nat.Prime 8090282527 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1063, 1), (1268467, 1)]) (.cons p2 (.cons p3 (.cons p1063 (.cons p1268467 .nil)))) (by decide +kernel)
private theorem p2451601 : Nat.Prime 2451601 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (5, 2), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p8090283301 : Nat.Prime 8090283301 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (2451601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2451601 .nil))))) (by decide +kernel)
private theorem row22485 : Covered 22485 22486 :=
  one (certified_pair (j:=22485) (d:=387) p8090282527 p8090283301 (by decide +kernel))
private theorem p60761 : Nat.Prime 60761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p121523 : Nat.Prime 121523 :=
  certified_prime (a:=2) (f:=[(2, 1), (60761, 1)]) (.cons p2 (.cons p60761 .nil)) (by decide +kernel)
private theorem p4045500671 : Nat.Prime 4045500671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3329, 1), (121523, 1)]) (.cons p2 (.cons p5 (.cons p3329 (.cons p121523 .nil)))) (by decide +kernel)
private theorem p8091001343 : Nat.Prime 8091001343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4045500671, 1)]) (.cons p2 (.cons p4045500671 .nil)) (by decide +kernel)
private theorem p115771 : Nat.Prime 115771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p227 .nil))))) (by decide +kernel)
private theorem p2022750913 : Nat.Prime 2022750913 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (13, 1), (115771, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p115771 .nil))))) (by decide +kernel)
private theorem p8091003653 : Nat.Prime 8091003653 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2022750913, 1)]) (.cons p2 (.cons p2022750913 .nil)) (by decide +kernel)
private theorem row22486 : Covered 22486 22487 :=
  one (certified_pair (j:=22486) (d:=1155) p8091001343 p8091003653 (by decide +kernel))
private theorem p95419 : Nat.Prime 95419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8091722039 : Nat.Prime 8091722039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (109, 1), (389, 1), (95419, 1)]) (.cons p2 (.cons p109 (.cons p389 (.cons p95419 .nil)))) (by decide +kernel)
private theorem p64033 : Nat.Prime 64033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p183902777 : Nat.Prime 183902777 :=
  certified_prime (a:=3) (f:=[(2, 3), (359, 1), (64033, 1)]) (.cons p2 (.cons p359 (.cons p64033 .nil))) (by decide +kernel)
private theorem p8091722189 : Nat.Prime 8091722189 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (183902777, 1)]) (.cons p2 (.cons p11 (.cons p183902777 .nil))) (by decide +kernel)
private theorem row22487 : Covered 22487 22488 :=
  one (certified_pair (j:=22487) (d:=75) p8091722039 p8091722189 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p224790037 : Nat.Prime 224790037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3779, 1), (4957, 1)]) (.cons p2 (.cons p3 (.cons p3779 (.cons p4957 .nil)))) (by decide +kernel)
private theorem p8092441333 : Nat.Prime 8092441333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (224790037, 1)]) (.cons p2 (.cons p3 (.cons p224790037 .nil))) (by decide +kernel)
private theorem p8092442191 : Nat.Prime 8092442191 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (43, 1), (101, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p43 (.cons p101 (.cons p467 .nil)))))))) (by decide +kernel)
private theorem row22488 : Covered 22488 22489 :=
  one (certified_pair (j:=22488) (d:=429) p8092441333 p8092442191 (by decide +kernel))
private theorem p169313 : Nat.Prime 169313 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4046580701 : Nat.Prime 4046580701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (239, 1), (169313, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p169313 .nil)))) (by decide +kernel)
private theorem p8093161403 : Nat.Prime 8093161403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4046580701, 1)]) (.cons p2 (.cons p4046580701 .nil)) (by decide +kernel)
private theorem p25621 : Nat.Prime 25621 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 .nil))))) (by decide +kernel)
private theorem p8093161481 : Nat.Prime 8093161481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (149, 1), (25621, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p149 (.cons p25621 .nil))))) (by decide +kernel)
private theorem row22489 : Covered 22489 22490 :=
  one (certified_pair (j:=22489) (d:=39) p8093161403 p8093161481 (by decide +kernel))
private theorem p8093880881 : Nat.Prime 8093880881 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (521, 1), (11423, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p521 (.cons p11423 .nil))))) (by decide +kernel)
private theorem p4046940713 : Nat.Prime 4046940713 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (23, 1), (37, 1), (73, 1), (479, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p37 (.cons p73 (.cons p479 .nil)))))) (by decide +kernel)
private theorem p8093881427 : Nat.Prime 8093881427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4046940713, 1)]) (.cons p2 (.cons p4046940713 .nil)) (by decide +kernel)
private theorem row22490 : Covered 22490 22491 :=
  one (certified_pair (j:=22490) (d:=273) p8093880881 p8093881427 (by decide +kernel))
private theorem p56809 : Nat.Prime 56809 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p8094600793 : Nat.Prime 8094600793 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (1979, 1), (56809, 1)]) (.cons p2 (.cons p3 (.cons p1979 (.cons p56809 .nil)))) (by decide +kernel)
private theorem p58656529 : Nat.Prime 58656529 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (7, 2), (17, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p163 .nil))))) (by decide +kernel)
private theorem p8094601003 : Nat.Prime 8094601003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (58656529, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p58656529 .nil)))) (by decide +kernel)
private theorem row22491 : Covered 22491 22492 :=
  one (certified_pair (j:=22491) (d:=105) p8094600793 p8094601003 (by decide +kernel))
private theorem p289118581 : Nat.Prime 289118581 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (349, 1), (13807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 (.cons p13807 .nil))))) (by decide +kernel)
private theorem p8095320269 : Nat.Prime 8095320269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (289118581, 1)]) (.cons p2 (.cons p7 (.cons p289118581 .nil))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8069 : Nat.Prime 8069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1)]) (.cons p2 (.cons p2017 .nil)) (by decide +kernel)
private theorem p8095321079 : Nat.Prime 8095321079 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (13, 1), (47, 1), (821, 1), (8069, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p821 (.cons p8069 .nil))))) (by decide +kernel)
private theorem row22492 : Covered 22492 22493 :=
  one (certified_pair (j:=22492) (d:=405) p8095320269 p8095321079 (by decide +kernel))
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p15173 : Nat.Prime 15173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3793, 1)]) (.cons p2 (.cons p3793 .nil)) (by decide +kernel)
private theorem p38113 : Nat.Prime 38113 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p8096039687 : Nat.Prime 8096039687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (15173, 1), (38113, 1)]) (.cons p2 (.cons p7 (.cons p15173 (.cons p38113 .nil)))) (by decide +kernel)
private theorem p32027 : Nat.Prime 32027 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (239, 1)]) (.cons p2 (.cons p67 (.cons p239 .nil))) (by decide +kernel)
private theorem p63197 : Nat.Prime 63197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8096041277 : Nat.Prime 8096041277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (32027, 1), (63197, 1)]) (.cons p2 (.cons p32027 (.cons p63197 .nil))) (by decide +kernel)
private theorem row22493 : Covered 22493 22494 :=
  one (certified_pair (j:=22493) (d:=795) p8096039687 p8096041277 (by decide +kernel))
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p38555999 : Nat.Prime 38555999 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 2), (37, 1), (3083, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p3083 .nil)))) (by decide +kernel)
private theorem p8096759791 : Nat.Prime 8096759791 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (38555999, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p38555999 .nil))))) (by decide +kernel)
private theorem p20143 : Nat.Prime 20143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p8096760853 : Nat.Prime 8096760853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1), (43, 1), (20143, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p43 (.cons p20143 .nil)))))) (by decide +kernel)
private theorem row22494 : Covered 22494 22495 :=
  one (certified_pair (j:=22494) (d:=531) p8096759791 p8096760853 (by decide +kernel))
private theorem p8097480029 : Nat.Prime 8097480029 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (139, 1), (661, 1), (2003, 1)]) (.cons p2 (.cons p11 (.cons p139 (.cons p661 (.cons p2003 .nil))))) (by decide +kernel)
private theorem p31469 : Nat.Prime 31469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7867, 1)]) (.cons p2 (.cons p7867 .nil)) (by decide +kernel)
private theorem p62939 : Nat.Prime 62939 :=
  certified_prime (a:=2) (f:=[(2, 1), (31469, 1)]) (.cons p2 (.cons p31469 .nil)) (by decide +kernel)
private theorem p21651017 : Nat.Prime 21651017 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (62939, 1)]) (.cons p2 (.cons p43 (.cons p62939 .nil))) (by decide +kernel)
private theorem p8097480359 : Nat.Prime 8097480359 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (17, 1), (21651017, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p21651017 .nil)))) (by decide +kernel)
private theorem row22495 : Covered 22495 22496 :=
  one (certified_pair (j:=22495) (d:=165) p8097480029 p8097480359 (by decide +kernel))
private theorem p10141 : Nat.Prime 10141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3143711 : Nat.Prime 3143711 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (31, 1), (10141, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p10141 .nil)))) (by decide +kernel)
private theorem p8098199537 : Nat.Prime 8098199537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (23, 1), (3143711, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p3143711 .nil)))) (by decide +kernel)
private theorem p12101 : Nat.Prime 12101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p24203 : Nat.Prime 24203 :=
  certified_prime (a:=2) (f:=[(2, 1), (12101, 1)]) (.cons p2 (.cons p12101 .nil)) (by decide +kernel)
private theorem p48407 : Nat.Prime 48407 :=
  certified_prime (a:=5) (f:=[(2, 1), (24203, 1)]) (.cons p2 (.cons p24203 .nil)) (by decide +kernel)
private theorem p8098200659 : Nat.Prime 8098200659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (233, 1), (359, 1), (48407, 1)]) (.cons p2 (.cons p233 (.cons p359 (.cons p48407 .nil)))) (by decide +kernel)
private theorem row22496 : Covered 22496 22497 :=
  one (certified_pair (j:=22496) (d:=561) p8098199537 p8098200659 (by decide +kernel))
private theorem p14723 : Nat.Prime 14723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (433, 1)]) (.cons p2 (.cons p17 (.cons p433 .nil))) (by decide +kernel)
private theorem p88339 : Nat.Prime 88339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14723, 1)]) (.cons p2 (.cons p3 (.cons p14723 .nil))) (by decide +kernel)
private theorem p33745499 : Nat.Prime 33745499 :=
  certified_prime (a:=2) (f:=[(2, 1), (191, 1), (88339, 1)]) (.cons p2 (.cons p191 (.cons p88339 .nil))) (by decide +kernel)
private theorem p8098919761 : Nat.Prime 8098919761 :=
  certified_prime_with_fuel (fuel:=33) (a:=38) (f:=[(2, 4), (3, 1), (5, 1), (33745499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p33745499 .nil)))) (by decide +kernel)
private theorem p419329 : Nat.Prime 419329 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8098920307 : Nat.Prime 8098920307 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (37, 1), (419329, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p419329 .nil))))) (by decide +kernel)
private theorem row22497 : Covered 22497 22498 :=
  one (certified_pair (j:=22497) (d:=273) p8098919761 p8098920307 (by decide +kernel))
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p8099639627 : Nat.Prime 8099639627 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (41, 2), (47, 1), (3943, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p47 (.cons p3943 .nil))))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p10099 : Nat.Prime 10099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8099640377 : Nat.Prime 8099640377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (3457, 1), (10099, 1)]) (.cons p2 (.cons p29 (.cons p3457 (.cons p10099 .nil)))) (by decide +kernel)
private theorem row22498 : Covered 22498 22499 :=
  one (certified_pair (j:=22498) (d:=375) p8099639627 p8099640377 (by decide +kernel))
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p46301 : Nat.Prime 46301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (463, 1)]) (.cons p2 (.cons p5 (.cons p463 .nil))) (by decide +kernel)
private theorem p8100359951 : Nat.Prime 8100359951 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (3499, 1), (46301, 1)]) (.cons p2 (.cons p5 (.cons p3499 (.cons p46301 .nil)))) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p8100360053 : Nat.Prime 8100360053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (211, 1), (2311, 1), (4153, 1)]) (.cons p2 (.cons p211 (.cons p2311 (.cons p4153 .nil)))) (by decide +kernel)
private theorem row22499 : Covered 22499 22500 :=
  one (certified_pair (j:=22499) (d:=51) p8100359951 p8100360053 (by decide +kernel))
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p8101079629 : Nat.Prime 8101079629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1), (523, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p523 (.cons p1657 .nil)))))) (by decide +kernel)
private theorem p8101080439 : Nat.Prime 8101080439 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 1), (11, 2), (79, 1), (137, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 (.cons p137 (.cons p1031 .nil)))))) (by decide +kernel)
private theorem row22500 : Covered 22500 22501 :=
  one (certified_pair (j:=22500) (d:=405) p8101079629 p8101080439 (by decide +kernel))
private theorem p8101799777 : Nat.Prime 8101799777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (71, 1), (317, 1), (1607, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p317 (.cons p1607 .nil))))) (by decide +kernel)
private theorem p31723 : Nat.Prime 31723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p311 .nil)))) (by decide +kernel)
private theorem p4050900209 : Nat.Prime 4050900209 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (347, 1), (31723, 1)]) (.cons p2 (.cons p23 (.cons p347 (.cons p31723 .nil)))) (by decide +kernel)
private theorem p8101800419 : Nat.Prime 8101800419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4050900209, 1)]) (.cons p2 (.cons p4050900209 .nil)) (by decide +kernel)
private theorem row22501 : Covered 22501 22502 :=
  one (certified_pair (j:=22501) (d:=321) p8101799777 p8101800419 (by decide +kernel))
private theorem p40597 : Nat.Prime 40597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p199 .nil)))) (by decide +kernel)
private theorem p974329 : Nat.Prime 974329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (40597, 1)]) (.cons p2 (.cons p3 (.cons p40597 .nil))) (by decide +kernel)
private theorem p52613767 : Nat.Prime 52613767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (974329, 1)]) (.cons p2 (.cons p3 (.cons p974329 .nil))) (by decide +kernel)
private theorem p8102520119 : Nat.Prime 8102520119 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (7, 1), (11, 1), (52613767, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p52613767 .nil)))) (by decide +kernel)
private theorem p153271 : Nat.Prime 153271 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p131 .nil))))) (by decide +kernel)
private theorem p4291589 : Nat.Prime 4291589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (153271, 1)]) (.cons p2 (.cons p7 (.cons p153271 .nil))) (by decide +kernel)
private theorem p34332713 : Nat.Prime 34332713 :=
  certified_prime (a:=3) (f:=[(2, 3), (4291589, 1)]) (.cons p2 (.cons p4291589 .nil)) (by decide +kernel)
private theorem p8102520269 : Nat.Prime 8102520269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (34332713, 1)]) (.cons p2 (.cons p59 (.cons p34332713 .nil))) (by decide +kernel)
private theorem row22502 : Covered 22502 22503 :=
  one (certified_pair (j:=22502) (d:=75) p8102520119 p8102520269 (by decide +kernel))
private theorem p112545001 : Nat.Prime 112545001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 4), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p61 .nil))))) (by decide +kernel)
private theorem p8103240073 : Nat.Prime 8103240073 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (112545001, 1)]) (.cons p2 (.cons p3 (.cons p112545001 .nil))) (by decide +kernel)
private theorem p69383 : Nat.Prime 69383 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (307, 1)]) (.cons p2 (.cons p113 (.cons p307 .nil))) (by decide +kernel)
private theorem p8103240571 : Nat.Prime 8103240571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (229, 1), (69383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p229 (.cons p69383 .nil)))))) (by decide +kernel)
private theorem row22503 : Covered 22503 22504 :=
  one (certified_pair (j:=22503) (d:=249) p8103240073 p8103240571 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p14159 : Nat.Prime 14159 :=
  certified_prime (a:=13) (f:=[(2, 1), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p8103960287 : Nat.Prime 8103960287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (419, 1), (683, 1), (14159, 1)]) (.cons p2 (.cons p419 (.cons p683 (.cons p14159 .nil)))) (by decide +kernel)
private theorem p2297041 : Nat.Prime 2297041 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p563 .nil))))) (by decide +kernel)
private theorem p289427167 : Nat.Prime 289427167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (2297041, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2297041 .nil)))) (by decide +kernel)
private theorem p8103960677 : Nat.Prime 8103960677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (289427167, 1)]) (.cons p2 (.cons p7 (.cons p289427167 .nil))) (by decide +kernel)
private theorem row22504 : Covered 22504 22505 :=
  one (certified_pair (j:=22504) (d:=195) p8103960287 p8103960677 (by decide +kernel))
private theorem p86209 : Nat.Prime 86209 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p449 .nil))) (by decide +kernel)
private theorem p8104680509 : Nat.Prime 8104680509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (1237, 1), (86209, 1)]) (.cons p2 (.cons p19 (.cons p1237 (.cons p86209 .nil)))) (by decide +kernel)
private theorem p7823051 : Nat.Prime 7823051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (97, 1), (1613, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p4052340419 : Nat.Prime 4052340419 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (37, 1), (7823051, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p7823051 .nil)))) (by decide +kernel)
private theorem p8104680839 : Nat.Prime 8104680839 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (4052340419, 1)]) (.cons p2 (.cons p4052340419 .nil)) (by decide +kernel)
private theorem row22505 : Covered 22505 22506 :=
  one (certified_pair (j:=22505) (d:=165) p8104680509 p8104680839 (by decide +kernel))
private theorem p8105400757 : Nat.Prime 8105400757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (43, 1), (349, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p349 (.cons p1667 .nil))))) (by decide +kernel)
private theorem p5393 : Nat.Prime 5393 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p75503 : Nat.Prime 75503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (5393, 1)]) (.cons p2 (.cons p7 (.cons p5393 .nil))) (by decide +kernel)
private theorem p2718109 : Nat.Prime 2718109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (75503, 1)]) (.cons p2 (.cons p3 (.cons p75503 .nil))) (by decide +kernel)
private theorem p8105401039 : Nat.Prime 8105401039 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (71, 1), (2718109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p2718109 .nil))))) (by decide +kernel)
private theorem row22506 : Covered 22506 22507 :=
  one (certified_pair (j:=22506) (d:=141) p8105400757 p8105401039 (by decide +kernel))
private theorem p52249 : Nat.Prime 52249 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p311 .nil)))) (by decide +kernel)
private theorem p4284419 : Nat.Prime 4284419 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (52249, 1)]) (.cons p2 (.cons p41 (.cons p52249 .nil))) (by decide +kernel)
private theorem p8106120749 : Nat.Prime 8106120749 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (11, 1), (43, 1), (4284419, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p4284419 .nil)))) (by decide +kernel)
private theorem p115301 : Nat.Prime 115301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1153, 1)]) (.cons p2 (.cons p5 (.cons p1153 .nil))) (by decide +kernel)
private theorem p155886953 : Nat.Prime 155886953 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (115301, 1)]) (.cons p2 (.cons p13 (.cons p115301 .nil))) (by decide +kernel)
private theorem p4053060779 : Nat.Prime 4053060779 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (155886953, 1)]) (.cons p2 (.cons p13 (.cons p155886953 .nil))) (by decide +kernel)
private theorem p8106121559 : Nat.Prime 8106121559 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (4053060779, 1)]) (.cons p2 (.cons p4053060779 .nil)) (by decide +kernel)
private theorem row22507 : Covered 22507 22508 :=
  one (certified_pair (j:=22507) (d:=405) p8106120749 p8106121559 (by decide +kernel))
private theorem p7213 : Nat.Prime 7213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p1514731 : Nat.Prime 1514731 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (7213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p7213 .nil))))) (by decide +kernel)
private theorem p2026710079 : Nat.Prime 2026710079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (223, 1), (1514731, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p1514731 .nil)))) (by decide +kernel)
private theorem p8106840317 : Nat.Prime 8106840317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2026710079, 1)]) (.cons p2 (.cons p2026710079 .nil)) (by decide +kernel)
private theorem p50503 : Nat.Prime 50503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p443 .nil)))) (by decide +kernel)
private theorem p8106842567 : Nat.Prime 8106842567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (967, 1), (50503, 1)]) (.cons p2 (.cons p83 (.cons p967 (.cons p50503 .nil)))) (by decide +kernel)
private theorem row22508 : Covered 22508 22509 :=
  one (certified_pair (j:=22508) (d:=1125) p8106840317 p8106842567 (by decide +kernel))
private theorem p1141267 : Nat.Prime 1141267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p937 .nil))))) (by decide +kernel)
private theorem p168907517 : Nat.Prime 168907517 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (1141267, 1)]) (.cons p2 (.cons p37 (.cons p1141267 .nil))) (by decide +kernel)
private theorem p8107560817 : Nat.Prime 8107560817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (168907517, 1)]) (.cons p2 (.cons p3 (.cons p168907517 .nil))) (by decide +kernel)
private theorem p7507 : Nat.Prime 7507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p3002801 : Nat.Prime 3002801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7507, 1)]) (.cons p2 (.cons p5 (.cons p7507 .nil))) (by decide +kernel)
private theorem p1351260451 : Nat.Prime 1351260451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (3002801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3002801 .nil)))) (by decide +kernel)
private theorem p8107562707 : Nat.Prime 8107562707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1351260451, 1)]) (.cons p2 (.cons p3 (.cons p1351260451 .nil))) (by decide +kernel)
private theorem row22509 : Covered 22509 22510 :=
  one (certified_pair (j:=22509) (d:=945) p8107560817 p8107562707 (by decide +kernel))
private theorem p392767 : Nat.Prime 392767 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p541 .nil)))) (by decide +kernel)
private theorem p8108281949 : Nat.Prime 8108281949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (397, 1), (392767, 1)]) (.cons p2 (.cons p13 (.cons p397 (.cons p392767 .nil)))) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p54437 : Nat.Prime 54437 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (439, 1)]) (.cons p2 (.cons p31 (.cons p439 .nil))) (by decide +kernel)
private theorem p4054141139 : Nat.Prime 4054141139 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1619, 1), (54437, 1)]) (.cons p2 (.cons p23 (.cons p1619 (.cons p54437 .nil)))) (by decide +kernel)
private theorem p8108282279 : Nat.Prime 8108282279 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (4054141139, 1)]) (.cons p2 (.cons p4054141139 .nil)) (by decide +kernel)
private theorem row22510 : Covered 22510 22511 :=
  one (certified_pair (j:=22510) (d:=165) p8108281949 p8108282279 (by decide +kernel))
private theorem p45077 : Nat.Prime 45077 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (191, 1)]) (.cons p2 (.cons p59 (.cons p191 .nil))) (by decide +kernel)
private theorem p811387 : Nat.Prime 811387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (45077, 1)]) (.cons p2 (.cons p3 (.cons p45077 .nil))) (by decide +kernel)
private theorem p8109001679 : Nat.Prime 8109001679 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (19, 1), (263, 1), (811387, 1)]) (.cons p2 (.cons p19 (.cons p263 (.cons p811387 .nil)))) (by decide +kernel)
private theorem p174763 : Nat.Prime 174763 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p73 .nil))))) (by decide +kernel)
private theorem p69905201 : Nat.Prime 69905201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (174763, 1)]) (.cons p2 (.cons p5 (.cons p174763 .nil))) (by decide +kernel)
private theorem p8109003317 : Nat.Prime 8109003317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (69905201, 1)]) (.cons p2 (.cons p29 (.cons p69905201 .nil))) (by decide +kernel)
private theorem row22511 : Covered 22511 22512 :=
  one (certified_pair (j:=22511) (d:=819) p8109001679 p8109003317 (by decide +kernel))
private theorem p23053 : Nat.Prime 23053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 .nil)))) (by decide +kernel)
private theorem p58631 : Nat.Prime 58631 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p8109722659 : Nat.Prime 8109722659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (23053, 1), (58631, 1)]) (.cons p2 (.cons p3 (.cons p23053 (.cons p58631 .nil)))) (by decide +kernel)
private theorem p28158761 : Nat.Prime 28158761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (19, 1), (67, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p67 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p8109723169 : Nat.Prime 8109723169 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 5), (3, 2), (28158761, 1)]) (.cons p2 (.cons p3 (.cons p28158761 .nil))) (by decide +kernel)
private theorem row22512 : Covered 22512 22513 :=
  one (certified_pair (j:=22512) (d:=255) p8109722659 p8109723169 (by decide +kernel))
private theorem p12953 : Nat.Prime 12953 :=
  certified_prime (a:=3) (f:=[(2, 3), (1619, 1)]) (.cons p2 (.cons p1619 .nil)) (by decide +kernel)
private theorem p8110443233 : Nat.Prime 8110443233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (17, 1), (1151, 1), (12953, 1)]) (.cons p2 (.cons p17 (.cons p1151 (.cons p12953 .nil)))) (by decide +kernel)
private theorem p55631 : Nat.Prime 55631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (5563, 1)]) (.cons p2 (.cons p5 (.cons p5563 .nil))) (by decide +kernel)
private theorem p8110443491 : Nat.Prime 8110443491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (239, 1), (55631, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p239 (.cons p55631 .nil))))) (by decide +kernel)
private theorem row22513 : Covered 22513 22514 :=
  one (certified_pair (j:=22513) (d:=129) p8110443233 p8110443491 (by decide +kernel))
private theorem p18397 : Nat.Prime 18397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p8111163713 : Nat.Prime 8111163713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (83, 2), (18397, 1)]) (.cons p2 (.cons p83 (.cons p18397 .nil))) (by decide +kernel)
private theorem p38923 : Nat.Prime 38923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p499 .nil)))) (by decide +kernel)
private theorem p8111163971 : Nat.Prime 8111163971 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (229, 1), (38923, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p229 (.cons p38923 .nil)))))) (by decide +kernel)
private theorem row22514 : Covered 22514 22515 :=
  one (certified_pair (j:=22514) (d:=129) p8111163713 p8111163971 (by decide +kernel))
private theorem p96570049 : Nat.Prime 96570049 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 1), (67, 1), (7507, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p7507 .nil)))) (by decide +kernel)
private theorem p8111884117 : Nat.Prime 8111884117 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (96570049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p96570049 .nil)))) (by decide +kernel)
private theorem p33161 : Nat.Prime 33161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p829 .nil))) (by decide +kernel)
private theorem p198967 : Nat.Prime 198967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (33161, 1)]) (.cons p2 (.cons p3 (.cons p33161 .nil))) (by decide +kernel)
private theorem p8111884591 : Nat.Prime 8111884591 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (151, 1), (198967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p198967 .nil))))) (by decide +kernel)
private theorem row22515 : Covered 22515 22516 :=
  one (certified_pair (j:=22515) (d:=237) p8111884117 p8111884591 (by decide +kernel))
private theorem p162343 : Nat.Prime 162343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p311 .nil)))) (by decide +kernel)
private theorem p8112604397 : Nat.Prime 8112604397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (31, 2), (162343, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p162343 .nil)))) (by decide +kernel)
private theorem p7691 : Nat.Prime 7691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p769 .nil))) (by decide +kernel)
private theorem p522989 : Nat.Prime 522989 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (7691, 1)]) (.cons p2 (.cons p17 (.cons p7691 .nil))) (by decide +kernel)
private theorem p289735907 : Nat.Prime 289735907 :=
  certified_prime (a:=2) (f:=[(2, 1), (277, 1), (522989, 1)]) (.cons p2 (.cons p277 (.cons p522989 .nil))) (by decide +kernel)
private theorem p4056302699 : Nat.Prime 4056302699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (289735907, 1)]) (.cons p2 (.cons p7 (.cons p289735907 .nil))) (by decide +kernel)
private theorem p8112605399 : Nat.Prime 8112605399 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (4056302699, 1)]) (.cons p2 (.cons p4056302699 .nil)) (by decide +kernel)
private theorem row22516 : Covered 22516 22517 :=
  one (certified_pair (j:=22516) (d:=501) p8112604397 p8112605399 (by decide +kernel))
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p167099 : Nat.Prime 167099 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (43, 1), (67, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p67 .nil)))) (by decide +kernel)
private theorem p8113324847 : Nat.Prime 8113324847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (2207, 1), (167099, 1)]) (.cons p2 (.cons p11 (.cons p2207 (.cons p167099 .nil)))) (by decide +kernel)
private theorem p7375751 : Nat.Prime 7375751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (163, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p181 .nil)))) (by decide +kernel)
private theorem p8113326101 : Nat.Prime 8113326101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (7375751, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7375751 .nil)))) (by decide +kernel)
private theorem row22517 : Covered 22517 22518 :=
  one (certified_pair (j:=22517) (d:=627) p8113324847 p8113326101 (by decide +kernel))
private theorem p8114045941 : Nat.Prime 8114045941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p17 (.cons p883 .nil)))))))) (by decide +kernel)
private theorem p17793961 : Nat.Prime 17793961 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (79, 1), (1877, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p1877 .nil))))) (by decide +kernel)
private theorem p1352341037 : Nat.Prime 1352341037 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (17793961, 1)]) (.cons p2 (.cons p19 (.cons p17793961 .nil))) (by decide +kernel)
private theorem p8114046223 : Nat.Prime 8114046223 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (1352341037, 1)]) (.cons p2 (.cons p3 (.cons p1352341037 .nil))) (by decide +kernel)
private theorem row22518 : Covered 22518 22519 :=
  one (certified_pair (j:=22518) (d:=141) p8114045941 p8114046223 (by decide +kernel))
private theorem p57139 : Nat.Prime 57139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p107 .nil)))) (by decide +kernel)
private theorem p8114766503 : Nat.Prime 8114766503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (4177, 1), (57139, 1)]) (.cons p2 (.cons p17 (.cons p4177 (.cons p57139 .nil)))) (by decide +kernel)
private theorem p2898131 : Nat.Prime 2898131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (353, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p353 (.cons p821 .nil)))) (by decide +kernel)
private theorem p57962621 : Nat.Prime 57962621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2898131, 1)]) (.cons p2 (.cons p5 (.cons p2898131 .nil))) (by decide +kernel)
private theorem p8114766941 : Nat.Prime 8114766941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (57962621, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p57962621 .nil)))) (by decide +kernel)
private theorem row22519 : Covered 22519 22520 :=
  one (certified_pair (j:=22519) (d:=219) p8114766503 p8114766941 (by decide +kernel))
private theorem p200779 : Nat.Prime 200779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (109, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p307 .nil)))) (by decide +kernel)
private theorem p8115487181 : Nat.Prime 8115487181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (47, 1), (200779, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p47 (.cons p200779 .nil))))) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p18481 : Nat.Prime 18481 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p8115487607 : Nat.Prime 8115487607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (89, 1), (2467, 1), (18481, 1)]) (.cons p2 (.cons p89 (.cons p2467 (.cons p18481 .nil)))) (by decide +kernel)
private theorem row22520 : Covered 22520 22521 :=
  one (certified_pair (j:=22520) (d:=213) p8115487181 p8115487607 (by decide +kernel))
private theorem p193243049 : Nat.Prime 193243049 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (167, 1), (1327, 1)]) (.cons p2 (.cons p109 (.cons p167 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p8116208059 : Nat.Prime 8116208059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (193243049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p193243049 .nil)))) (by decide +kernel)
private theorem p161729 : Nat.Prime 161729 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (19, 2)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p8116208137 : Nat.Prime 8116208137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (41, 1), (161729, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p161729 .nil))))) (by decide +kernel)
private theorem row22521 : Covered 22521 22522 :=
  one (certified_pair (j:=22521) (d:=39) p8116208059 p8116208137 (by decide +kernel))
private theorem p30161 : Nat.Prime 30161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p50730803 : Nat.Prime 50730803 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 2), (30161, 1)]) (.cons p2 (.cons p29 (.cons p30161 .nil))) (by decide +kernel)
private theorem p1014616061 : Nat.Prime 1014616061 :=
  certified_prime (a:=11) (f:=[(2, 2), (5, 1), (50730803, 1)]) (.cons p2 (.cons p5 (.cons p50730803 .nil))) (by decide +kernel)
private theorem p8116928489 : Nat.Prime 8116928489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1014616061, 1)]) (.cons p2 (.cons p1014616061 .nil)) (by decide +kernel)
private theorem p147409 : Nat.Prime 147409 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p83 .nil)))) (by decide +kernel)
private theorem p4058464589 : Nat.Prime 4058464589 :=
  certified_prime (a:=2) (f:=[(2, 2), (6883, 1), (147409, 1)]) (.cons p2 (.cons p6883 (.cons p147409 .nil))) (by decide +kernel)
private theorem p8116929179 : Nat.Prime 8116929179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4058464589, 1)]) (.cons p2 (.cons p4058464589 .nil)) (by decide +kernel)
private theorem row22522 : Covered 22522 22523 :=
  one (certified_pair (j:=22522) (d:=345) p8116928489 p8116929179 (by decide +kernel))
private theorem p7681 : Nat.Prime 7681 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p78054323 : Nat.Prime 78054323 :=
  certified_prime (a:=2) (f:=[(2, 1), (5081, 1), (7681, 1)]) (.cons p2 (.cons p5081 (.cons p7681 .nil))) (by decide +kernel)
private theorem p8117649593 : Nat.Prime 8117649593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (78054323, 1)]) (.cons p2 (.cons p13 (.cons p78054323 .nil))) (by decide +kernel)
private theorem p9697 : Nat.Prime 9697 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p11959 : Nat.Prime 11959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p1993 .nil))) (by decide +kernel)
private theorem p8117649611 : Nat.Prime 8117649611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (9697, 1), (11959, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9697 (.cons p11959 .nil))))) (by decide +kernel)
private theorem row22523 : Covered 22523 22524 :=
  one (certified_pair (j:=22523) (d:=9) p8117649593 p8117649611 (by decide +kernel))
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p388253 : Nat.Prime 388253 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (3347, 1)]) (.cons p2 (.cons p29 (.cons p3347 .nil))) (by decide +kernel)
private theorem p8118370231 : Nat.Prime 8118370231 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (41, 1), (388253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 (.cons p388253 .nil)))))) (by decide +kernel)
private theorem p302563 : Nat.Prime 302563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p431 .nil)))) (by decide +kernel)
private theorem p52040837 : Nat.Prime 52040837 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (302563, 1)]) (.cons p2 (.cons p43 (.cons p302563 .nil))) (by decide +kernel)
private theorem p8118370573 : Nat.Prime 8118370573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (52040837, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p52040837 .nil)))) (by decide +kernel)
private theorem row22524 : Covered 22524 22525 :=
  one (certified_pair (j:=22524) (d:=171) p8118370231 p8118370573 (by decide +kernel))
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p25301 : Nat.Prime 25301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8119090901 : Nat.Prime 8119090901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (3209, 1), (25301, 1)]) (.cons p2 (.cons p5 (.cons p3209 (.cons p25301 .nil)))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p90907 : Nat.Prime 90907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (109, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p139 .nil)))) (by decide +kernel)
private theorem p1454513 : Nat.Prime 1454513 :=
  certified_prime (a:=3) (f:=[(2, 4), (90907, 1)]) (.cons p2 (.cons p90907 .nil)) (by decide +kernel)
private theorem p8119091567 : Nat.Prime 8119091567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2791, 1), (1454513, 1)]) (.cons p2 (.cons p2791 (.cons p1454513 .nil))) (by decide +kernel)
private theorem row22525 : Covered 22525 22526 :=
  one (certified_pair (j:=22525) (d:=333) p8119090901 p8119091567 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p37943047 : Nat.Prime 37943047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (421, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p8119812059 : Nat.Prime 8119812059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (107, 1), (37943047, 1)]) (.cons p2 (.cons p107 (.cons p37943047 .nil))) (by decide +kernel)
private theorem p11677 : Nat.Prime 11677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p8119812137 : Nat.Prime 8119812137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (5113, 1), (11677, 1)]) (.cons p2 (.cons p17 (.cons p5113 (.cons p11677 .nil)))) (by decide +kernel)
private theorem row22526 : Covered 22526 22527 :=
  one (certified_pair (j:=22526) (d:=39) p8119812059 p8119812137 (by decide +kernel))
private theorem p164051 : Nat.Prime 164051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p193 .nil)))) (by decide +kernel)
private theorem p984307 : Nat.Prime 984307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (164051, 1)]) (.cons p2 (.cons p3 (.cons p164051 .nil))) (by decide +kernel)
private theorem p8120532751 : Nat.Prime 8120532751 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (11, 1), (984307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p984307 .nil))))) (by decide +kernel)
private theorem p81847 : Nat.Prime 81847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4547, 1)]) (.cons p2 (.cons p3 (.cons p4547 .nil))) (by decide +kernel)
private theorem p6384067 : Nat.Prime 6384067 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (13, 1), (81847, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p81847 .nil)))) (by decide +kernel)
private theorem p676711103 : Nat.Prime 676711103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (6384067, 1)]) (.cons p2 (.cons p53 (.cons p6384067 .nil))) (by decide +kernel)
private theorem p8120533237 : Nat.Prime 8120533237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (676711103, 1)]) (.cons p2 (.cons p3 (.cons p676711103 .nil))) (by decide +kernel)
private theorem row22527 : Covered 22527 22528 :=
  one (certified_pair (j:=22527) (d:=243) p8120532751 p8120533237 (by decide +kernel))

theorem block22016 : Covered 22016 22528 :=
  (join (join (join (join (join (join (join (join (join row22016 row22017) (join row22018 row22019)) (join (join row22020 row22021) (join row22022 row22023))) (join (join (join row22024 row22025) (join row22026 row22027)) (join (join row22028 row22029) (join row22030 row22031)))) (join (join (join (join row22032 row22033) (join row22034 row22035)) (join (join row22036 row22037) (join row22038 row22039))) (join (join (join row22040 row22041) (join row22042 row22043)) (join (join row22044 row22045) (join row22046 row22047))))) (join (join (join (join (join row22048 row22049) (join row22050 row22051)) (join (join row22052 row22053) (join row22054 row22055))) (join (join (join row22056 row22057) (join row22058 row22059)) (join (join row22060 row22061) (join row22062 row22063)))) (join (join (join (join row22064 row22065) (join row22066 row22067)) (join (join row22068 row22069) (join row22070 row22071))) (join (join (join row22072 row22073) (join row22074 row22075)) (join (join row22076 row22077) (join row22078 row22079)))))) (join (join (join (join (join (join row22080 row22081) (join row22082 row22083)) (join (join row22084 row22085) (join row22086 row22087))) (join (join (join row22088 row22089) (join row22090 row22091)) (join (join row22092 row22093) (join row22094 row22095)))) (join (join (join (join row22096 row22097) (join row22098 row22099)) (join (join row22100 row22101) (join row22102 row22103))) (join (join (join row22104 row22105) (join row22106 row22107)) (join (join row22108 row22109) (join row22110 row22111))))) (join (join (join (join (join row22112 row22113) (join row22114 row22115)) (join (join row22116 row22117) (join row22118 row22119))) (join (join (join row22120 row22121) (join row22122 row22123)) (join (join row22124 row22125) (join row22126 row22127)))) (join (join (join (join row22128 row22129) (join row22130 row22131)) (join (join row22132 row22133) (join row22134 row22135))) (join (join (join row22136 row22137) (join row22138 row22139)) (join (join row22140 row22141) (join row22142 row22143))))))) (join (join (join (join (join (join (join row22144 row22145) (join row22146 row22147)) (join (join row22148 row22149) (join row22150 row22151))) (join (join (join row22152 row22153) (join row22154 row22155)) (join (join row22156 row22157) (join row22158 row22159)))) (join (join (join (join row22160 row22161) (join row22162 row22163)) (join (join row22164 row22165) (join row22166 row22167))) (join (join (join row22168 row22169) (join row22170 row22171)) (join (join row22172 row22173) (join row22174 row22175))))) (join (join (join (join (join row22176 row22177) (join row22178 row22179)) (join (join row22180 row22181) (join row22182 row22183))) (join (join (join row22184 row22185) (join row22186 row22187)) (join (join row22188 row22189) (join row22190 row22191)))) (join (join (join (join row22192 row22193) (join row22194 row22195)) (join (join row22196 row22197) (join row22198 row22199))) (join (join (join row22200 row22201) (join row22202 row22203)) (join (join row22204 row22205) (join row22206 row22207)))))) (join (join (join (join (join (join row22208 row22209) (join row22210 row22211)) (join (join row22212 row22213) (join row22214 row22215))) (join (join (join row22216 row22217) (join row22218 row22219)) (join (join row22220 row22221) (join row22222 row22223)))) (join (join (join (join row22224 row22225) (join row22226 row22227)) (join (join row22228 row22229) (join row22230 row22231))) (join (join (join row22232 row22233) (join row22234 row22235)) (join (join row22236 row22237) (join row22238 row22239))))) (join (join (join (join (join row22240 row22241) (join row22242 row22243)) (join (join row22244 row22245) (join row22246 row22247))) (join (join (join row22248 row22249) (join row22250 row22251)) (join (join row22252 row22253) (join row22254 row22255)))) (join (join (join (join row22256 row22257) (join row22258 row22259)) (join (join row22260 row22261) (join row22262 row22263))) (join (join (join row22264 row22265) (join row22266 row22267)) (join (join row22268 row22269) (join row22270 row22271)))))))) (join (join (join (join (join (join (join (join row22272 row22273) (join row22274 row22275)) (join (join row22276 row22277) (join row22278 row22279))) (join (join (join row22280 row22281) (join row22282 row22283)) (join (join row22284 row22285) (join row22286 row22287)))) (join (join (join (join row22288 row22289) (join row22290 row22291)) (join (join row22292 row22293) (join row22294 row22295))) (join (join (join row22296 row22297) (join row22298 row22299)) (join (join row22300 row22301) (join row22302 row22303))))) (join (join (join (join (join row22304 row22305) (join row22306 row22307)) (join (join row22308 row22309) (join row22310 row22311))) (join (join (join row22312 row22313) (join row22314 row22315)) (join (join row22316 row22317) (join row22318 row22319)))) (join (join (join (join row22320 row22321) (join row22322 row22323)) (join (join row22324 row22325) (join row22326 row22327))) (join (join (join row22328 row22329) (join row22330 row22331)) (join (join row22332 row22333) (join row22334 row22335)))))) (join (join (join (join (join (join row22336 row22337) (join row22338 row22339)) (join (join row22340 row22341) (join row22342 row22343))) (join (join (join row22344 row22345) (join row22346 row22347)) (join (join row22348 row22349) (join row22350 row22351)))) (join (join (join (join row22352 row22353) (join row22354 row22355)) (join (join row22356 row22357) (join row22358 row22359))) (join (join (join row22360 row22361) (join row22362 row22363)) (join (join row22364 row22365) (join row22366 row22367))))) (join (join (join (join (join row22368 row22369) (join row22370 row22371)) (join (join row22372 row22373) (join row22374 row22375))) (join (join (join row22376 row22377) (join row22378 row22379)) (join (join row22380 row22381) (join row22382 row22383)))) (join (join (join (join row22384 row22385) (join row22386 row22387)) (join (join row22388 row22389) (join row22390 row22391))) (join (join (join row22392 row22393) (join row22394 row22395)) (join (join row22396 row22397) (join row22398 row22399))))))) (join (join (join (join (join (join (join row22400 row22401) (join row22402 row22403)) (join (join row22404 row22405) (join row22406 row22407))) (join (join (join row22408 row22409) (join row22410 row22411)) (join (join row22412 row22413) (join row22414 row22415)))) (join (join (join (join row22416 row22417) (join row22418 row22419)) (join (join row22420 row22421) (join row22422 row22423))) (join (join (join row22424 row22425) (join row22426 row22427)) (join (join row22428 row22429) (join row22430 row22431))))) (join (join (join (join (join row22432 row22433) (join row22434 row22435)) (join (join row22436 row22437) (join row22438 row22439))) (join (join (join row22440 row22441) (join row22442 row22443)) (join (join row22444 row22445) (join row22446 row22447)))) (join (join (join (join row22448 row22449) (join row22450 row22451)) (join (join row22452 row22453) (join row22454 row22455))) (join (join (join row22456 row22457) (join row22458 row22459)) (join (join row22460 row22461) (join row22462 row22463)))))) (join (join (join (join (join (join row22464 row22465) (join row22466 row22467)) (join (join row22468 row22469) (join row22470 row22471))) (join (join (join row22472 row22473) (join row22474 row22475)) (join (join row22476 row22477) (join row22478 row22479)))) (join (join (join (join row22480 row22481) (join row22482 row22483)) (join (join row22484 row22485) (join row22486 row22487))) (join (join (join row22488 row22489) (join row22490 row22491)) (join (join row22492 row22493) (join row22494 row22495))))) (join (join (join (join (join row22496 row22497) (join row22498 row22499)) (join (join row22500 row22501) (join row22502 row22503))) (join (join (join row22504 row22505) (join row22506 row22507)) (join (join row22508 row22509) (join row22510 row22511)))) (join (join (join (join row22512 row22513) (join row22514 row22515)) (join (join row22516 row22517) (join row22518 row22519))) (join (join (join row22520 row22521) (join row22522 row22523)) (join (join row22524 row22525) (join row22526 row22527)))))))))

end Erdos470PrimePairs.Finite
