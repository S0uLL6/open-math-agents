module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p10331 : Nat.Prime 10331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p1033 .nil))) (by decide +kernel)
private theorem p20663 : Nat.Prime 20663 :=
  certified_prime (a:=5) (f:=[(2, 1), (10331, 1)]) (.cons p2 (.cons p10331 .nil)) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p49331 : Nat.Prime 49331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4933, 1)]) (.cons p2 (.cons p5 (.cons p4933 .nil))) (by decide +kernel)
private theorem p12231917437 : Nat.Prime 12231917437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (20663, 1), (49331, 1)]) (.cons p2 (.cons p3 (.cons p20663 (.cons p49331 .nil)))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p339775493 : Nat.Prime 339775493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1), (139, 1), (1303, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p139 (.cons p1303 .nil))))) (by decide +kernel)
private theorem p679550987 : Nat.Prime 679550987 :=
  certified_prime (a:=2) (f:=[(2, 1), (339775493, 1)]) (.cons p2 (.cons p339775493 .nil)) (by decide +kernel)
private theorem p12231917767 : Nat.Prime 12231917767 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (679550987, 1)]) (.cons p2 (.cons p3 (.cons p679550987 .nil))) (by decide +kernel)
private theorem row27648 : Covered 27648 27649 :=
  one (certified_pair (j:=27648) (d:=165) p12231917437 p12231917767 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p146011 : Nat.Prime 146011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p157 .nil))))) (by decide +kernel)
private theorem p17229299 : Nat.Prime 17229299 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (146011, 1)]) (.cons p2 (.cons p59 (.cons p146011 .nil))) (by decide +kernel)
private theorem p12232802291 : Nat.Prime 12232802291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (17229299, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p17229299 .nil)))) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p191281 : Nat.Prime 191281 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p797 .nil)))) (by decide +kernel)
private theorem p12232802513 : Nat.Prime 12232802513 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (571, 1), (191281, 1)]) (.cons p2 (.cons p7 (.cons p571 (.cons p191281 .nil)))) (by decide +kernel)
private theorem row27649 : Covered 27649 27650 :=
  one (certified_pair (j:=27649) (d:=111) p12232802291 p12232802513 (by decide +kernel))
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p52731409 : Nat.Prime 52731409 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (631, 1), (1741, 1)]) (.cons p2 (.cons p3 (.cons p631 (.cons p1741 .nil)))) (by decide +kernel)
private theorem p12233686889 : Nat.Prime 12233686889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (29, 1), (52731409, 1)]) (.cons p2 (.cons p29 (.cons p52731409 .nil))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p165311 : Nat.Prime 165311 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (61, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p271 .nil)))) (by decide +kernel)
private theorem p991867 : Nat.Prime 991867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (165311, 1)]) (.cons p2 (.cons p3 (.cons p165311 .nil))) (by decide +kernel)
private theorem p12233687579 : Nat.Prime 12233687579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (881, 1), (991867, 1)]) (.cons p2 (.cons p7 (.cons p881 (.cons p991867 .nil)))) (by decide +kernel)
private theorem row27650 : Covered 27650 27651 :=
  one (certified_pair (j:=27650) (d:=345) p12233686889 p12233687579 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p171641 : Nat.Prime 171641 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p613 .nil)))) (by decide +kernel)
private theorem p10298461 : Nat.Prime 10298461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (171641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p171641 .nil)))) (by decide +kernel)
private theorem p12234571669 : Nat.Prime 12234571669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (10298461, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p10298461 .nil)))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p40759 : Nat.Prime 40759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6793, 1)]) (.cons p2 (.cons p3 (.cons p6793 .nil))) (by decide +kernel)
private theorem p489109 : Nat.Prime 489109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (40759, 1)]) (.cons p2 (.cons p3 (.cons p40759 .nil))) (by decide +kernel)
private theorem p12234572527 : Nat.Prime 12234572527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (379, 1), (489109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p379 (.cons p489109 .nil))))) (by decide +kernel)
private theorem row27651 : Covered 27651 27652 :=
  one (certified_pair (j:=27651) (d:=429) p12234571669 p12234572527 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12235456097 : Nat.Prime 12235456097 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (23, 1), (139, 1), (199, 1), (601, 1)]) (.cons p2 (.cons p23 (.cons p139 (.cons p199 (.cons p601 .nil))))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p74611 : Nat.Prime 74611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p829 .nil)))) (by decide +kernel)
private theorem p12235457891 : Nat.Prime 12235457891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (23, 2), (31, 1), (74611, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 (.cons p74611 .nil))))) (by decide +kernel)
private theorem row27652 : Covered 27652 27653 :=
  one (certified_pair (j:=27652) (d:=897) p12235456097 p12235457891 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7529 : Nat.Prime 7529 :=
  certified_prime (a:=3) (f:=[(2, 3), (941, 1)]) (.cons p2 (.cons p941 .nil)) (by decide +kernel)
private theorem p12236341613 : Nat.Prime 12236341613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (43, 1), (859, 1), (7529, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p859 (.cons p7529 .nil))))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p75217 : Nat.Prime 75217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p1567 .nil))) (by decide +kernel)
private theorem p300869 : Nat.Prime 300869 :=
  certified_prime (a:=2) (f:=[(2, 2), (75217, 1)]) (.cons p2 (.cons p75217 .nil)) (by decide +kernel)
private theorem p12236342231 : Nat.Prime 12236342231 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (83, 1), (300869, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 (.cons p300869 .nil))))) (by decide +kernel)
private theorem row27653 : Covered 27653 27654 :=
  one (certified_pair (j:=27653) (d:=309) p12236341613 p12236342231 (by decide +kernel))
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p69991 : Nat.Prime 69991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2333 .nil)))) (by decide +kernel)
private theorem p65791541 : Nat.Prime 65791541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (69991, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p69991 .nil)))) (by decide +kernel)
private theorem p12237226627 : Nat.Prime 12237226627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (65791541, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p65791541 .nil)))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p9221 : Nat.Prime 9221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p461 .nil))) (by decide +kernel)
private theorem p10622593 : Nat.Prime 10622593 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 2), (9221, 1)]) (.cons p2 (.cons p3 (.cons p9221 .nil))) (by decide +kernel)
private theorem p12237227137 : Nat.Prime 12237227137 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 7), (3, 2), (10622593, 1)]) (.cons p2 (.cons p3 (.cons p10622593 .nil))) (by decide +kernel)
private theorem row27654 : Covered 27654 27655 :=
  one (certified_pair (j:=27654) (d:=255) p12237226627 p12237227137 (by decide +kernel))
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p189797 : Nat.Prime 189797 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (2063, 1)]) (.cons p2 (.cons p23 (.cons p2063 .nil))) (by decide +kernel)
private theorem p47069657 : Nat.Prime 47069657 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (189797, 1)]) (.cons p2 (.cons p31 (.cons p189797 .nil))) (by decide +kernel)
private theorem p12238110821 : Nat.Prime 12238110821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (47069657, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p47069657 .nil)))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p16230919 : Nat.Prime 16230919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (7933, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p7933 .nil))))) (by decide +kernel)
private theorem p12238112927 : Nat.Prime 12238112927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (29, 1), (16230919, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p16230919 .nil)))) (by decide +kernel)
private theorem row27655 : Covered 27655 27656 :=
  one (certified_pair (j:=27655) (d:=1053) p12238110821 p12238112927 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p3059749177 : Nat.Prime 3059749177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (139, 1), (199, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 (.cons p199 (.cons p419 .nil)))))) (by decide +kernel)
private theorem p12238996709 : Nat.Prime 12238996709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3059749177, 1)]) (.cons p2 (.cons p3059749177 .nil)) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p76283 : Nat.Prime 76283 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (887, 1)]) (.cons p2 (.cons p43 (.cons p887 .nil))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p80221 : Nat.Prime 80221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p191 .nil))))) (by decide +kernel)
private theorem p12238997087 : Nat.Prime 12238997087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (76283, 1), (80221, 1)]) (.cons p2 (.cons p76283 (.cons p80221 .nil))) (by decide +kernel)
private theorem row27656 : Covered 27656 27657 :=
  one (certified_pair (j:=27656) (d:=189) p12238996709 p12238997087 (by decide +kernel))
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p9444353 : Nat.Prime 9444353 :=
  certified_prime (a:=3) (f:=[(2, 10), (23, 1), (401, 1)]) (.cons p2 (.cons p23 (.cons p401 .nil))) (by decide +kernel)
private theorem p113332237 : Nat.Prime 113332237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (9444353, 1)]) (.cons p2 (.cons p3 (.cons p9444353 .nil))) (by decide +kernel)
private theorem p12239881597 : Nat.Prime 12239881597 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 3), (113332237, 1)]) (.cons p2 (.cons p3 (.cons p113332237 .nil))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p11026921 : Nat.Prime 11026921 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (43, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p2137 .nil))))) (by decide +kernel)
private theorem p12239882311 : Nat.Prime 12239882311 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (11026921, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p11026921 .nil))))) (by decide +kernel)
private theorem row27657 : Covered 27657 27658 :=
  one (certified_pair (j:=27657) (d:=357) p12239881597 p12239882311 (by decide +kernel))
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p21323 : Nat.Prime 21323 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1523, 1)]) (.cons p2 (.cons p7 (.cons p1523 .nil))) (by decide +kernel)
private theorem p8969 : Nat.Prime 8969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p17939 : Nat.Prime 17939 :=
  certified_prime (a:=2) (f:=[(2, 1), (8969, 1)]) (.cons p2 (.cons p8969 .nil)) (by decide +kernel)
private theorem p35879 : Nat.Prime 35879 :=
  certified_prime (a:=7) (f:=[(2, 1), (17939, 1)]) (.cons p2 (.cons p17939 .nil)) (by decide +kernel)
private theorem p12240766673 : Nat.Prime 12240766673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (21323, 1), (35879, 1)]) (.cons p2 (.cons p21323 (.cons p35879 .nil))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p85361 : Nat.Prime 85361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1224076741 : Nat.Prime 1224076741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (239, 1), (85361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 (.cons p85361 .nil))))) (by decide +kernel)
private theorem p12240767411 : Nat.Prime 12240767411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1224076741, 1)]) (.cons p2 (.cons p5 (.cons p1224076741 .nil))) (by decide +kernel)
private theorem row27658 : Covered 27658 27659 :=
  one (certified_pair (j:=27658) (d:=369) p12240766673 p12240767411 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p43753 : Nat.Prime 43753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p1823 .nil))) (by decide +kernel)
private theorem p12241651871 : Nat.Prime 12241651871 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (7, 2), (571, 1), (43753, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p571 (.cons p43753 .nil))))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p31879303 : Nat.Prime 31879303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (13, 1), (19, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p439 .nil)))))) (by decide +kernel)
private theorem p127517213 : Nat.Prime 127517213 :=
  certified_prime (a:=2) (f:=[(2, 2), (31879303, 1)]) (.cons p2 (.cons p31879303 .nil)) (by decide +kernel)
private theorem p3060413113 : Nat.Prime 3060413113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (127517213, 1)]) (.cons p2 (.cons p3 (.cons p127517213 .nil))) (by decide +kernel)
private theorem p12241652453 : Nat.Prime 12241652453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3060413113, 1)]) (.cons p2 (.cons p3060413113 .nil)) (by decide +kernel)
private theorem row27659 : Covered 27659 27660 :=
  one (certified_pair (j:=27659) (d:=291) p12241651871 p12241652453 (by decide +kernel))
private theorem p23801 : Nat.Prime 23801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p190409 : Nat.Prime 190409 :=
  certified_prime (a:=3) (f:=[(2, 3), (23801, 1)]) (.cons p2 (.cons p23801 .nil)) (by decide +kernel)
private theorem p107390677 : Nat.Prime 107390677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (190409, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p190409 .nil)))) (by decide +kernel)
private theorem p12242537179 : Nat.Prime 12242537179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (107390677, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p107390677 .nil)))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p8387 : Nat.Prime 8387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p599 .nil))) (by decide +kernel)
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p60821 : Nat.Prime 60821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3041, 1)]) (.cons p2 (.cons p5 (.cons p3041 .nil))) (by decide +kernel)
private theorem p12242537449 : Nat.Prime 12242537449 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (8387, 1), (60821, 1)]) (.cons p2 (.cons p3 (.cons p8387 (.cons p60821 .nil)))) (by decide +kernel)
private theorem row27660 : Covered 27660 27661 :=
  one (certified_pair (j:=27660) (d:=135) p12242537179 p12242537449 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p104831 : Nat.Prime 104831 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (11, 1), (953, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p953 .nil)))) (by decide +kernel)
private theorem p12243422153 : Nat.Prime 12243422153 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (1123, 1), (104831, 1)]) (.cons p2 (.cons p13 (.cons p1123 (.cons p104831 .nil)))) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p4805111 : Nat.Prime 4805111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (89, 1), (5399, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p5399 .nil)))) (by decide +kernel)
private theorem p874530203 : Nat.Prime 874530203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (4805111, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p4805111 .nil)))) (by decide +kernel)
private theorem p12243422843 : Nat.Prime 12243422843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (874530203, 1)]) (.cons p2 (.cons p7 (.cons p874530203 .nil))) (by decide +kernel)
private theorem row27661 : Covered 27661 27662 :=
  one (certified_pair (j:=27661) (d:=345) p12243422153 p12243422843 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p18443 : Nat.Prime 18443 :=
  certified_prime (a:=2) (f:=[(2, 1), (9221, 1)]) (.cons p2 (.cons p9221 .nil)) (by decide +kernel)
private theorem p1224430771 : Nat.Prime 1224430771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2213, 1), (18443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2213 (.cons p18443 .nil))))) (by decide +kernel)
private theorem p12244307711 : Nat.Prime 12244307711 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1224430771, 1)]) (.cons p2 (.cons p5 (.cons p1224430771 .nil))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p12244307717 : Nat.Prime 12244307717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 2), (907, 2)]) (.cons p2 (.cons p61 (.cons p907 .nil))) (by decide +kernel)
private theorem row27662 : Covered 27662 27663 :=
  one (certified_pair (j:=27662) (d:=3) p12244307711 p12244307717 (by decide +kernel))
private theorem p1308247 : Nat.Prime 1308247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (71, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p71 (.cons p83 .nil))))) (by decide +kernel)
private theorem p13082471 : Nat.Prime 13082471 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (1308247, 1)]) (.cons p2 (.cons p5 (.cons p1308247 .nil))) (by decide +kernel)
private theorem p12245192857 : Nat.Prime 12245192857 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 2), (13, 1), (13082471, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p13082471 .nil)))) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p36997 : Nat.Prime 36997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3083, 1)]) (.cons p2 (.cons p3 (.cons p3083 .nil))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p27581 : Nat.Prime 27581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p197 .nil)))) (by decide +kernel)
private theorem p55163 : Nat.Prime 55163 :=
  certified_prime (a:=2) (f:=[(2, 1), (27581, 1)]) (.cons p2 (.cons p27581 .nil)) (by decide +kernel)
private theorem p12245193067 : Nat.Prime 12245193067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (36997, 1), (55163, 1)]) (.cons p2 (.cons p3 (.cons p36997 (.cons p55163 .nil)))) (by decide +kernel)
private theorem row27663 : Covered 27663 27664 :=
  one (certified_pair (j:=27663) (d:=105) p12245192857 p12245193067 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p12246077537 : Nat.Prime 12246077537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (11, 1), (977, 1), (5087, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p977 (.cons p5087 .nil))))) (by decide +kernel)
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1851539 : Nat.Prime 1851539 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (59, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p59 (.cons p71 .nil))))) (by decide +kernel)
private theorem p12246078947 : Nat.Prime 12246078947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3307, 1), (1851539, 1)]) (.cons p2 (.cons p3307 (.cons p1851539 .nil))) (by decide +kernel)
private theorem row27664 : Covered 27664 27665 :=
  one (certified_pair (j:=27664) (d:=705) p12246077537 p12246078947 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p500693 : Nat.Prime 500693 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p41 (.cons p43 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1001387 : Nat.Prime 1001387 :=
  certified_prime (a:=2) (f:=[(2, 1), (500693, 1)]) (.cons p2 (.cons p500693 .nil)) (by decide +kernel)
private theorem p12246963011 : Nat.Prime 12246963011 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (1223, 1), (1001387, 1)]) (.cons p2 (.cons p5 (.cons p1223 (.cons p1001387 .nil)))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p8741 : Nat.Prime 8741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p227267 : Nat.Prime 227267 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (8741, 1)]) (.cons p2 (.cons p13 (.cons p8741 .nil))) (by decide +kernel)
private theorem p12246964097 : Nat.Prime 12246964097 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (421, 1), (227267, 1)]) (.cons p2 (.cons p421 (.cons p227267 .nil))) (by decide +kernel)
private theorem row27665 : Covered 27665 27666 :=
  one (certified_pair (j:=27665) (d:=543) p12246963011 p12246964097 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p55889 : Nat.Prime 55889 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (499, 1)]) (.cons p2 (.cons p7 (.cons p499 .nil))) (by decide +kernel)
private theorem p111779 : Nat.Prime 111779 :=
  certified_prime (a:=2) (f:=[(2, 1), (55889, 1)]) (.cons p2 (.cons p55889 .nil)) (by decide +kernel)
private theorem p88752527 : Nat.Prime 88752527 :=
  certified_prime (a:=5) (f:=[(2, 1), (397, 1), (111779, 1)]) (.cons p2 (.cons p397 (.cons p111779 .nil))) (by decide +kernel)
private theorem p12247848727 : Nat.Prime 12247848727 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (88752527, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p88752527 .nil)))) (by decide +kernel)
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p108893 : Nat.Prime 108893 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (3889, 1)]) (.cons p2 (.cons p7 (.cons p3889 .nil))) (by decide +kernel)
private theorem p12247849069 : Nat.Prime 12247849069 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (103, 1), (108893, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p103 (.cons p108893 .nil)))))) (by decide +kernel)
private theorem row27666 : Covered 27666 27667 :=
  one (certified_pair (j:=27666) (d:=171) p12247848727 p12247849069 (by decide +kernel))
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p23923309 : Nat.Prime 23923309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (71, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p71 (.cons p653 .nil))))) (by decide +kernel)
private theorem p1531091777 : Nat.Prime 1531091777 :=
  certified_prime (a:=3) (f:=[(2, 6), (23923309, 1)]) (.cons p2 (.cons p23923309 .nil)) (by decide +kernel)
private theorem p12248734217 : Nat.Prime 12248734217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1531091777, 1)]) (.cons p2 (.cons p1531091777 .nil)) (by decide +kernel)
private theorem p17579 : Nat.Prime 17579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p316423 : Nat.Prime 316423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17579, 1)]) (.cons p2 (.cons p3 (.cons p17579 .nil))) (by decide +kernel)
private theorem p12248734331 : Nat.Prime 12248734331 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (79, 1), (316423, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p316423 .nil))))) (by decide +kernel)
private theorem row27667 : Covered 27667 27668 :=
  one (certified_pair (j:=27667) (d:=57) p12248734217 p12248734331 (by decide +kernel))
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p12249619493 : Nat.Prime 12249619493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (71, 1), (1609, 1), (2437, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p1609 (.cons p2437 .nil))))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p1303151 : Nat.Prime 1303151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (67, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p389 .nil)))) (by decide +kernel)
private theorem p26063021 : Nat.Prime 26063021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1303151, 1)]) (.cons p2 (.cons p5 (.cons p1303151 .nil))) (by decide +kernel)
private theorem p12249619871 : Nat.Prime 12249619871 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (26063021, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p26063021 .nil)))) (by decide +kernel)
private theorem row27668 : Covered 27668 27669 :=
  one (certified_pair (j:=27668) (d:=189) p12249619493 p12249619871 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p120102991 : Nat.Prime 120102991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (31, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p31 (.cons p971 .nil))))))) (by decide +kernel)
private theorem p12250505083 : Nat.Prime 12250505083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (120102991, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p120102991 .nil)))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p176317 : Nat.Prime 176317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p12250505161 : Nat.Prime 12250505161 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (193, 1), (176317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p176317 .nil))))) (by decide +kernel)
private theorem row27669 : Covered 27669 27670 :=
  one (certified_pair (j:=27669) (d:=39) p12250505083 p12250505161 (by decide +kernel))
private theorem p2245489 : Nat.Prime 2245489 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (41, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p163 .nil))))) (by decide +kernel)
private theorem p8981957 : Nat.Prime 8981957 :=
  certified_prime (a:=2) (f:=[(2, 2), (2245489, 1)]) (.cons p2 (.cons p2245489 .nil)) (by decide +kernel)
private theorem p12251389349 : Nat.Prime 12251389349 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (11, 1), (31, 1), (8981957, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p8981957 .nil)))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p875099417 : Nat.Prime 875099417 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (1907, 1), (3019, 1)]) (.cons p2 (.cons p19 (.cons p1907 (.cons p3019 .nil)))) (by decide +kernel)
private theorem p12251391839 : Nat.Prime 12251391839 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (875099417, 1)]) (.cons p2 (.cons p7 (.cons p875099417 .nil))) (by decide +kernel)
private theorem row27670 : Covered 27670 27671 :=
  one (certified_pair (j:=27670) (d:=1245) p12251389349 p12251391839 (by decide +kernel))
private theorem p38317 : Nat.Prime 38317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p103 .nil)))) (by decide +kernel)
private theorem p383171 : Nat.Prime 383171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (38317, 1)]) (.cons p2 (.cons p5 (.cons p38317 .nil))) (by decide +kernel)
private theorem p12252275897 : Nat.Prime 12252275897 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (7, 1), (571, 1), (383171, 1)]) (.cons p2 (.cons p7 (.cons p571 (.cons p383171 .nil)))) (by decide +kernel)
private theorem p13567 : Nat.Prime 13567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7283 : Nat.Prime 7283 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (331, 1)]) (.cons p2 (.cons p11 (.cons p331 .nil))) (by decide +kernel)
private theorem p451547 : Nat.Prime 451547 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (7283, 1)]) (.cons p2 (.cons p31 (.cons p7283 .nil))) (by decide +kernel)
private theorem p12252276299 : Nat.Prime 12252276299 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13567, 1), (451547, 1)]) (.cons p2 (.cons p13567 (.cons p451547 .nil))) (by decide +kernel)
private theorem row27671 : Covered 27671 27672 :=
  one (certified_pair (j:=27671) (d:=201) p12252275897 p12252276299 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p226910389 : Nat.Prime 226910389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (617, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p617 (.cons p1613 .nil))))) (by decide +kernel)
private theorem p12253161007 : Nat.Prime 12253161007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (226910389, 1)]) (.cons p2 (.cons p3 (.cons p226910389 .nil))) (by decide +kernel)
private theorem p4345093 : Nat.Prime 4345093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (137, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p881 .nil)))) (by decide +kernel)
private theorem p12253162261 : Nat.Prime 12253162261 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (4345093, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p4345093 .nil))))) (by decide +kernel)
private theorem row27672 : Covered 27672 27673 :=
  one (certified_pair (j:=27672) (d:=627) p12253161007 p12253162261 (by decide +kernel))
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6197 : Nat.Prime 6197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1549, 1)]) (.cons p2 (.cons p1549 .nil)) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p35311 : Nat.Prime 35311 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p107 .nil))))) (by decide +kernel)
private theorem p12254046953 : Nat.Prime 12254046953 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (6197, 1), (35311, 1)]) (.cons p2 (.cons p7 (.cons p6197 (.cons p35311 .nil)))) (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5717 : Nat.Prime 5717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1)]) (.cons p2 (.cons p1429 .nil)) (by decide +kernel)
private theorem p80039 : Nat.Prime 80039 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (5717, 1)]) (.cons p2 (.cons p7 (.cons p5717 .nil))) (by decide +kernel)
private theorem p160079 : Nat.Prime 160079 :=
  certified_prime (a:=17) (f:=[(2, 1), (80039, 1)]) (.cons p2 (.cons p80039 .nil)) (by decide +kernel)
private theorem p12254047451 : Nat.Prime 12254047451 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (1531, 1), (160079, 1)]) (.cons p2 (.cons p5 (.cons p1531 (.cons p160079 .nil)))) (by decide +kernel)
private theorem row27673 : Covered 27673 27674 :=
  one (certified_pair (j:=27673) (d:=249) p12254046953 p12254047451 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p322498217 : Nat.Prime 322498217 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (53, 1), (61, 1), (337, 1)]) (.cons p2 (.cons p37 (.cons p53 (.cons p61 (.cons p337 .nil))))) (by decide +kernel)
private theorem p12254932247 : Nat.Prime 12254932247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (322498217, 1)]) (.cons p2 (.cons p19 (.cons p322498217 .nil))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p17077 : Nat.Prime 17077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p9967 : Nat.Prime 9967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p151 .nil)))) (by decide +kernel)
private theorem p179407 : Nat.Prime 179407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (9967, 1)]) (.cons p2 (.cons p3 (.cons p9967 .nil))) (by decide +kernel)
private theorem p12254933357 : Nat.Prime 12254933357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17077, 1), (179407, 1)]) (.cons p2 (.cons p17077 (.cons p179407 .nil))) (by decide +kernel)
private theorem row27674 : Covered 27674 27675 :=
  one (certified_pair (j:=27674) (d:=555) p12254932247 p12254933357 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p12255818401 : Nat.Prime 12255818401 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 4), (5, 2), (7, 1), (41, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p659 .nil)))))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p765319 : Nat.Prime 765319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (229, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p557 .nil)))) (by decide +kernel)
private theorem p12255818467 : Nat.Prime 12255818467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (157, 1), (765319, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p157 (.cons p765319 .nil))))) (by decide +kernel)
private theorem row27675 : Covered 27675 27676 :=
  one (certified_pair (j:=27675) (d:=33) p12255818401 p12255818467 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p10493753 : Nat.Prime 10493753 :=
  certified_prime (a:=3) (f:=[(2, 3), (379, 1), (3461, 1)]) (.cons p2 (.cons p379 (.cons p3461 .nil))) (by decide +kernel)
private theorem p6128351753 : Nat.Prime 6128351753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (73, 1), (10493753, 1)]) (.cons p2 (.cons p73 (.cons p10493753 .nil))) (by decide +kernel)
private theorem p12256703507 : Nat.Prime 12256703507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6128351753, 1)]) (.cons p2 (.cons p6128351753 .nil)) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p7027927 : Nat.Prime 7027927 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (127, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p127 (.cons p401 .nil))))) (by decide +kernel)
private theorem p12256704689 : Nat.Prime 12256704689 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (109, 1), (7027927, 1)]) (.cons p2 (.cons p109 (.cons p7027927 .nil))) (by decide +kernel)
private theorem row27676 : Covered 27676 27677 :=
  one (certified_pair (j:=27676) (d:=591) p12256703507 p12256704689 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4622017 : Nat.Prime 4622017 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (19, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p181 .nil))))) (by decide +kernel)
private theorem p360517327 : Nat.Prime 360517327 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (4622017, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4622017 .nil)))) (by decide +kernel)
private theorem p12257589119 : Nat.Prime 12257589119 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (17, 1), (360517327, 1)]) (.cons p2 (.cons p17 (.cons p360517327 .nil))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p12257590469 : Nat.Prime 12257590469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (199, 1), (607, 1), (1103, 1)]) (.cons p2 (.cons p23 (.cons p199 (.cons p607 (.cons p1103 .nil))))) (by decide +kernel)
private theorem row27677 : Covered 27677 27678 :=
  one (certified_pair (j:=27677) (d:=675) p12257589119 p12257590469 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p30319 : Nat.Prime 30319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p163 .nil)))) (by decide +kernel)
private theorem p667019 : Nat.Prime 667019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (30319, 1)]) (.cons p2 (.cons p11 (.cons p30319 .nil))) (by decide +kernel)
private theorem p12258475183 : Nat.Prime 12258475183 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (1021, 1), (667019, 1)]) (.cons p2 (.cons p3 (.cons p1021 (.cons p667019 .nil)))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p13259 : Nat.Prime 13259 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (947, 1)]) (.cons p2 (.cons p7 (.cons p947 .nil))) (by decide +kernel)
private theorem p12258475861 : Nat.Prime 12258475861 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (811, 1), (13259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p811 (.cons p13259 .nil)))))) (by decide +kernel)
private theorem row27678 : Covered 27678 27679 :=
  one (certified_pair (j:=27678) (d:=339) p12258475183 p12258475861 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p38821 : Nat.Prime 38821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p647 .nil)))) (by decide +kernel)
private theorem p360569449 : Nat.Prime 360569449 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (43, 1), (38821, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p38821 .nil)))) (by decide +kernel)
private theorem p12259361267 : Nat.Prime 12259361267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (360569449, 1)]) (.cons p2 (.cons p17 (.cons p360569449 .nil))) (by decide +kernel)
private theorem p12259361297 : Nat.Prime 12259361297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (61, 1), (97, 1), (1423, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p61 (.cons p97 (.cons p1423 .nil)))))) (by decide +kernel)
private theorem row27679 : Covered 27679 27680 :=
  one (certified_pair (j:=27679) (d:=15) p12259361267 p12259361297 (by decide +kernel))
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p56093 : Nat.Prime 56093 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (379, 1)]) (.cons p2 (.cons p37 (.cons p379 .nil))) (by decide +kernel)
private theorem p12260247011 : Nat.Prime 12260247011 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (1987, 1), (56093, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1987 (.cons p56093 .nil))))) (by decide +kernel)
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p12260247137 : Nat.Prime 12260247137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (17, 1), (4591, 1), (4909, 1)]) (.cons p2 (.cons p17 (.cons p4591 (.cons p4909 .nil)))) (by decide +kernel)
private theorem row27680 : Covered 27680 27681 :=
  one (certified_pair (j:=27680) (d:=63) p12260247011 p12260247137 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p167009 : Nat.Prime 167009 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (307, 1)]) (.cons p2 (.cons p17 (.cons p307 .nil))) (by decide +kernel)
private theorem p291931733 : Nat.Prime 291931733 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (167009, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p167009 .nil)))) (by decide +kernel)
private theorem p12261132787 : Nat.Prime 12261132787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (291931733, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p291931733 .nil)))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p12261133009 : Nat.Prime 12261133009 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 2), (307, 1), (337, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p337 (.cons p823 .nil))))) (by decide +kernel)
private theorem row27681 : Covered 27681 27682 :=
  one (certified_pair (j:=27681) (d:=111) p12261132787 p12261133009 (by decide +kernel))
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p12262017917 : Nat.Prime 12262017917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (29, 1), (2113, 1), (2633, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p2113 (.cons p2633 .nil))))) (by decide +kernel)
private theorem p109453 : Nat.Prime 109453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1303 .nil)))) (by decide +kernel)
private theorem p12262019591 : Nat.Prime 12262019591 :=
  certified_prime_with_fuel (fuel:=34) (a:=31) (f:=[(2, 1), (5, 1), (17, 1), (659, 1), (109453, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p659 (.cons p109453 .nil))))) (by decide +kernel)
private theorem row27682 : Covered 27682 27683 :=
  one (certified_pair (j:=27682) (d:=837) p12262017917 p12262019591 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p67559 : Nat.Prime 67559 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (1987, 1)]) (.cons p2 (.cons p17 (.cons p1987 .nil))) (by decide +kernel)
private theorem p12262904327 : Nat.Prime 12262904327 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (47, 1), (1931, 1), (67559, 1)]) (.cons p2 (.cons p47 (.cons p1931 (.cons p67559 .nil)))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p559133 : Nat.Prime 559133 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (1051, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p12262904957 : Nat.Prime 12262904957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5483, 1), (559133, 1)]) (.cons p2 (.cons p5483 (.cons p559133 .nil))) (by decide +kernel)
private theorem row27683 : Covered 27683 27684 :=
  one (certified_pair (j:=27683) (d:=315) p12262904327 p12262904957 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p7499 : Nat.Prime 7499 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p23 (.cons p163 .nil))) (by decide +kernel)
private theorem p12263789611 : Nat.Prime 12263789611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 5), (5, 1), (673, 1), (7499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p673 (.cons p7499 .nil))))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p999983 : Nat.Prime 999983 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (6329, 1)]) (.cons p2 (.cons p79 (.cons p6329 .nil))) (by decide +kernel)
private theorem p12263791513 : Nat.Prime 12263791513 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (73, 1), (999983, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p999983 .nil))))) (by decide +kernel)
private theorem row27684 : Covered 27684 27685 :=
  one (certified_pair (j:=27684) (d:=951) p12263789611 p12263791513 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p8377511 : Nat.Prime 8377511 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (827, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p827 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p50265067 : Nat.Prime 50265067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (8377511, 1)]) (.cons p2 (.cons p3 (.cons p8377511 .nil))) (by decide +kernel)
private theorem p12264676349 : Nat.Prime 12264676349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (50265067, 1)]) (.cons p2 (.cons p61 (.cons p50265067 .nil))) (by decide +kernel)
private theorem p9305521 : Nat.Prime 9305521 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (29, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p191 .nil)))))) (by decide +kernel)
private theorem p12264676679 : Nat.Prime 12264676679 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (659, 1), (9305521, 1)]) (.cons p2 (.cons p659 (.cons p9305521 .nil))) (by decide +kernel)
private theorem row27685 : Covered 27685 27686 :=
  one (certified_pair (j:=27685) (d:=165) p12264676349 p12264676679 (by decide +kernel))
private theorem p7951 : Nat.Prime 7951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p385661 : Nat.Prime 385661 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (1753, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1753 .nil)))) (by decide +kernel)
private theorem p6132781223 : Nat.Prime 6132781223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7951, 1), (385661, 1)]) (.cons p2 (.cons p7951 (.cons p385661 .nil))) (by decide +kernel)
private theorem p12265562447 : Nat.Prime 12265562447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6132781223, 1)]) (.cons p2 (.cons p6132781223 .nil)) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p161627 : Nat.Prime 161627 :=
  certified_prime (a:=2) (f:=[(2, 1), (211, 1), (383, 1)]) (.cons p2 (.cons p211 (.cons p383 .nil))) (by decide +kernel)
private theorem p969763 : Nat.Prime 969763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (161627, 1)]) (.cons p2 (.cons p3 (.cons p161627 .nil))) (by decide +kernel)
private theorem p98915827 : Nat.Prime 98915827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (969763, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p969763 .nil)))) (by decide +kernel)
private theorem p12265562549 : Nat.Prime 12265562549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (98915827, 1)]) (.cons p2 (.cons p31 (.cons p98915827 .nil))) (by decide +kernel)
private theorem row27686 : Covered 27686 27687 :=
  one (certified_pair (j:=27686) (d:=51) p12265562447 p12265562549 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p43669 : Nat.Prime 43669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1213, 1)]) (.cons p2 (.cons p3 (.cons p1213 .nil))) (by decide +kernel)
private theorem p13275377 : Nat.Prime 13275377 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (43669, 1)]) (.cons p2 (.cons p19 (.cons p43669 .nil))) (by decide +kernel)
private theorem p12266448349 : Nat.Prime 12266448349 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (13275377, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13275377 .nil))))) (by decide +kernel)
private theorem p36229 : Nat.Prime 36229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3019, 1)]) (.cons p2 (.cons p3 (.cons p3019 .nil))) (by decide +kernel)
private theorem p362291 : Nat.Prime 362291 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (36229, 1)]) (.cons p2 (.cons p5 (.cons p36229 .nil))) (by decide +kernel)
private theorem p12266448679 : Nat.Prime 12266448679 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (19, 1), (362291, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p362291 .nil))))) (by decide +kernel)
private theorem row27687 : Covered 27687 27688 :=
  one (certified_pair (j:=27687) (d:=165) p12266448349 p12266448679 (by decide +kernel))
private theorem p226001 : Nat.Prime 226001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 3), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p53336237 : Nat.Prime 53336237 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (226001, 1)]) (.cons p2 (.cons p59 (.cons p226001 .nil))) (by decide +kernel)
private theorem p12267334511 : Nat.Prime 12267334511 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (23, 1), (53336237, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p53336237 .nil)))) (by decide +kernel)
private theorem p27689 : Nat.Prime 27689 :=
  certified_prime (a:=3) (f:=[(2, 3), (3461, 1)]) (.cons p2 (.cons p3461 .nil)) (by decide +kernel)
private theorem p235910281 : Nat.Prime 235910281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (71, 1), (27689, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p27689 .nil))))) (by decide +kernel)
private theorem p12267334613 : Nat.Prime 12267334613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (235910281, 1)]) (.cons p2 (.cons p13 (.cons p235910281 .nil))) (by decide +kernel)
private theorem row27688 : Covered 27688 27689 :=
  one (certified_pair (j:=27688) (d:=51) p12267334511 p12267334613 (by decide +kernel))
private theorem p5647 : Nat.Prime 5647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p941 .nil))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p7759 : Nat.Prime 7759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p438150731 : Nat.Prime 438150731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (5647, 1), (7759, 1)]) (.cons p2 (.cons p5 (.cons p5647 (.cons p7759 .nil)))) (by decide +kernel)
private theorem p876301463 : Nat.Prime 876301463 :=
  certified_prime (a:=5) (f:=[(2, 1), (438150731, 1)]) (.cons p2 (.cons p438150731 .nil)) (by decide +kernel)
private theorem p12268220483 : Nat.Prime 12268220483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (876301463, 1)]) (.cons p2 (.cons p7 (.cons p876301463 .nil))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p12268220801 : Nat.Prime 12268220801 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (5, 2), (11, 1), (167, 1), (2087, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p167 (.cons p2087 .nil))))) (by decide +kernel)
private theorem row27689 : Covered 27689 27690 :=
  one (certified_pair (j:=27689) (d:=159) p12268220483 p12268220801 (by decide +kernel))
private theorem p2044851121 : Nat.Prime 2044851121 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (5, 1), (13, 1), (17, 1), (71, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p71 (.cons p181 .nil))))))) (by decide +kernel)
private theorem p12269106727 : Nat.Prime 12269106727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2044851121, 1)]) (.cons p2 (.cons p3 (.cons p2044851121 .nil))) (by decide +kernel)
private theorem p230017 : Nat.Prime 230017 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p599 .nil))) (by decide +kernel)
private theorem p12269106781 : Nat.Prime 12269106781 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (127, 1), (230017, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p127 (.cons p230017 .nil)))))) (by decide +kernel)
private theorem row27690 : Covered 27690 27691 :=
  one (certified_pair (j:=27690) (d:=27) p12269106727 p12269106781 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p30674981 : Nat.Prime 30674981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (113, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p113 (.cons p277 .nil))))) (by decide +kernel)
private theorem p1533749051 : Nat.Prime 1533749051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (30674981, 1)]) (.cons p2 (.cons p5 (.cons p30674981 .nil))) (by decide +kernel)
private theorem p12269992409 : Nat.Prime 12269992409 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1533749051, 1)]) (.cons p2 (.cons p1533749051 .nil)) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1978393 : Nat.Prime 1978393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (17, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p373 .nil))))) (by decide +kernel)
private theorem p12269993387 : Nat.Prime 12269993387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (443, 1), (1978393, 1)]) (.cons p2 (.cons p7 (.cons p443 (.cons p1978393 .nil)))) (by decide +kernel)
private theorem row27691 : Covered 27691 27692 :=
  one (certified_pair (j:=27691) (d:=489) p12269992409 p12269993387 (by decide +kernel))
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p149791 : Nat.Prime 149791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (4993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4993 .nil)))) (by decide +kernel)
private theorem p1533859841 : Nat.Prime 1533859841 :=
  certified_prime (a:=3) (f:=[(2, 11), (5, 1), (149791, 1)]) (.cons p2 (.cons p5 (.cons p149791 .nil))) (by decide +kernel)
private theorem p12270878729 : Nat.Prime 12270878729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1533859841, 1)]) (.cons p2 (.cons p1533859841 .nil)) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p13081961 : Nat.Prime 13081961 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (359, 1), (911, 1)]) (.cons p2 (.cons p5 (.cons p359 (.cons p911 .nil)))) (by decide +kernel)
private theorem p12270879419 : Nat.Prime 12270879419 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (67, 1), (13081961, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p13081961 .nil)))) (by decide +kernel)
private theorem row27692 : Covered 27692 27693 :=
  one (certified_pair (j:=27692) (d:=345) p12270878729 p12270879419 (by decide +kernel))
private theorem p34939 : Nat.Prime 34939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (647, 1)]) (.cons p2 (.cons p3 (.cons p647 .nil))) (by decide +kernel)
private theorem p12271764727 : Nat.Prime 12271764727 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (13, 1), (19, 1), (79, 1), (34939, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p79 (.cons p34939 .nil)))))) (by decide +kernel)
private theorem p1162099 : Nat.Prime 1162099 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p401 .nil))))) (by decide +kernel)
private theorem p46483961 : Nat.Prime 46483961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1162099, 1)]) (.cons p2 (.cons p5 (.cons p1162099 .nil))) (by decide +kernel)
private theorem p92967923 : Nat.Prime 92967923 :=
  certified_prime (a:=2) (f:=[(2, 1), (46483961, 1)]) (.cons p2 (.cons p46483961 .nil)) (by decide +kernel)
private theorem p12271765837 : Nat.Prime 12271765837 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (92967923, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p92967923 .nil)))) (by decide +kernel)
private theorem row27693 : Covered 27693 27694 :=
  one (certified_pair (j:=27693) (d:=555) p12271764727 p12271765837 (by decide +kernel))
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p17707 : Nat.Prime 17707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p227 .nil)))) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p28879 : Nat.Prime 28879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4813, 1)]) (.cons p2 (.cons p3 (.cons p4813 .nil))) (by decide +kernel)
private theorem p3068162719 : Nat.Prime 3068162719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17707, 1), (28879, 1)]) (.cons p2 (.cons p3 (.cons p17707 (.cons p28879 .nil)))) (by decide +kernel)
private theorem p12272650877 : Nat.Prime 12272650877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3068162719, 1)]) (.cons p2 (.cons p3068162719 .nil)) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p2283709 : Nat.Prime 2283709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (31, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p877 .nil))))) (by decide +kernel)
private theorem p12272652167 : Nat.Prime 12272652167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (2687, 1), (2283709, 1)]) (.cons p2 (.cons p2687 (.cons p2283709 .nil))) (by decide +kernel)
private theorem row27694 : Covered 27694 27695 :=
  one (certified_pair (j:=27694) (d:=645) p12272650877 p12272652167 (by decide +kernel))
private theorem p9588701 : Nat.Prime 9588701 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 2), (11, 1), (23, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p379 .nil))))) (by decide +kernel)
private theorem p76709609 : Nat.Prime 76709609 :=
  certified_prime (a:=3) (f:=[(2, 3), (9588701, 1)]) (.cons p2 (.cons p9588701 .nil)) (by decide +kernel)
private theorem p153419219 : Nat.Prime 153419219 :=
  certified_prime (a:=2) (f:=[(2, 1), (76709609, 1)]) (.cons p2 (.cons p76709609 .nil)) (by decide +kernel)
private theorem p306838439 : Nat.Prime 306838439 :=
  certified_prime (a:=13) (f:=[(2, 1), (153419219, 1)]) (.cons p2 (.cons p153419219 .nil)) (by decide +kernel)
private theorem p613676879 : Nat.Prime 613676879 :=
  certified_prime (a:=7) (f:=[(2, 1), (306838439, 1)]) (.cons p2 (.cons p306838439 .nil)) (by decide +kernel)
private theorem p12273537581 : Nat.Prime 12273537581 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 1), (613676879, 1)]) (.cons p2 (.cons p5 (.cons p613676879 .nil))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p481693 : Nat.Prime 481693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (137, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p293 .nil)))) (by decide +kernel)
private theorem p33718511 : Nat.Prime 33718511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (481693, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p481693 .nil)))) (by decide +kernel)
private theorem p6136769003 : Nat.Prime 6136769003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (33718511, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p33718511 .nil)))) (by decide +kernel)
private theorem p12273538007 : Nat.Prime 12273538007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6136769003, 1)]) (.cons p2 (.cons p6136769003 .nil)) (by decide +kernel)
private theorem row27695 : Covered 27695 27696 :=
  one (certified_pair (j:=27695) (d:=213) p12273537581 p12273538007 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p66541 : Nat.Prime 66541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1109 .nil)))) (by decide +kernel)
private theorem p2794723 : Nat.Prime 2794723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (66541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p66541 .nil)))) (by decide +kernel)
private theorem p33536677 : Nat.Prime 33536677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2794723, 1)]) (.cons p2 (.cons p3 (.cons p2794723 .nil))) (by decide +kernel)
private theorem p12274423783 : Nat.Prime 12274423783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (61, 1), (33536677, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p33536677 .nil)))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1022868701 : Nat.Prime 1022868701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (37, 1), (73, 1), (541, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p73 (.cons p541 .nil)))))) (by decide +kernel)
private theorem p12274424413 : Nat.Prime 12274424413 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 2), (3, 1), (1022868701, 1)]) (.cons p2 (.cons p3 (.cons p1022868701 .nil))) (by decide +kernel)
private theorem row27696 : Covered 27696 27697 :=
  one (certified_pair (j:=27696) (d:=315) p12274423783 p12274424413 (by decide +kernel))
private theorem p5683 : Nat.Prime 5683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p409177 : Nat.Prime 409177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (5683, 1)]) (.cons p2 (.cons p3 (.cons p5683 .nil))) (by decide +kernel)
private theorem p122753101 : Nat.Prime 122753101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (409177, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p409177 .nil)))) (by decide +kernel)
private theorem p12275310101 : Nat.Prime 12275310101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (122753101, 1)]) (.cons p2 (.cons p5 (.cons p122753101 .nil))) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p24029 : Nat.Prime 24029 :=
  certified_prime (a:=2) (f:=[(2, 2), (6007, 1)]) (.cons p2 (.cons p6007 .nil)) (by decide +kernel)
private theorem p12275310767 : Nat.Prime 12275310767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (73, 1), (3499, 1), (24029, 1)]) (.cons p2 (.cons p73 (.cons p3499 (.cons p24029 .nil)))) (by decide +kernel)
private theorem row27697 : Covered 27697 27698 :=
  one (certified_pair (j:=27697) (d:=333) p12275310101 p12275310767 (by decide +kernel))
private theorem p351391 : Nat.Prime 351391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p12276195977 : Nat.Prime 12276195977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (397, 1), (351391, 1)]) (.cons p2 (.cons p11 (.cons p397 (.cons p351391 .nil)))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p12276197627 : Nat.Prime 12276197627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (191, 1), (487, 1), (857, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p191 (.cons p487 (.cons p857 .nil)))))) (by decide +kernel)
private theorem row27698 : Covered 27698 27699 :=
  one (certified_pair (j:=27698) (d:=825) p12276195977 p12276197627 (by decide +kernel))
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p2046180421 : Nat.Prime 2046180421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (31, 2), (3943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p3943 .nil))))) (by decide +kernel)
private theorem p12277082527 : Nat.Prime 12277082527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2046180421, 1)]) (.cons p2 (.cons p3 (.cons p2046180421 .nil))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p21911 : Nat.Prime 21911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p12277083877 : Nat.Prime 12277083877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (881, 1), (21911, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p881 (.cons p21911 .nil))))) (by decide +kernel)
private theorem row27699 : Covered 27699 27700 :=
  one (certified_pair (j:=27699) (d:=675) p12277082527 p12277083877 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p213887 : Nat.Prime 213887 :=
  certified_prime (a:=5) (f:=[(2, 1), (229, 1), (467, 1)]) (.cons p2 (.cons p229 (.cons p467 .nil))) (by decide +kernel)
private theorem p12277969349 : Nat.Prime 12277969349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (113, 1), (127, 1), (213887, 1)]) (.cons p2 (.cons p113 (.cons p127 (.cons p213887 .nil)))) (by decide +kernel)
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p965401 : Nat.Prime 965401 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 2), (1609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1609 .nil)))) (by decide +kernel)
private theorem p12277969919 : Nat.Prime 12277969919 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (6359, 1), (965401, 1)]) (.cons p2 (.cons p6359 (.cons p965401 .nil))) (by decide +kernel)
private theorem row27700 : Covered 27700 27701 :=
  one (certified_pair (j:=27700) (d:=285) p12277969349 p12277969919 (by decide +kernel))
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p403061 : Nat.Prime 403061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (2879, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2879 .nil)))) (by decide +kernel)
private theorem p3224489 : Nat.Prime 3224489 :=
  certified_prime (a:=3) (f:=[(2, 3), (403061, 1)]) (.cons p2 (.cons p403061 .nil)) (by decide +kernel)
private theorem p6448979 : Nat.Prime 6448979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3224489, 1)]) (.cons p2 (.cons p3224489 .nil)) (by decide +kernel)
private theorem p12278856017 : Nat.Prime 12278856017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (17, 1), (6448979, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p6448979 .nil)))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p104917 : Nat.Prime 104917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1249 .nil)))) (by decide +kernel)
private theorem p12278856179 : Nat.Prime 12278856179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (163, 1), (359, 1), (104917, 1)]) (.cons p2 (.cons p163 (.cons p359 (.cons p104917 .nil)))) (by decide +kernel)
private theorem row27701 : Covered 27701 27702 :=
  one (certified_pair (j:=27701) (d:=81) p12278856017 p12278856179 (by decide +kernel))
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p9337 : Nat.Prime 9337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p389 .nil))) (by decide +kernel)
private theorem p12279742291 : Nat.Prime 12279742291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (4871, 1), (9337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4871 (.cons p9337 .nil))))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8287 : Nat.Prime 8287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p30871 : Nat.Prime 30871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p12279742897 : Nat.Prime 12279742897 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (8287, 1), (30871, 1)]) (.cons p2 (.cons p3 (.cons p8287 (.cons p30871 .nil)))) (by decide +kernel)
private theorem row27702 : Covered 27702 27703 :=
  one (certified_pair (j:=27702) (d:=303) p12279742291 p12279742897 (by decide +kernel))
private theorem p8681 : Nat.Prime 8681 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1535078593 : Nat.Prime 1535078593 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (307, 1), (8681, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p8681 .nil)))) (by decide +kernel)
private theorem p6140314373 : Nat.Prime 6140314373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1535078593, 1)]) (.cons p2 (.cons p1535078593 .nil)) (by decide +kernel)
private theorem p12280628747 : Nat.Prime 12280628747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6140314373, 1)]) (.cons p2 (.cons p6140314373 .nil)) (by decide +kernel)
private theorem p11801 : Nat.Prime 11801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p354031 : Nat.Prime 354031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11801 .nil)))) (by decide +kernel)
private theorem p5664497 : Nat.Prime 5664497 :=
  certified_prime (a:=3) (f:=[(2, 4), (354031, 1)]) (.cons p2 (.cons p354031 .nil)) (by decide +kernel)
private theorem p12280629497 : Nat.Prime 12280629497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (271, 1), (5664497, 1)]) (.cons p2 (.cons p271 (.cons p5664497 .nil))) (by decide +kernel)
private theorem row27703 : Covered 27703 27704 :=
  one (certified_pair (j:=27703) (d:=375) p12280628747 p12280629497 (by decide +kernel))
private theorem p4261 : Nat.Prime 4261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p349403 : Nat.Prime 349403 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (4261, 1)]) (.cons p2 (.cons p41 (.cons p4261 .nil))) (by decide +kernel)
private theorem p12281515451 : Nat.Prime 12281515451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (19, 1), (37, 1), (349403, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p37 (.cons p349403 .nil))))) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p33487 : Nat.Prime 33487 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5581, 1)]) (.cons p2 (.cons p3 (.cons p5581 .nil))) (by decide +kernel)
private theorem p133949 : Nat.Prime 133949 :=
  certified_prime (a:=2) (f:=[(2, 2), (33487, 1)]) (.cons p2 (.cons p33487 .nil)) (by decide +kernel)
private theorem p12281515913 : Nat.Prime 12281515913 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (73, 1), (157, 1), (133949, 1)]) (.cons p2 (.cons p73 (.cons p157 (.cons p133949 .nil)))) (by decide +kernel)
private theorem row27704 : Covered 27704 27705 :=
  one (certified_pair (j:=27704) (d:=231) p12281515451 p12281515913 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p177913 : Nat.Prime 177913 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 .nil)))) (by decide +kernel)
private theorem p12282401869 : Nat.Prime 12282401869 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (523, 1), (177913, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p523 (.cons p177913 .nil))))) (by decide +kernel)
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p6719 : Nat.Prime 6719 :=
  certified_prime (a:=11) (f:=[(2, 1), (3359, 1)]) (.cons p2 (.cons p3359 .nil)) (by decide +kernel)
private theorem p725653 : Nat.Prime 725653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (6719, 1)]) (.cons p2 (.cons p3 (.cons p6719 .nil))) (by decide +kernel)
private theorem p12282402679 : Nat.Prime 12282402679 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (31, 1), (725653, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 (.cons p725653 .nil)))))) (by decide +kernel)
private theorem row27705 : Covered 27705 27706 :=
  one (certified_pair (j:=27705) (d:=405) p12282401869 p12282402679 (by decide +kernel))
private theorem p77167 : Nat.Prime 77167 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 3), (1429, 1)]) (.cons p2 (.cons p3 (.cons p1429 .nil))) (by decide +kernel)
private theorem p79589 : Nat.Prime 79589 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (197, 1)]) (.cons p2 (.cons p101 (.cons p197 .nil))) (by decide +kernel)
private theorem p12283288727 : Nat.Prime 12283288727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (77167, 1), (79589, 1)]) (.cons p2 (.cons p77167 (.cons p79589 .nil))) (by decide +kernel)
private theorem p4813201 : Nat.Prime 4813201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 2), (7, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p191 .nil))))) (by decide +kernel)
private theorem p105890423 : Nat.Prime 105890423 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4813201, 1)]) (.cons p2 (.cons p11 (.cons p4813201 .nil))) (by decide +kernel)
private theorem p12283289069 : Nat.Prime 12283289069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (105890423, 1)]) (.cons p2 (.cons p29 (.cons p105890423 .nil))) (by decide +kernel)
private theorem row27706 : Covered 27706 27707 :=
  one (certified_pair (j:=27706) (d:=171) p12283288727 p12283289069 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p82499 : Nat.Prime 82499 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (19, 1), (167, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p167 .nil)))) (by decide +kernel)
private theorem p164999 : Nat.Prime 164999 :=
  certified_prime (a:=7) (f:=[(2, 1), (82499, 1)]) (.cons p2 (.cons p82499 .nil)) (by decide +kernel)
private theorem p12284175551 : Nat.Prime 12284175551 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (1489, 1), (164999, 1)]) (.cons p2 (.cons p5 (.cons p1489 (.cons p164999 .nil)))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p12284175557 : Nat.Prime 12284175557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (151, 2), (367, 2)]) (.cons p2 (.cons p151 (.cons p367 .nil))) (by decide +kernel)
private theorem row27707 : Covered 27707 27708 :=
  one (certified_pair (j:=27707) (d:=3) p12284175551 p12284175557 (by decide +kernel))
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p223381 : Nat.Prime 223381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p73 .nil))))) (by decide +kernel)
private theorem p2047510247 : Nat.Prime 2047510247 :=
  certified_prime (a:=5) (f:=[(2, 1), (4583, 1), (223381, 1)]) (.cons p2 (.cons p4583 (.cons p223381 .nil))) (by decide +kernel)
private theorem p12285061483 : Nat.Prime 12285061483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2047510247, 1)]) (.cons p2 (.cons p3 (.cons p2047510247 .nil))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p12285063001 : Nat.Prime 12285063001 :=
  certified_prime_with_fuel (fuel:=34) (a:=46) (f:=[(2, 3), (3, 2), (5, 3), (7, 1), (109, 1), (1789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p109 (.cons p1789 .nil)))))) (by decide +kernel)
private theorem row27708 : Covered 27708 27709 :=
  one (certified_pair (j:=27708) (d:=759) p12285061483 p12285063001 (by decide +kernel))
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p2694287 : Nat.Prime 2694287 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (223, 1), (863, 1)]) (.cons p2 (.cons p7 (.cons p223 (.cons p863 .nil)))) (by decide +kernel)
private theorem p307148719 : Nat.Prime 307148719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (2694287, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2694287 .nil)))) (by decide +kernel)
private theorem p12285948761 : Nat.Prime 12285948761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (307148719, 1)]) (.cons p2 (.cons p5 (.cons p307148719 .nil))) (by decide +kernel)
private theorem p211433 : Nat.Prime 211433 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (19, 1), (107, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p107 .nil)))) (by decide +kernel)
private theorem p30869219 : Nat.Prime 30869219 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (211433, 1)]) (.cons p2 (.cons p73 (.cons p211433 .nil))) (by decide +kernel)
private theorem p12285949163 : Nat.Prime 12285949163 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (199, 1), (30869219, 1)]) (.cons p2 (.cons p199 (.cons p30869219 .nil))) (by decide +kernel)
private theorem row27709 : Covered 27709 27710 :=
  one (certified_pair (j:=27709) (d:=201) p12285948761 p12285949163 (by decide +kernel))
private theorem p219251 : Nat.Prime 219251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (877, 1)]) (.cons p2 (.cons p5 (.cons p877 .nil))) (by decide +kernel)
private theorem p1315507 : Nat.Prime 1315507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (219251, 1)]) (.cons p2 (.cons p3 (.cons p219251 .nil))) (by decide +kernel)
private theorem p12286835381 : Nat.Prime 12286835381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (467, 1), (1315507, 1)]) (.cons p2 (.cons p5 (.cons p467 (.cons p1315507 .nil)))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p12286836047 : Nat.Prime 12286836047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (491, 1), (2791, 1), (4483, 1)]) (.cons p2 (.cons p491 (.cons p2791 (.cons p4483 .nil)))) (by decide +kernel)
private theorem row27710 : Covered 27710 27711 :=
  one (certified_pair (j:=27710) (d:=333) p12286835381 p12286836047 (by decide +kernel))
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p56783 : Nat.Prime 56783 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (29, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p89 .nil)))) (by decide +kernel)
private theorem p113567 : Nat.Prime 113567 :=
  certified_prime (a:=5) (f:=[(2, 1), (56783, 1)]) (.cons p2 (.cons p56783 .nil)) (by decide +kernel)
private theorem p12287722267 : Nat.Prime 12287722267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (6011, 1), (113567, 1)]) (.cons p2 (.cons p3 (.cons p6011 (.cons p113567 .nil)))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p1350893 : Nat.Prime 1350893 :=
  certified_prime (a:=2) (f:=[(2, 2), (457, 1), (739, 1)]) (.cons p2 (.cons p457 (.cons p739 .nil))) (by decide +kernel)
private theorem p12287722729 : Nat.Prime 12287722729 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 1), (379, 1), (1350893, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p1350893 .nil)))) (by decide +kernel)
private theorem row27711 : Covered 27711 27712 :=
  one (certified_pair (j:=27711) (d:=231) p12287722267 p12287722729 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p160627 : Nat.Prime 160627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p12288608009 : Nat.Prime 12288608009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (73, 1), (131, 1), (160627, 1)]) (.cons p2 (.cons p73 (.cons p131 (.cons p160627 .nil)))) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p126551 : Nat.Prime 126551 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (2531, 1)]) (.cons p2 (.cons p5 (.cons p2531 .nil))) (by decide +kernel)
private theorem p5315143 : Nat.Prime 5315143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (126551, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p126551 .nil)))) (by decide +kernel)
private theorem p6144305309 : Nat.Prime 6144305309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 2), (5315143, 1)]) (.cons p2 (.cons p17 (.cons p5315143 .nil))) (by decide +kernel)
private theorem p12288610619 : Nat.Prime 12288610619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6144305309, 1)]) (.cons p2 (.cons p6144305309 .nil)) (by decide +kernel)
private theorem row27712 : Covered 27712 27713 :=
  one (certified_pair (j:=27712) (d:=1305) p12288608009 p12288610619 (by decide +kernel))
private theorem p32917 : Nat.Prime 32917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem p93337 : Nat.Prime 93337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3889, 1)]) (.cons p2 (.cons p3 (.cons p3889 .nil))) (by decide +kernel)
private theorem p12289496117 : Nat.Prime 12289496117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (32917, 1), (93337, 1)]) (.cons p2 (.cons p32917 (.cons p93337 .nil))) (by decide +kernel)
private theorem p21143 : Nat.Prime 21143 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (31, 2)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p20550997 : Nat.Prime 20550997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 5), (21143, 1)]) (.cons p2 (.cons p3 (.cons p21143 .nil))) (by decide +kernel)
private theorem p12289496207 : Nat.Prime 12289496207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (20550997, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p20550997 .nil)))) (by decide +kernel)
private theorem row27713 : Covered 27713 27714 :=
  one (certified_pair (j:=27713) (d:=45) p12289496117 p12289496207 (by decide +kernel))
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p333941 : Nat.Prime 333941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p283 .nil)))) (by decide +kernel)
private theorem p667883 : Nat.Prime 667883 :=
  certified_prime (a:=2) (f:=[(2, 1), (333941, 1)]) (.cons p2 (.cons p333941 .nil)) (by decide +kernel)
private theorem p12290382967 : Nat.Prime 12290382967 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (3067, 1), (667883, 1)]) (.cons p2 (.cons p3 (.cons p3067 (.cons p667883 .nil)))) (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p31036321 : Nat.Prime 31036321 :=
  certified_prime (a:=43) (f:=[(2, 5), (3, 2), (5, 1), (7, 1), (3079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3079 .nil))))) (by decide +kernel)
private theorem p12290383117 : Nat.Prime 12290383117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (31036321, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31036321 .nil)))) (by decide +kernel)
private theorem row27714 : Covered 27714 27715 :=
  one (certified_pair (j:=27714) (d:=75) p12290382967 p12290383117 (by decide +kernel))
private theorem p15598057 : Nat.Prime 15598057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (29, 1), (73, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 (.cons p307 .nil))))) (by decide +kernel)
private theorem p6145634459 : Nat.Prime 6145634459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (197, 1), (15598057, 1)]) (.cons p2 (.cons p197 (.cons p15598057 .nil))) (by decide +kernel)
private theorem p12291268919 : Nat.Prime 12291268919 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (6145634459, 1)]) (.cons p2 (.cons p6145634459 .nil)) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p280597 : Nat.Prime 280597 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (67, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p349 .nil)))) (by decide +kernel)
private theorem p12291270989 : Nat.Prime 12291270989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47, 1), (233, 1), (280597, 1)]) (.cons p2 (.cons p47 (.cons p233 (.cons p280597 .nil)))) (by decide +kernel)
private theorem row27715 : Covered 27715 27716 :=
  one (certified_pair (j:=27715) (d:=1035) p12291268919 p12291270989 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p6170761 : Nat.Prime 6170761 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (61, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p281 .nil))))) (by decide +kernel)
private theorem p3073038979 : Nat.Prime 3073038979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (6170761, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p6170761 .nil)))) (by decide +kernel)
private theorem p12292155917 : Nat.Prime 12292155917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3073038979, 1)]) (.cons p2 (.cons p3073038979 .nil)) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p12292157879 : Nat.Prime 12292157879 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (13, 3), (47, 1), (773, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p47 (.cons p773 .nil)))))) (by decide +kernel)
private theorem row27716 : Covered 27716 27717 :=
  one (certified_pair (j:=27716) (d:=981) p12292155917 p12292157879 (by decide +kernel))
private theorem p11783 : Nat.Prime 11783 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p43 (.cons p137 .nil))) (by decide +kernel)
private theorem p164963 : Nat.Prime 164963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11783, 1)]) (.cons p2 (.cons p7 (.cons p11783 .nil))) (by decide +kernel)
private theorem p113824471 : Nat.Prime 113824471 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (164963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p164963 .nil))))) (by decide +kernel)
private theorem p682946827 : Nat.Prime 682946827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113824471, 1)]) (.cons p2 (.cons p3 (.cons p113824471 .nil))) (by decide +kernel)
private theorem p12293042887 : Nat.Prime 12293042887 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (682946827, 1)]) (.cons p2 (.cons p3 (.cons p682946827 .nil))) (by decide +kernel)
private theorem p2561051 : Nat.Prime 2561051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (23, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p131 .nil))))) (by decide +kernel)
private theorem p204884081 : Nat.Prime 204884081 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (2561051, 1)]) (.cons p2 (.cons p5 (.cons p2561051 .nil))) (by decide +kernel)
private theorem p12293044861 : Nat.Prime 12293044861 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (204884081, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p204884081 .nil)))) (by decide +kernel)
private theorem row27717 : Covered 27717 27718 :=
  one (certified_pair (j:=27717) (d:=987) p12293042887 p12293044861 (by decide +kernel))
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p366983 : Nat.Prime 366983 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (2383, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2383 .nil)))) (by decide +kernel)
private theorem p12293930501 : Nat.Prime 12293930501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 3), (67, 1), (366983, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p366983 .nil)))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p11171 : Nat.Prime 11171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1117, 1)]) (.cons p2 (.cons p5 (.cons p1117 .nil))) (by decide +kernel)
private theorem p13421 : Nat.Prime 13421 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p12293931263 : Nat.Prime 12293931263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (11171, 1), (13421, 1)]) (.cons p2 (.cons p41 (.cons p11171 (.cons p13421 .nil)))) (by decide +kernel)
private theorem row27718 : Covered 27718 27719 :=
  one (certified_pair (j:=27718) (d:=381) p12293930501 p12293931263 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p10457 : Nat.Prime 10457 :=
  certified_prime (a:=3) (f:=[(2, 3), (1307, 1)]) (.cons p2 (.cons p1307 .nil)) (by decide +kernel)
private theorem p12294817751 : Nat.Prime 12294817751 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 3), (4703, 1), (10457, 1)]) (.cons p2 (.cons p5 (.cons p4703 (.cons p10457 .nil)))) (by decide +kernel)
private theorem p87991 : Nat.Prime 87991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p419 .nil))))) (by decide +kernel)
private theorem p1055893 : Nat.Prime 1055893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (87991, 1)]) (.cons p2 (.cons p3 (.cons p87991 .nil))) (by decide +kernel)
private theorem p12294818093 : Nat.Prime 12294818093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (71, 1), (1055893, 1)]) (.cons p2 (.cons p41 (.cons p71 (.cons p1055893 .nil)))) (by decide +kernel)
private theorem row27719 : Covered 27719 27720 :=
  one (certified_pair (j:=27719) (d:=171) p12294817751 p12294818093 (by decide +kernel))
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p83311 : Nat.Prime 83311 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (2777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2777 .nil)))) (by decide +kernel)
private theorem p12295703869 : Nat.Prime 12295703869 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (251, 1), (83311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p251 (.cons p83311 .nil))))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p10651 : Nat.Prime 10651 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p12295706119 : Nat.Prime 12295706119 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (181, 1), (1063, 1), (10651, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p1063 (.cons p10651 .nil))))) (by decide +kernel)
private theorem row27720 : Covered 27720 27721 :=
  one (certified_pair (j:=27720) (d:=1125) p12295703869 p12295706119 (by decide +kernel))
private theorem p851093 : Nat.Prime 851093 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (29, 2)]) (.cons p2 (.cons p11 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3074147917 : Nat.Prime 3074147917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1), (851093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p851093 .nil))))) (by decide +kernel)
private theorem p12296591669 : Nat.Prime 12296591669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3074147917, 1)]) (.cons p2 (.cons p3074147917 .nil)) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p12296592527 : Nat.Prime 12296592527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (719, 1), (2069, 1), (4133, 1)]) (.cons p2 (.cons p719 (.cons p2069 (.cons p4133 .nil)))) (by decide +kernel)
private theorem row27721 : Covered 27721 27722 :=
  one (certified_pair (j:=27721) (d:=429) p12296591669 p12296592527 (by decide +kernel))
private theorem p52543 : Nat.Prime 52543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p5851 : Nat.Prime 5851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p58511 : Nat.Prime 58511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (5851, 1)]) (.cons p2 (.cons p5 (.cons p5851 .nil))) (by decide +kernel)
private theorem p117023 : Nat.Prime 117023 :=
  certified_prime (a:=5) (f:=[(2, 1), (58511, 1)]) (.cons p2 (.cons p58511 .nil)) (by decide +kernel)
private theorem p12297478979 : Nat.Prime 12297478979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (52543, 1), (117023, 1)]) (.cons p2 (.cons p52543 (.cons p117023 .nil))) (by decide +kernel)
private theorem p200363 : Nat.Prime 200363 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (71, 1), (83, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p83 .nil)))) (by decide +kernel)
private theorem p12297479489 : Nat.Prime 12297479489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (7, 1), (137, 1), (200363, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p200363 .nil)))) (by decide +kernel)
private theorem row27722 : Covered 27722 27723 :=
  one (certified_pair (j:=27722) (d:=255) p12297478979 p12297479489 (by decide +kernel))
private theorem p11471 : Nat.Prime 11471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p22943 : Nat.Prime 22943 :=
  certified_prime (a:=5) (f:=[(2, 1), (11471, 1)]) (.cons p2 (.cons p11471 .nil)) (by decide +kernel)
private theorem p12298365721 : Nat.Prime 12298365721 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (1489, 1), (22943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1489 (.cons p22943 .nil))))) (by decide +kernel)
private theorem p324941 : Nat.Prime 324941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p211 .nil))))) (by decide +kernel)
private theorem p107880413 : Nat.Prime 107880413 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (324941, 1)]) (.cons p2 (.cons p83 (.cons p324941 .nil))) (by decide +kernel)
private theorem p12298367083 : Nat.Prime 12298367083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (107880413, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p107880413 .nil)))) (by decide +kernel)
private theorem row27723 : Covered 27723 27724 :=
  one (certified_pair (j:=27723) (d:=681) p12298365721 p12298367083 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p40093 : Nat.Prime 40093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p3367813 : Nat.Prime 3367813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (40093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p40093 .nil)))) (by decide +kernel)
private theorem p12299253077 : Nat.Prime 12299253077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (83, 1), (3367813, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p3367813 .nil)))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p47287 : Nat.Prime 47287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (37, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p71 .nil)))) (by decide +kernel)
private theorem p12299254127 : Nat.Prime 12299254127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (47, 1), (2767, 1), (47287, 1)]) (.cons p2 (.cons p47 (.cons p2767 (.cons p47287 .nil)))) (by decide +kernel)
private theorem row27724 : Covered 27724 27725 :=
  one (certified_pair (j:=27724) (d:=525) p12299253077 p12299254127 (by decide +kernel))
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p13729 : Nat.Prime 13729 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p12300140597 : Nat.Prime 12300140597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (67, 1), (3343, 1), (13729, 1)]) (.cons p2 (.cons p67 (.cons p3343 (.cons p13729 .nil)))) (by decide +kernel)
private theorem p10336253 : Nat.Prime 10336253 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (151, 1), (157, 1)]) (.cons p2 (.cons p109 (.cons p151 (.cons p157 .nil)))) (by decide +kernel)
private theorem p12300141071 : Nat.Prime 12300141071 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (10336253, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p10336253 .nil))))) (by decide +kernel)
private theorem row27725 : Covered 27725 27726 :=
  one (certified_pair (j:=27725) (d:=237) p12300140597 p12300141071 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p1597951 : Nat.Prime 1597951 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 2), (53, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p67 .nil))))) (by decide +kernel)
private theorem p12301026799 : Nat.Prime 12301026799 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1283, 1), (1597951, 1)]) (.cons p2 (.cons p3 (.cons p1283 (.cons p1597951 .nil)))) (by decide +kernel)
private theorem p130021 : Nat.Prime 130021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p197 .nil))))) (by decide +kernel)
private theorem p4680757 : Nat.Prime 4680757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (130021, 1)]) (.cons p2 (.cons p3 (.cons p130021 .nil))) (by decide +kernel)
private theorem p12301029397 : Nat.Prime 12301029397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (73, 1), (4680757, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p4680757 .nil)))) (by decide +kernel)
private theorem row27726 : Covered 27726 27727 :=
  one (certified_pair (j:=27726) (d:=1299) p12301026799 p12301029397 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12301914809 : Nat.Prime 12301914809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (37, 1), (97, 1), (229, 1), (1871, 1)]) (.cons p2 (.cons p37 (.cons p97 (.cons p229 (.cons p1871 .nil))))) (by decide +kernel)
private theorem p149393 : Nat.Prime 149393 :=
  certified_prime (a:=3) (f:=[(2, 4), (9337, 1)]) (.cons p2 (.cons p9337 .nil)) (by decide +kernel)
private theorem p12301915979 : Nat.Prime 12301915979 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (11, 1), (19, 1), (197, 1), (149393, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p197 (.cons p149393 .nil))))) (by decide +kernel)
private theorem row27727 : Covered 27727 27728 :=
  one (certified_pair (j:=27727) (d:=585) p12301914809 p12301915979 (by decide +kernel))
private theorem p13171 : Nat.Prime 13171 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p439 .nil)))) (by decide +kernel)
private theorem p368789 : Nat.Prime 368789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13171, 1)]) (.cons p2 (.cons p7 (.cons p13171 .nil))) (by decide +kernel)
private theorem p8850937 : Nat.Prime 8850937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (368789, 1)]) (.cons p2 (.cons p3 (.cons p368789 .nil))) (by decide +kernel)
private theorem p12302802431 : Nat.Prime 12302802431 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (139, 1), (8850937, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p8850937 .nil)))) (by decide +kernel)
private theorem p34457 : Nat.Prime 34457 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (73, 1)]) (.cons p2 (.cons p59 (.cons p73 .nil))) (by decide +kernel)
private theorem p161878987 : Nat.Prime 161878987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (29, 1), (34457, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p34457 .nil)))) (by decide +kernel)
private theorem p12302803013 : Nat.Prime 12302803013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (161878987, 1)]) (.cons p2 (.cons p19 (.cons p161878987 .nil))) (by decide +kernel)
private theorem row27728 : Covered 27728 27729 :=
  one (certified_pair (j:=27728) (d:=291) p12302802431 p12302803013 (by decide +kernel))
private theorem p9241 : Nat.Prime 9241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p170884573 : Nat.Prime 170884573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (67, 1), (9241, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67 (.cons p9241 .nil))))) (by decide +kernel)
private theorem p12303689257 : Nat.Prime 12303689257 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (170884573, 1)]) (.cons p2 (.cons p3 (.cons p170884573 .nil))) (by decide +kernel)
private theorem p17029 : Nat.Prime 17029 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12303690907 : Nat.Prime 12303690907 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (59, 1), (157, 1), (17029, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p157 (.cons p17029 .nil)))))) (by decide +kernel)
private theorem row27729 : Covered 27729 27730 :=
  one (certified_pair (j:=27729) (d:=825) p12303689257 p12303690907 (by decide +kernel))
private theorem p16001 : Nat.Prime 16001 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p32003 : Nat.Prime 32003 :=
  certified_prime (a:=2) (f:=[(2, 1), (16001, 1)]) (.cons p2 (.cons p16001 .nil)) (by decide +kernel)
private theorem p12304577447 : Nat.Prime 12304577447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (947, 1), (32003, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p947 (.cons p32003 .nil))))) (by decide +kernel)
private theorem p48731 : Nat.Prime 48731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p443 .nil)))) (by decide +kernel)
private theorem p12304577501 : Nat.Prime 12304577501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 4), (101, 1), (48731, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p48731 .nil)))) (by decide +kernel)
private theorem row27730 : Covered 27730 27731 :=
  one (certified_pair (j:=27730) (d:=27) p12304577447 p12304577501 (by decide +kernel))
private theorem p499897 : Nat.Prime 499897 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (53, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p131 .nil)))) (by decide +kernel)
private theorem p12305464553 : Nat.Prime 12305464553 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (181, 1), (499897, 1)]) (.cons p2 (.cons p17 (.cons p181 (.cons p499897 .nil)))) (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p90971 : Nat.Prime 90971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p827 .nil)))) (by decide +kernel)
private theorem p878961803 : Nat.Prime 878961803 :=
  certified_prime (a:=2) (f:=[(2, 1), (4831, 1), (90971, 1)]) (.cons p2 (.cons p4831 (.cons p90971 .nil))) (by decide +kernel)
private theorem p12305465243 : Nat.Prime 12305465243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (878961803, 1)]) (.cons p2 (.cons p7 (.cons p878961803 .nil))) (by decide +kernel)
private theorem row27731 : Covered 27731 27732 :=
  one (certified_pair (j:=27731) (d:=345) p12305464553 p12305465243 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p12306351301 : Nat.Prime 12306351301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1), (547, 1), (3947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p547 (.cons p3947 .nil)))))) (by decide +kernel)
private theorem p3089 : Nat.Prime 3089 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p166807 : Nat.Prime 166807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (3089, 1)]) (.cons p2 (.cons p3 (.cons p3089 .nil))) (by decide +kernel)
private theorem p70726169 : Nat.Prime 70726169 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (166807, 1)]) (.cons p2 (.cons p53 (.cons p166807 .nil))) (by decide +kernel)
private theorem p12306353407 : Nat.Prime 12306353407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (70726169, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p70726169 .nil)))) (by decide +kernel)
private theorem row27732 : Covered 27732 27733 :=
  one (certified_pair (j:=27732) (d:=1053) p12306351301 p12306353407 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p4637 : Nat.Prime 4637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p61 .nil))) (by decide +kernel)
private theorem p27823 : Nat.Prime 27823 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4637, 1)]) (.cons p2 (.cons p3 (.cons p4637 .nil))) (by decide +kernel)
private theorem p945983 : Nat.Prime 945983 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (27823, 1)]) (.cons p2 (.cons p17 (.cons p27823 .nil))) (by decide +kernel)
private theorem p12307238831 : Nat.Prime 12307238831 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 1), (5, 1), (1301, 1), (945983, 1)]) (.cons p2 (.cons p5 (.cons p1301 (.cons p945983 .nil)))) (by decide +kernel)
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p2154629 : Nat.Prime 2154629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (10993, 1)]) (.cons p2 (.cons p7 (.cons p10993 .nil))) (by decide +kernel)
private theorem p3076810213 : Nat.Prime 3076810213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (2154629, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p2154629 .nil))))) (by decide +kernel)
private theorem p12307240853 : Nat.Prime 12307240853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3076810213, 1)]) (.cons p2 (.cons p3076810213 .nil)) (by decide +kernel)
private theorem row27733 : Covered 27733 27734 :=
  one (certified_pair (j:=27733) (d:=1011) p12307238831 p12307240853 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p111827 : Nat.Prime 111827 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p3077031733 : Nat.Prime 3077031733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2293, 1), (111827, 1)]) (.cons p2 (.cons p3 (.cons p2293 (.cons p111827 .nil)))) (by decide +kernel)
private theorem p12308126933 : Nat.Prime 12308126933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3077031733, 1)]) (.cons p2 (.cons p3077031733 .nil)) (by decide +kernel)
private theorem p4089079 : Nat.Prime 4089079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p23 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p12308127791 : Nat.Prime 12308127791 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (43, 1), (4089079, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p4089079 .nil))))) (by decide +kernel)
private theorem row27734 : Covered 27734 27735 :=
  one (certified_pair (j:=27734) (d:=429) p12308126933 p12308127791 (by decide +kernel))
private theorem p6229 : Nat.Prime 6229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p329347 : Nat.Prime 329347 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 4), (19, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p107 .nil)))) (by decide +kernel)
private theorem p12309014779 : Nat.Prime 12309014779 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (6229, 1), (329347, 1)]) (.cons p2 (.cons p3 (.cons p6229 (.cons p329347 .nil)))) (by decide +kernel)
private theorem p12309015049 : Nat.Prime 12309015049 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (173, 1), (181, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p173 (.cons p181 (.cons p1489 .nil)))))) (by decide +kernel)
private theorem row27735 : Covered 27735 27736 :=
  one (certified_pair (j:=27735) (d:=135) p12309014779 p12309015049 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p14173 : Nat.Prime 14173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p1181 .nil))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p31019 : Nat.Prime 31019 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1193, 1)]) (.cons p2 (.cons p13 (.cons p1193 .nil))) (by decide +kernel)
private theorem p62039 : Nat.Prime 62039 :=
  certified_prime (a:=17) (f:=[(2, 1), (31019, 1)]) (.cons p2 (.cons p31019 .nil)) (by decide +kernel)
private theorem p12309902459 : Nat.Prime 12309902459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (14173, 1), (62039, 1)]) (.cons p2 (.cons p7 (.cons p14173 (.cons p62039 .nil)))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p64661 : Nat.Prime 64661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p61 .nil)))) (by decide +kernel)
private theorem p12309902537 : Nat.Prime 12309902537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (53, 1), (449, 1), (64661, 1)]) (.cons p2 (.cons p53 (.cons p449 (.cons p64661 .nil)))) (by decide +kernel)
private theorem row27736 : Covered 27736 27737 :=
  one (certified_pair (j:=27736) (d:=39) p12309902459 p12309902537 (by decide +kernel))
private theorem p10061 : Nat.Prime 10061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p20123 : Nat.Prime 20123 :=
  certified_prime (a:=2) (f:=[(2, 1), (10061, 1)]) (.cons p2 (.cons p10061 .nil)) (by decide +kernel)
private theorem p120739 : Nat.Prime 120739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20123, 1)]) (.cons p2 (.cons p3 (.cons p20123 .nil))) (by decide +kernel)
private theorem p12310789919 : Nat.Prime 12310789919 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (7283, 1), (120739, 1)]) (.cons p2 (.cons p7 (.cons p7283 (.cons p120739 .nil)))) (by decide +kernel)
private theorem p12310790309 : Nat.Prime 12310790309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (31, 1), (97, 1), (103, 1), (523, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p97 (.cons p103 (.cons p523 .nil)))))) (by decide +kernel)
private theorem row27737 : Covered 27737 27738 :=
  one (certified_pair (j:=27737) (d:=195) p12310789919 p12310790309 (by decide +kernel))
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p93270283 : Nat.Prime 93270283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (977, 1), (2273, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p977 (.cons p2273 .nil))))) (by decide +kernel)
private theorem p2051946227 : Nat.Prime 2051946227 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (93270283, 1)]) (.cons p2 (.cons p11 (.cons p93270283 .nil))) (by decide +kernel)
private theorem p12311677363 : Nat.Prime 12311677363 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2051946227, 1)]) (.cons p2 (.cons p3 (.cons p2051946227 .nil))) (by decide +kernel)
private theorem p5699851 : Nat.Prime 5699851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (37, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p12311678161 : Nat.Prime 12311678161 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (5699851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5699851 .nil)))) (by decide +kernel)
private theorem row27738 : Covered 27738 27739 :=
  one (certified_pair (j:=27738) (d:=399) p12311677363 p12311678161 (by decide +kernel))
private theorem p12312565271 : Nat.Prime 12312565271 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (41, 1), (89, 1), (383, 1), (881, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p89 (.cons p383 (.cons p881 .nil)))))) (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p19087 : Nat.Prime 19087 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p3181 .nil))) (by decide +kernel)
private theorem p12312565613 : Nat.Prime 12312565613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (67, 1), (83, 1), (19087, 1)]) (.cons p2 (.cons p29 (.cons p67 (.cons p83 (.cons p19087 .nil))))) (by decide +kernel)
private theorem row27739 : Covered 27739 27740 :=
  one (certified_pair (j:=27739) (d:=171) p12312565271 p12312565613 (by decide +kernel))
private theorem p30389 : Nat.Prime 30389 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (107, 1)]) (.cons p2 (.cons p71 (.cons p107 .nil))) (by decide +kernel)
private theorem p60779 : Nat.Prime 60779 :=
  certified_prime (a:=2) (f:=[(2, 1), (30389, 1)]) (.cons p2 (.cons p30389 .nil)) (by decide +kernel)
private theorem p121559 : Nat.Prime 121559 :=
  certified_prime (a:=7) (f:=[(2, 1), (60779, 1)]) (.cons p2 (.cons p60779 .nil)) (by decide +kernel)
private theorem p972473 : Nat.Prime 972473 :=
  certified_prime (a:=3) (f:=[(2, 3), (121559, 1)]) (.cons p2 (.cons p121559 .nil)) (by decide +kernel)
private theorem p12313453127 : Nat.Prime 12313453127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (487, 1), (972473, 1)]) (.cons p2 (.cons p13 (.cons p487 (.cons p972473 .nil)))) (by decide +kernel)
private theorem p448741 : Nat.Prime 448741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p87953237 : Nat.Prime 87953237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (448741, 1)]) (.cons p2 (.cons p7 (.cons p448741 .nil))) (by decide +kernel)
private theorem p12313453181 : Nat.Prime 12313453181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (87953237, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p87953237 .nil)))) (by decide +kernel)
private theorem row27740 : Covered 27740 27741 :=
  one (certified_pair (j:=27740) (d:=27) p12313453127 p12313453181 (by decide +kernel))
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p20369 : Nat.Prime 20369 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (67, 1)]) (.cons p2 (.cons p19 (.cons p67 .nil))) (by decide +kernel)
private theorem p40739 : Nat.Prime 40739 :=
  certified_prime (a:=2) (f:=[(2, 1), (20369, 1)]) (.cons p2 (.cons p20369 .nil)) (by decide +kernel)
private theorem p12314340487 : Nat.Prime 12314340487 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (2399, 1), (40739, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2399 (.cons p40739 .nil))))) (by decide +kernel)
private theorem p75389 : Nat.Prime 75389 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (401, 1)]) (.cons p2 (.cons p47 (.cons p401 .nil))) (by decide +kernel)
private theorem p25029149 : Nat.Prime 25029149 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (75389, 1)]) (.cons p2 (.cons p83 (.cons p75389 .nil))) (by decide +kernel)
private theorem p12314341309 : Nat.Prime 12314341309 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (41, 1), (25029149, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p25029149 .nil)))) (by decide +kernel)
private theorem row27741 : Covered 27741 27742 :=
  one (certified_pair (j:=27741) (d:=411) p12314340487 p12314341309 (by decide +kernel))
private theorem p3881 : Nat.Prime 3881 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p317321 : Nat.Prime 317321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7933, 1)]) (.cons p2 (.cons p5 (.cons p7933 .nil))) (by decide +kernel)
private theorem p12315228011 : Nat.Prime 12315228011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (3881, 1), (317321, 1)]) (.cons p2 (.cons p5 (.cons p3881 (.cons p317321 .nil)))) (by decide +kernel)
private theorem p19841 : Nat.Prime 19841 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p77587 : Nat.Prime 77587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p193 .nil)))) (by decide +kernel)
private theorem p12315229337 : Nat.Prime 12315229337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19841, 1), (77587, 1)]) (.cons p2 (.cons p19841 (.cons p77587 .nil))) (by decide +kernel)
private theorem row27742 : Covered 27742 27743 :=
  one (certified_pair (j:=27742) (d:=663) p12315228011 p12315229337 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p12316116251 : Nat.Prime 12316116251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 4), (1229, 1), (8017, 1)]) (.cons p2 (.cons p5 (.cons p1229 (.cons p8017 .nil)))) (by decide +kernel)
private theorem p1575757 : Nat.Prime 1575757 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (7, 1), (13, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p12316116713 : Nat.Prime 12316116713 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (977, 1), (1575757, 1)]) (.cons p2 (.cons p977 (.cons p1575757 .nil))) (by decide +kernel)
private theorem row27743 : Covered 27743 27744 :=
  one (certified_pair (j:=27743) (d:=231) p12316116251 p12316116713 (by decide +kernel))
private theorem p18493 : Nat.Prime 18493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67 .nil)))) (by decide +kernel)
private theorem p32584667 : Nat.Prime 32584667 :=
  certified_prime (a:=2) (f:=[(2, 1), (881, 1), (18493, 1)]) (.cons p2 (.cons p881 (.cons p18493 .nil))) (by decide +kernel)
private theorem p12317004127 : Nat.Prime 12317004127 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (32584667, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p32584667 .nil)))) (by decide +kernel)
private theorem p10253 : Nat.Prime 10253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (233, 1)]) (.cons p2 (.cons p11 (.cons p233 .nil))) (by decide +kernel)
private theorem p20507 : Nat.Prime 20507 :=
  certified_prime (a:=2) (f:=[(2, 1), (10253, 1)]) (.cons p2 (.cons p10253 .nil)) (by decide +kernel)
private theorem p1763603 : Nat.Prime 1763603 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (20507, 1)]) (.cons p2 (.cons p43 (.cons p20507 .nil))) (by decide +kernel)
private theorem p10581619 : Nat.Prime 10581619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1763603, 1)]) (.cons p2 (.cons p3 (.cons p1763603 .nil))) (by decide +kernel)
private theorem p12317004517 : Nat.Prime 12317004517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (97, 1), (10581619, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p10581619 .nil)))) (by decide +kernel)
private theorem row27744 : Covered 27744 27745 :=
  one (certified_pair (j:=27744) (d:=195) p12317004127 p12317004517 (by decide +kernel))
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p193373 : Nat.Prime 193373 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (1667, 1)]) (.cons p2 (.cons p29 (.cons p1667 .nil))) (by decide +kernel)
private theorem p386747 : Nat.Prime 386747 :=
  certified_prime (a:=2) (f:=[(2, 1), (193373, 1)]) (.cons p2 (.cons p193373 .nil)) (by decide +kernel)
private theorem p12317891951 : Nat.Prime 12317891951 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (13, 1), (386747, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p386747 .nil))))) (by decide +kernel)
private theorem p5393 : Nat.Prime 5393 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p33589 : Nat.Prime 33589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p12317892437 : Nat.Prime 12317892437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (5393, 1), (33589, 1)]) (.cons p2 (.cons p17 (.cons p5393 (.cons p33589 .nil)))) (by decide +kernel)
private theorem row27745 : Covered 27745 27746 :=
  one (certified_pair (j:=27745) (d:=243) p12317891951 p12317892437 (by decide +kernel))
private theorem p108377 : Nat.Prime 108377 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p12318780083 : Nat.Prime 12318780083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (353, 1), (108377, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p353 (.cons p108377 .nil))))) (by decide +kernel)
private theorem p14431 : Nat.Prime 14431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p750413 : Nat.Prime 750413 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (14431, 1)]) (.cons p2 (.cons p13 (.cons p14431 .nil))) (by decide +kernel)
private theorem p40522303 : Nat.Prime 40522303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (750413, 1)]) (.cons p2 (.cons p3 (.cons p750413 .nil))) (by decide +kernel)
private theorem p12318780113 : Nat.Prime 12318780113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (19, 1), (40522303, 1)]) (.cons p2 (.cons p19 (.cons p40522303 .nil))) (by decide +kernel)
private theorem row27746 : Covered 27746 27747 :=
  one (certified_pair (j:=27746) (d:=15) p12318780083 p12318780113 (by decide +kernel))
private theorem p12979 : Nat.Prime 12979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p11733017 : Nat.Prime 11733017 :=
  certified_prime (a:=3) (f:=[(2, 3), (113, 1), (12979, 1)]) (.cons p2 (.cons p113 (.cons p12979 .nil))) (by decide +kernel)
private theorem p12319667851 : Nat.Prime 12319667851 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (11733017, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11733017 .nil))))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p12319668217 : Nat.Prime 12319668217 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (43, 1), (601, 1), (2207, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p601 (.cons p2207 .nil))))) (by decide +kernel)
private theorem row27747 : Covered 27747 27748 :=
  one (certified_pair (j:=27747) (d:=183) p12319667851 p12319668217 (by decide +kernel))
private theorem p41777 : Nat.Prime 41777 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (373, 1)]) (.cons p2 (.cons p7 (.cons p373 .nil))) (by decide +kernel)
private theorem p751987 : Nat.Prime 751987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (41777, 1)]) (.cons p2 (.cons p3 (.cons p41777 .nil))) (by decide +kernel)
private theorem p48127169 : Nat.Prime 48127169 :=
  certified_prime (a:=3) (f:=[(2, 6), (751987, 1)]) (.cons p2 (.cons p751987 .nil)) (by decide +kernel)
private theorem p6160277633 : Nat.Prime 6160277633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (48127169, 1)]) (.cons p2 (.cons p48127169 .nil)) (by decide +kernel)
private theorem p12320555267 : Nat.Prime 12320555267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6160277633, 1)]) (.cons p2 (.cons p6160277633 .nil)) (by decide +kernel)
private theorem p663823 : Nat.Prime 663823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (19, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p647 .nil)))) (by decide +kernel)
private theorem p6638231 : Nat.Prime 6638231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (663823, 1)]) (.cons p2 (.cons p5 (.cons p663823 .nil))) (by decide +kernel)
private theorem p12320556737 : Nat.Prime 12320556737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (29, 1), (6638231, 1)]) (.cons p2 (.cons p29 (.cons p6638231 .nil))) (by decide +kernel)
private theorem row27748 : Covered 27748 27749 :=
  one (certified_pair (j:=27748) (d:=735) p12320555267 p12320556737 (by decide +kernel))
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p150261511 : Nat.Prime 150261511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (353, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p353 (.cons p2027 .nil)))))) (by decide +kernel)
private theorem p12321443903 : Nat.Prime 12321443903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (150261511, 1)]) (.cons p2 (.cons p41 (.cons p150261511 .nil))) (by decide +kernel)
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p2933677 : Nat.Prime 2933677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (4289, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4289 .nil)))) (by decide +kernel)
private theorem p17602063 : Nat.Prime 17602063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2933677, 1)]) (.cons p2 (.cons p3 (.cons p2933677 .nil))) (by decide +kernel)
private theorem p12321444101 : Nat.Prime 12321444101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (17602063, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17602063 .nil)))) (by decide +kernel)
private theorem row27749 : Covered 27749 27750 :=
  one (certified_pair (j:=27749) (d:=99) p12321443903 p12321444101 (by decide +kernel))
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p7013 : Nat.Prime 7013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1753, 1)]) (.cons p2 (.cons p1753 .nil)) (by decide +kernel)
private theorem p12322331911 : Nat.Prime 12322331911 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (2789, 1), (7013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2789 (.cons p7013 .nil)))))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12322332157 : Nat.Prime 12322332157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (23, 1), (1103, 1), (2381, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p1103 (.cons p2381 .nil)))))) (by decide +kernel)
private theorem row27750 : Covered 27750 27751 :=
  one (certified_pair (j:=27750) (d:=123) p12322331911 p12322332157 (by decide +kernel))
private theorem p440115001 : Nat.Prime 440115001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 4), (13, 1), (37, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p12323220029 : Nat.Prime 12323220029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (440115001, 1)]) (.cons p2 (.cons p7 (.cons p440115001 .nil))) (by decide +kernel)
private theorem p58128397 : Nat.Prime 58128397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (67, 1), (197, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p197 (.cons p367 .nil))))) (by decide +kernel)
private theorem p6161610083 : Nat.Prime 6161610083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (53, 1), (58128397, 1)]) (.cons p2 (.cons p53 (.cons p58128397 .nil))) (by decide +kernel)
private theorem p12323220167 : Nat.Prime 12323220167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6161610083, 1)]) (.cons p2 (.cons p6161610083 .nil)) (by decide +kernel)
private theorem row27751 : Covered 27751 27752 :=
  one (certified_pair (j:=27751) (d:=69) p12323220029 p12323220167 (by decide +kernel))
private theorem p1563973 : Nat.Prime 1563973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p59 .nil)))) (by decide +kernel)
private theorem p15639731 : Nat.Prime 15639731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1563973, 1)]) (.cons p2 (.cons p5 (.cons p1563973 .nil))) (by decide +kernel)
private theorem p12324108029 : Nat.Prime 12324108029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (197, 1), (15639731, 1)]) (.cons p2 (.cons p197 (.cons p15639731 .nil))) (by decide +kernel)
private theorem p13883 : Nat.Prime 13883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p631 .nil))) (by decide +kernel)
private theorem p27767 : Nat.Prime 27767 :=
  certified_prime (a:=5) (f:=[(2, 1), (13883, 1)]) (.cons p2 (.cons p13883 .nil)) (by decide +kernel)
private theorem p4053983 : Nat.Prime 4053983 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (27767, 1)]) (.cons p2 (.cons p73 (.cons p27767 .nil))) (by decide +kernel)
private theorem p324318641 : Nat.Prime 324318641 :=
  certified_prime (a:=7) (f:=[(2, 4), (5, 1), (4053983, 1)]) (.cons p2 (.cons p5 (.cons p4053983 .nil))) (by decide +kernel)
private theorem p12324108359 : Nat.Prime 12324108359 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (19, 1), (324318641, 1)]) (.cons p2 (.cons p19 (.cons p324318641 .nil))) (by decide +kernel)
private theorem row27752 : Covered 27752 27753 :=
  one (certified_pair (j:=27752) (d:=165) p12324108029 p12324108359 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p6047 : Nat.Prime 6047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3023, 1)]) (.cons p2 (.cons p3023 .nil)) (by decide +kernel)
private theorem p1027082951 : Nat.Prime 1027082951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (43, 1), (79, 1), (6047, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p79 (.cons p6047 .nil))))) (by decide +kernel)
private theorem p12324995413 : Nat.Prime 12324995413 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1027082951, 1)]) (.cons p2 (.cons p3 (.cons p1027082951 .nil))) (by decide +kernel)
private theorem p42193 : Nat.Prime 42193 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 2), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p12324997231 : Nat.Prime 12324997231 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (107, 1), (42193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p107 (.cons p42193 .nil))))))) (by decide +kernel)
private theorem row27753 : Covered 27753 27754 :=
  one (certified_pair (j:=27753) (d:=909) p12324995413 p12324997231 (by decide +kernel))
private theorem p8377 : Nat.Prime 8377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p367849 : Nat.Prime 367849 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (13, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p131 .nil)))) (by decide +kernel)
private theorem p12325884293 : Nat.Prime 12325884293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (8377, 1), (367849, 1)]) (.cons p2 (.cons p8377 (.cons p367849 .nil))) (by decide +kernel)
private theorem p12325884671 : Nat.Prime 12325884671 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (127, 1), (547, 1), (1613, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p127 (.cons p547 (.cons p1613 .nil)))))) (by decide +kernel)
private theorem row27754 : Covered 27754 27755 :=
  one (certified_pair (j:=27754) (d:=189) p12325884293 p12325884671 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p133986653 : Nat.Prime 133986653 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (163, 1), (2309, 1)]) (.cons p2 (.cons p89 (.cons p163 (.cons p2309 .nil)))) (by decide +kernel)
private theorem p12326772077 : Nat.Prime 12326772077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (133986653, 1)]) (.cons p2 (.cons p23 (.cons p133986653 .nil))) (by decide +kernel)
private theorem p14407 : Nat.Prime 14407 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (7, 4)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p12326773271 : Nat.Prime 12326773271 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (719, 1), (14407, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p719 (.cons p14407 .nil)))))) (by decide +kernel)
private theorem row27755 : Covered 27755 27756 :=
  one (certified_pair (j:=27755) (d:=597) p12326772077 p12326773271 (by decide +kernel))
private theorem p12401 : Nat.Prime 12401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p12327660487 : Nat.Prime 12327660487 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (41, 1), (449, 1), (12401, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p449 (.cons p12401 .nil))))) (by decide +kernel)
private theorem p348239 : Nat.Prime 348239 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 2), (1439, 1)]) (.cons p2 (.cons p11 (.cons p1439 .nil))) (by decide +kernel)
private theorem p17411951 : Nat.Prime 17411951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (348239, 1)]) (.cons p2 (.cons p5 (.cons p348239 .nil))) (by decide +kernel)
private theorem p12327661309 : Nat.Prime 12327661309 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (59, 1), (17411951, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p17411951 .nil)))) (by decide +kernel)
private theorem row27756 : Covered 27756 27757 :=
  one (certified_pair (j:=27756) (d:=411) p12327660487 p12327661309 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p6164274569 : Nat.Prime 6164274569 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (79, 1), (89, 1), (3779, 1)]) (.cons p2 (.cons p29 (.cons p79 (.cons p89 (.cons p3779 .nil))))) (by decide +kernel)
private theorem p12328549139 : Nat.Prime 12328549139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6164274569, 1)]) (.cons p2 (.cons p6164274569 .nil)) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p12328549169 : Nat.Prime 12328549169 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (313, 1), (409, 1), (463, 1)]) (.cons p2 (.cons p13 (.cons p313 (.cons p409 (.cons p463 .nil))))) (by decide +kernel)
private theorem row27757 : Covered 27757 27758 :=
  one (certified_pair (j:=27757) (d:=15) p12328549139 p12328549169 (by decide +kernel))
private theorem p78307 : Nat.Prime 78307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p421 .nil)))) (by decide +kernel)
private theorem p12329437151 : Nat.Prime 12329437151 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 2), (47, 1), (67, 1), (78307, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p67 (.cons p78307 .nil))))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p35129 : Nat.Prime 35129 :=
  certified_prime (a:=3) (f:=[(2, 3), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p6744769 : Nat.Prime 6744769 :=
  certified_prime (a:=21) (f:=[(2, 6), (3, 1), (35129, 1)]) (.cons p2 (.cons p3 (.cons p35129 .nil))) (by decide +kernel)
private theorem p12329437733 : Nat.Prime 12329437733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (457, 1), (6744769, 1)]) (.cons p2 (.cons p457 (.cons p6744769 .nil))) (by decide +kernel)
private theorem row27758 : Covered 27758 27759 :=
  one (certified_pair (j:=27758) (d:=291) p12329437151 p12329437733 (by decide +kernel))
private theorem p9011 : Nat.Prime 9011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p378463 : Nat.Prime 378463 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (9011, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9011 .nil)))) (by decide +kernel)
private theorem p11353891 : Nat.Prime 11353891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (378463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p378463 .nil)))) (by decide +kernel)
private theorem p12330325627 : Nat.Prime 12330325627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (181, 1), (11353891, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p11353891 .nil)))) (by decide +kernel)
private theorem p12330325897 : Nat.Prime 12330325897 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (7, 4), (17, 1), (41, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p41 (.cons p307 .nil)))))) (by decide +kernel)
private theorem row27759 : Covered 27759 27760 :=
  one (certified_pair (j:=27759) (d:=135) p12330325627 p12330325897 (by decide +kernel))
private theorem p3064417 : Nat.Prime 3064417 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (137, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p233 .nil)))) (by decide +kernel)
private theorem p12331214009 : Nat.Prime 12331214009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (503, 1), (3064417, 1)]) (.cons p2 (.cons p503 (.cons p3064417 .nil))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p79279 : Nat.Prime 79279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p181 .nil)))) (by decide +kernel)
private theorem p12331214219 : Nat.Prime 12331214219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (83, 1), (937, 1), (79279, 1)]) (.cons p2 (.cons p83 (.cons p937 (.cons p79279 .nil)))) (by decide +kernel)
private theorem row27760 : Covered 27760 27761 :=
  one (certified_pair (j:=27760) (d:=105) p12331214009 p12331214219 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p150391489 : Nat.Prime 150391489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (13, 1), (89, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p89 (.cons p677 .nil))))) (by decide +kernel)
private theorem p12332102099 : Nat.Prime 12332102099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (150391489, 1)]) (.cons p2 (.cons p41 (.cons p150391489 .nil))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p42157 : Nat.Prime 42157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p12332102897 : Nat.Prime 12332102897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (47, 1), (389, 1), (42157, 1)]) (.cons p2 (.cons p47 (.cons p389 (.cons p42157 .nil)))) (by decide +kernel)
private theorem row27761 : Covered 27761 27762 :=
  one (certified_pair (j:=27761) (d:=399) p12332102099 p12332102897 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p4091 : Nat.Prime 4091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p34838957 : Nat.Prime 34838957 :=
  certified_prime (a:=2) (f:=[(2, 2), (2129, 1), (4091, 1)]) (.cons p2 (.cons p2129 (.cons p4091 .nil))) (by decide +kernel)
private theorem p12332990779 : Nat.Prime 12332990779 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (34838957, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p34838957 .nil)))) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p25931 : Nat.Prime 25931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2593, 1)]) (.cons p2 (.cons p5 (.cons p2593 .nil))) (by decide +kernel)
private theorem p12332991049 : Nat.Prime 12332991049 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (149, 1), (25931, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p149 (.cons p25931 .nil)))))) (by decide +kernel)
private theorem row27762 : Covered 27762 27763 :=
  one (certified_pair (j:=27762) (d:=135) p12332990779 p12332991049 (by decide +kernel))
private theorem p13159 : Nat.Prime 13159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10895653 : Nat.Prime 10895653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (13159, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p13159 .nil)))) (by decide +kernel)
private theorem p12333879197 : Nat.Prime 12333879197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (283, 1), (10895653, 1)]) (.cons p2 (.cons p283 (.cons p10895653 .nil))) (by decide +kernel)
private theorem p12823 : Nat.Prime 12823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p2137 .nil))) (by decide +kernel)
private theorem p324575777 : Nat.Prime 324575777 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (113, 1), (12823, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p12823 .nil)))) (by decide +kernel)
private theorem p12333879527 : Nat.Prime 12333879527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (324575777, 1)]) (.cons p2 (.cons p19 (.cons p324575777 .nil))) (by decide +kernel)
private theorem row27763 : Covered 27763 27764 :=
  one (certified_pair (j:=27763) (d:=165) p12333879197 p12333879527 (by decide +kernel))
private theorem p22026371 : Nat.Prime 22026371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (151, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p151 (.cons p503 .nil))))) (by decide +kernel)
private theorem p12334767761 : Nat.Prime 12334767761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (22026371, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p22026371 .nil)))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p10463 : Nat.Prime 10463 :=
  certified_prime (a:=5) (f:=[(2, 1), (5231, 1)]) (.cons p2 (.cons p5231 .nil)) (by decide +kernel)
private theorem p12334767923 : Nat.Prime 12334767923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (89, 1), (179, 1), (10463, 1)]) (.cons p2 (.cons p37 (.cons p89 (.cons p179 (.cons p10463 .nil))))) (by decide +kernel)
private theorem row27764 : Covered 27764 27765 :=
  one (certified_pair (j:=27764) (d:=81) p12334767761 p12334767923 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p8389 : Nat.Prime 8389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p26358239 : Nat.Prime 26358239 :=
  certified_prime (a:=13) (f:=[(2, 1), (1571, 1), (8389, 1)]) (.cons p2 (.cons p1571 (.cons p8389 .nil))) (by decide +kernel)
private theorem p52716479 : Nat.Prime 52716479 :=
  certified_prime (a:=7) (f:=[(2, 1), (26358239, 1)]) (.cons p2 (.cons p26358239 .nil)) (by decide +kernel)
private theorem p12335656087 : Nat.Prime 12335656087 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (52716479, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p52716479 .nil)))) (by decide +kernel)
private theorem p26177 : Nat.Prime 26177 :=
  certified_prime (a:=3) (f:=[(2, 6), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p1727683 : Nat.Prime 1727683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (26177, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p26177 .nil)))) (by decide +kernel)
private theorem p12335656621 : Nat.Prime 12335656621 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (17, 1), (1727683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p1727683 .nil)))))) (by decide +kernel)
private theorem row27765 : Covered 27765 27766 :=
  one (certified_pair (j:=27765) (d:=267) p12335656087 p12335656621 (by decide +kernel))
private theorem p12336544607 : Nat.Prime 12336544607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (101, 1), (311, 1), (359, 1), (547, 1)]) (.cons p2 (.cons p101 (.cons p311 (.cons p359 (.cons p547 .nil))))) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p14756633 : Nat.Prime 14756633 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (61, 1), (2749, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p2749 .nil)))) (by decide +kernel)
private theorem p12336545189 : Nat.Prime 12336545189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (14756633, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p14756633 .nil)))) (by decide +kernel)
private theorem row27766 : Covered 27766 27767 :=
  one (certified_pair (j:=27766) (d:=291) p12336544607 p12336545189 (by decide +kernel))
private theorem p206153 : Nat.Prime 206153 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (353, 1)]) (.cons p2 (.cons p73 (.cons p353 .nil))) (by decide +kernel)
private theorem p12337432439 : Nat.Prime 12337432439 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (23, 1), (1301, 1), (206153, 1)]) (.cons p2 (.cons p23 (.cons p1301 (.cons p206153 .nil)))) (by decide +kernel)
private theorem p9578753 : Nat.Prime 9578753 :=
  certified_prime (a:=3) (f:=[(2, 8), (17, 1), (31, 1), (71, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p71 .nil)))) (by decide +kernel)
private theorem p19157507 : Nat.Prime 19157507 :=
  certified_prime (a:=2) (f:=[(2, 1), (9578753, 1)]) (.cons p2 (.cons p9578753 .nil)) (by decide +kernel)
private theorem p12337434509 : Nat.Prime 12337434509 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (19157507, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p19157507 .nil)))) (by decide +kernel)
private theorem row27767 : Covered 27767 27768 :=
  one (certified_pair (j:=27767) (d:=1035) p12337432439 p12337434509 (by decide +kernel))
private theorem p12338321683 : Nat.Prime 12338321683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (401, 1), (1117, 1), (4591, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p1117 (.cons p4591 .nil))))) (by decide +kernel)
private theorem p29959 : Nat.Prime 29959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4993, 1)]) (.cons p2 (.cons p3 (.cons p4993 .nil))) (by decide +kernel)
private theorem p1557869 : Nat.Prime 1557869 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (29959, 1)]) (.cons p2 (.cons p13 (.cons p29959 .nil))) (by decide +kernel)
private theorem p12338322481 : Nat.Prime 12338322481 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 4), (3, 2), (5, 1), (11, 1), (1557869, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1557869 .nil))))) (by decide +kernel)
private theorem row27768 : Covered 27768 27769 :=
  one (certified_pair (j:=27768) (d:=399) p12338321683 p12338322481 (by decide +kernel))
private theorem p135721 : Nat.Prime 135721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p12339210437 : Nat.Prime 12339210437 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (17, 1), (191, 1), (135721, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p191 (.cons p135721 .nil))))) (by decide +kernel)
private theorem p28111 : Nat.Prime 28111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p937 .nil)))) (by decide +kernel)
private theorem p12339211007 : Nat.Prime 12339211007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (53, 1), (101, 1), (28111, 1)]) (.cons p2 (.cons p41 (.cons p53 (.cons p101 (.cons p28111 .nil))))) (by decide +kernel)
private theorem row27769 : Covered 27769 27770 :=
  one (certified_pair (j:=27769) (d:=285) p12339210437 p12339211007 (by decide +kernel))
private theorem p32411 : Nat.Prime 32411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p463 .nil)))) (by decide +kernel)
private theorem p190369 : Nat.Prime 190369 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 2), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p12340099319 : Nat.Prime 12340099319 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (32411, 1), (190369, 1)]) (.cons p2 (.cons p32411 (.cons p190369 .nil))) (by decide +kernel)
private theorem p181472051 : Nat.Prime 181472051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (37, 1), (233, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p233 (.cons p421 .nil))))) (by decide +kernel)
private theorem p12340099469 : Nat.Prime 12340099469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (181472051, 1)]) (.cons p2 (.cons p17 (.cons p181472051 .nil))) (by decide +kernel)
private theorem row27770 : Covered 27770 27771 :=
  one (certified_pair (j:=27770) (d:=75) p12340099319 p12340099469 (by decide +kernel))
private theorem p902119 : Nat.Prime 902119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p457 .nil))))) (by decide +kernel)
private theorem p2056831321 : Nat.Prime 2056831321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (902119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p902119 .nil))))) (by decide +kernel)
private theorem p12340987927 : Nat.Prime 12340987927 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2056831321, 1)]) (.cons p2 (.cons p3 (.cons p2056831321 .nil))) (by decide +kernel)
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p39293 : Nat.Prime 39293 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p12340988269 : Nat.Prime 12340988269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (3739, 1), (39293, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3739 (.cons p39293 .nil))))) (by decide +kernel)
private theorem row27771 : Covered 27771 27772 :=
  one (certified_pair (j:=27771) (d:=171) p12340987927 p12340988269 (by decide +kernel))
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p76207 : Nat.Prime 76207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p977 .nil)))) (by decide +kernel)
private theorem p3085469017 : Nat.Prime 3085469017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (241, 1), (76207, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 (.cons p76207 .nil))))) (by decide +kernel)
private theorem p12341876069 : Nat.Prime 12341876069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3085469017, 1)]) (.cons p2 (.cons p3085469017 .nil)) (by decide +kernel)
private theorem p302779 : Nat.Prime 302779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p12341877599 : Nat.Prime 12341877599 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (89, 1), (229, 1), (302779, 1)]) (.cons p2 (.cons p89 (.cons p229 (.cons p302779 .nil)))) (by decide +kernel)
private theorem row27772 : Covered 27772 27773 :=
  one (certified_pair (j:=27772) (d:=765) p12341876069 p12341877599 (by decide +kernel))
private theorem p51769 : Nat.Prime 51769 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p12342764981 : Nat.Prime 12342764981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (131, 1), (51769, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p131 (.cons p51769 .nil)))))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p27487 : Nat.Prime 27487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (509, 1)]) (.cons p2 (.cons p3 (.cons p509 .nil))) (by decide +kernel)
private theorem p3298441 : Nat.Prime 3298441 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (27487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p27487 .nil)))) (by decide +kernel)
private theorem p12342766223 : Nat.Prime 12342766223 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1871, 1), (3298441, 1)]) (.cons p2 (.cons p1871 (.cons p3298441 .nil))) (by decide +kernel)
private theorem row27773 : Covered 27773 27774 :=
  one (certified_pair (j:=27773) (d:=621) p12342764981 p12342766223 (by decide +kernel))
private theorem p33289 : Nat.Prime 33289 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 .nil)))) (by decide +kernel)
private theorem p133157 : Nat.Prime 133157 :=
  certified_prime (a:=2) (f:=[(2, 2), (33289, 1)]) (.cons p2 (.cons p33289 .nil)) (by decide +kernel)
private theorem p12343653901 : Nat.Prime 12343653901 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (103, 1), (133157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p133157 .nil))))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p53861 : Nat.Prime 53861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2693, 1)]) (.cons p2 (.cons p5 (.cons p2693 .nil))) (by decide +kernel)
private theorem p1938997 : Nat.Prime 1938997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (53861, 1)]) (.cons p2 (.cons p3 (.cons p53861 .nil))) (by decide +kernel)
private theorem p12343654903 : Nat.Prime 12343654903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (1061, 1), (1938997, 1)]) (.cons p2 (.cons p3 (.cons p1061 (.cons p1938997 .nil)))) (by decide +kernel)
private theorem row27774 : Covered 27774 27775 :=
  one (certified_pair (j:=27774) (d:=501) p12343653901 p12343654903 (by decide +kernel))
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p185951 : Nat.Prime 185951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (3719, 1)]) (.cons p2 (.cons p5 (.cons p3719 .nil))) (by decide +kernel)
private theorem p12344543087 : Nat.Prime 12344543087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (1747, 1), (185951, 1)]) (.cons p2 (.cons p19 (.cons p1747 (.cons p185951 .nil)))) (by decide +kernel)
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p47479013 : Nat.Prime 47479013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1), (8521, 1)]) (.cons p2 (.cons p7 (.cons p199 (.cons p8521 .nil)))) (by decide +kernel)
private theorem p12344543381 : Nat.Prime 12344543381 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (47479013, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p47479013 .nil)))) (by decide +kernel)
private theorem row27775 : Covered 27775 27776 :=
  one (certified_pair (j:=27775) (d:=147) p12344543087 p12344543381 (by decide +kernel))
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p38749 : Nat.Prime 38749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3229, 1)]) (.cons p2 (.cons p3 (.cons p3229 .nil))) (by decide +kernel)
private theorem p52311151 : Nat.Prime 52311151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (38749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p38749 .nil)))) (by decide +kernel)
private theorem p6172715819 : Nat.Prime 6172715819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (52311151, 1)]) (.cons p2 (.cons p59 (.cons p52311151 .nil))) (by decide +kernel)
private theorem p12345431639 : Nat.Prime 12345431639 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (6172715819, 1)]) (.cons p2 (.cons p6172715819 .nil)) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p1504073 : Nat.Prime 1504073 :=
  certified_prime (a:=3) (f:=[(2, 3), (229, 1), (821, 1)]) (.cons p2 (.cons p229 (.cons p821 .nil))) (by decide +kernel)
private theorem p9024439 : Nat.Prime 9024439 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (1504073, 1)]) (.cons p2 (.cons p3 (.cons p1504073 .nil))) (by decide +kernel)
private theorem p3086358139 : Nat.Prime 3086358139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (9024439, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p9024439 .nil)))) (by decide +kernel)
private theorem p12345432557 : Nat.Prime 12345432557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3086358139, 1)]) (.cons p2 (.cons p3086358139 .nil)) (by decide +kernel)
private theorem row27776 : Covered 27776 27777 :=
  one (certified_pair (j:=27776) (d:=459) p12345431639 p12345432557 (by decide +kernel))
private theorem p200323 : Nat.Prime 200323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p359 .nil)))) (by decide +kernel)
private theorem p1201939 : Nat.Prime 1201939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (200323, 1)]) (.cons p2 (.cons p3 (.cons p200323 .nil))) (by decide +kernel)
private theorem p4807757 : Nat.Prime 4807757 :=
  certified_prime (a:=2) (f:=[(2, 2), (1201939, 1)]) (.cons p2 (.cons p1201939 .nil)) (by decide +kernel)
private theorem p12346319977 : Nat.Prime 12346319977 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (107, 1), (4807757, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p4807757 .nil)))) (by decide +kernel)
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p37413097 : Nat.Prime 37413097 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (43, 1), (5179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p5179 .nil))))) (by decide +kernel)
private theorem p12346322011 : Nat.Prime 12346322011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (37413097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37413097 .nil))))) (by decide +kernel)
private theorem row27777 : Covered 27777 27778 :=
  one (certified_pair (j:=27777) (d:=1017) p12346319977 p12346322011 (by decide +kernel))
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p60037 : Nat.Prime 60037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5003, 1)]) (.cons p2 (.cons p3 (.cons p5003 .nil))) (by decide +kernel)
private theorem p12347209421 : Nat.Prime 12347209421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (113, 1), (60037, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p113 (.cons p60037 .nil)))))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p19463 : Nat.Prime 19463 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (263, 1)]) (.cons p2 (.cons p37 (.cons p263 .nil))) (by decide +kernel)
private theorem p317197 : Nat.Prime 317197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p12347210423 : Nat.Prime 12347210423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19463, 1), (317197, 1)]) (.cons p2 (.cons p19463 (.cons p317197 .nil))) (by decide +kernel)
private theorem row27778 : Covered 27778 27779 :=
  one (certified_pair (j:=27778) (d:=501) p12347209421 p12347210423 (by decide +kernel))
private theorem p60761 : Nat.Prime 60761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2308919 : Nat.Prime 2308919 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (60761, 1)]) (.cons p2 (.cons p19 (.cons p60761 .nil))) (by decide +kernel)
private theorem p12348098813 : Nat.Prime 12348098813 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (191, 1), (2308919, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p2308919 .nil)))) (by decide +kernel)
private theorem p9473 : Nat.Prime 9473 :=
  certified_prime (a:=3) (f:=[(2, 8), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p284191 : Nat.Prime 284191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (9473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9473 .nil)))) (by decide +kernel)
private theorem p12348098951 : Nat.Prime 12348098951 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 2), (11, 1), (79, 1), (284191, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79 (.cons p284191 .nil))))) (by decide +kernel)
private theorem row27779 : Covered 27779 27780 :=
  one (certified_pair (j:=27779) (d:=69) p12348098813 p12348098951 (by decide +kernel))
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p145721 : Nat.Prime 145721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3643, 1)]) (.cons p2 (.cons p5 (.cons p3643 .nil))) (by decide +kernel)
private theorem p1748653 : Nat.Prime 1748653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (145721, 1)]) (.cons p2 (.cons p3 (.cons p145721 .nil))) (by decide +kernel)
private theorem p12348987487 : Nat.Prime 12348987487 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (107, 1), (1748653, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 (.cons p1748653 .nil))))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p12348988261 : Nat.Prime 12348988261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (31, 1), (443, 1), (2141, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p443 (.cons p2141 .nil))))))) (by decide +kernel)
private theorem row27780 : Covered 27780 27781 :=
  one (certified_pair (j:=27780) (d:=387) p12348987487 p12348988261 (by decide +kernel))
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p9633289 : Nat.Prime 9633289 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (3373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p3373 .nil))))) (by decide +kernel)
private theorem p12349876499 : Nat.Prime 12349876499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (641, 1), (9633289, 1)]) (.cons p2 (.cons p641 (.cons p9633289 .nil))) (by decide +kernel)
private theorem p56893 : Nat.Prime 56893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p431 .nil)))) (by decide +kernel)
private theorem p12349877297 : Nat.Prime 12349877297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13567, 1), (56893, 1)]) (.cons p2 (.cons p13567 (.cons p56893 .nil))) (by decide +kernel)
private theorem row27781 : Covered 27781 27782 :=
  one (certified_pair (j:=27781) (d:=399) p12349876499 p12349877297 (by decide +kernel))
private theorem p16937 : Nat.Prime 16937 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (73, 1)]) (.cons p2 (.cons p29 (.cons p73 .nil))) (by decide +kernel)
private theorem p12350765267 : Nat.Prime 12350765267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 3), (1063, 1), (16937, 1)]) (.cons p2 (.cons p7 (.cons p1063 (.cons p16937 .nil)))) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p12899 : Nat.Prime 12899 :=
  certified_prime (a:=2) (f:=[(2, 1), (6449, 1)]) (.cons p2 (.cons p6449 .nil)) (by decide +kernel)
private theorem p25799 : Nat.Prime 25799 :=
  certified_prime (a:=7) (f:=[(2, 1), (12899, 1)]) (.cons p2 (.cons p12899 .nil)) (by decide +kernel)
private theorem p51599 : Nat.Prime 51599 :=
  certified_prime (a:=7) (f:=[(2, 1), (25799, 1)]) (.cons p2 (.cons p25799 .nil)) (by decide +kernel)
private theorem p412793 : Nat.Prime 412793 :=
  certified_prime (a:=3) (f:=[(2, 3), (51599, 1)]) (.cons p2 (.cons p51599 .nil)) (by decide +kernel)
private theorem p154384583 : Nat.Prime 154384583 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (412793, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p412793 .nil)))) (by decide +kernel)
private theorem p12350766641 : Nat.Prime 12350766641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (154384583, 1)]) (.cons p2 (.cons p5 (.cons p154384583 .nil))) (by decide +kernel)
private theorem row27782 : Covered 27782 27783 :=
  one (certified_pair (j:=27782) (d:=687) p12350765267 p12350766641 (by decide +kernel))
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p312289 : Nat.Prime 312289 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (3253, 1)]) (.cons p2 (.cons p3 (.cons p3253 .nil))) (by decide +kernel)
private theorem p128663069 : Nat.Prime 128663069 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (312289, 1)]) (.cons p2 (.cons p103 (.cons p312289 .nil))) (by decide +kernel)
private theorem p1029304553 : Nat.Prime 1029304553 :=
  certified_prime (a:=3) (f:=[(2, 3), (128663069, 1)]) (.cons p2 (.cons p128663069 .nil)) (by decide +kernel)
private theorem p2058609107 : Nat.Prime 2058609107 :=
  certified_prime (a:=2) (f:=[(2, 1), (1029304553, 1)]) (.cons p2 (.cons p1029304553 .nil)) (by decide +kernel)
private theorem p12351654643 : Nat.Prime 12351654643 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (2058609107, 1)]) (.cons p2 (.cons p3 (.cons p2058609107 .nil))) (by decide +kernel)
private theorem p24971 : Nat.Prime 24971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p227 .nil)))) (by decide +kernel)
private theorem p12351655441 : Nat.Prime 12351655441 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 4), (3, 3), (5, 1), (229, 1), (24971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 (.cons p24971 .nil))))) (by decide +kernel)
private theorem row27783 : Covered 27783 27784 :=
  one (certified_pair (j:=27783) (d:=399) p12351654643 p12351655441 (by decide +kernel))
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p98947 : Nat.Prime 98947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p239 .nil)))) (by decide +kernel)
private theorem p12352543481 : Nat.Prime 12352543481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (3121, 1), (98947, 1)]) (.cons p2 (.cons p5 (.cons p3121 (.cons p98947 .nil)))) (by decide +kernel)
private theorem p297079 : Nat.Prime 297079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p739 .nil)))) (by decide +kernel)
private theorem p561479311 : Nat.Prime 561479311 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (297079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p297079 .nil))))) (by decide +kernel)
private theorem p12352544843 : Nat.Prime 12352544843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (561479311, 1)]) (.cons p2 (.cons p11 (.cons p561479311 .nil))) (by decide +kernel)
private theorem row27784 : Covered 27784 27785 :=
  one (certified_pair (j:=27784) (d:=681) p12352543481 p12352544843 (by decide +kernel))
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p15073 : Nat.Prime 15073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p60293 : Nat.Prime 60293 :=
  certified_prime (a:=2) (f:=[(2, 2), (15073, 1)]) (.cons p2 (.cons p15073 .nil)) (by decide +kernel)
private theorem p12353432771 : Nat.Prime 12353432771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (2927, 1), (60293, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2927 (.cons p60293 .nil))))) (by decide +kernel)
private theorem p40213 : Nat.Prime 40213 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p48255601 : Nat.Prime 48255601 :=
  certified_prime (a:=47) (f:=[(2, 4), (3, 1), (5, 2), (40213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p40213 .nil)))) (by decide +kernel)
private theorem p12353433857 : Nat.Prime 12353433857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (48255601, 1)]) (.cons p2 (.cons p48255601 .nil)) (by decide +kernel)
private theorem row27785 : Covered 27785 27786 :=
  one (certified_pair (j:=27785) (d:=543) p12353432771 p12353433857 (by decide +kernel))
private theorem p5591 : Nat.Prime 5591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10399261 : Nat.Prime 10399261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (5591, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p5591 .nil))))) (by decide +kernel)
private theorem p12354322069 : Nat.Prime 12354322069 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (11, 1), (10399261, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p10399261 .nil)))) (by decide +kernel)
private theorem p355193 : Nat.Prime 355193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (1531, 1)]) (.cons p2 (.cons p29 (.cons p1531 .nil))) (by decide +kernel)
private theorem p12354322927 : Nat.Prime 12354322927 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (31, 1), (355193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p31 (.cons p355193 .nil)))))) (by decide +kernel)
private theorem row27786 : Covered 27786 27787 :=
  one (certified_pair (j:=27786) (d:=429) p12354322069 p12354322927 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p12113 : Nat.Prime 12113 :=
  certified_prime (a:=3) (f:=[(2, 4), (757, 1)]) (.cons p2 (.cons p757 .nil)) (by decide +kernel)
private theorem p12355211549 : Nat.Prime 12355211549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (12113, 1), (13421, 1)]) (.cons p2 (.cons p19 (.cons p12113 (.cons p13421 .nil)))) (by decide +kernel)
private theorem p1510417 : Nat.Prime 1510417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (17, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p617 .nil)))) (by decide +kernel)
private theorem p15104171 : Nat.Prime 15104171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1510417, 1)]) (.cons p2 (.cons p5 (.cons p1510417 .nil))) (by decide +kernel)
private theorem p12355211879 : Nat.Prime 12355211879 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (409, 1), (15104171, 1)]) (.cons p2 (.cons p409 (.cons p15104171 .nil))) (by decide +kernel)
private theorem row27787 : Covered 27787 27788 :=
  one (certified_pair (j:=27787) (d:=165) p12355211549 p12355211879 (by decide +kernel))
private theorem p12356100941 : Nat.Prime 12356100941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (53, 1), (457, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p53 (.cons p457 (.cons p1109 .nil)))))) (by decide +kernel)
private theorem p33749 : Nat.Prime 33749 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p67499 : Nat.Prime 67499 :=
  certified_prime (a:=2) (f:=[(2, 1), (33749, 1)]) (.cons p2 (.cons p33749 .nil)) (by decide +kernel)
private theorem p4589933 : Nat.Prime 4589933 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (67499, 1)]) (.cons p2 (.cons p17 (.cons p67499 .nil))) (by decide +kernel)
private theorem p9179867 : Nat.Prime 9179867 :=
  certified_prime (a:=2) (f:=[(2, 1), (4589933, 1)]) (.cons p2 (.cons p4589933 .nil)) (by decide +kernel)
private theorem p12356100983 : Nat.Prime 12356100983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (673, 1), (9179867, 1)]) (.cons p2 (.cons p673 (.cons p9179867 .nil))) (by decide +kernel)
private theorem row27788 : Covered 27788 27789 :=
  one (certified_pair (j:=27788) (d:=21) p12356100941 p12356100983 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p12356990017 : Nat.Prime 12356990017 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (29, 1), (107, 1), (2963, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p107 (.cons p2963 .nil)))))) (by decide +kernel)
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p51109 : Nat.Prime 51109 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (4259, 1)]) (.cons p2 (.cons p3 (.cons p4259 .nil))) (by decide +kernel)
private theorem p204437 : Nat.Prime 204437 :=
  certified_prime (a:=2) (f:=[(2, 2), (51109, 1)]) (.cons p2 (.cons p51109 .nil)) (by decide +kernel)
private theorem p28212307 : Nat.Prime 28212307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (204437, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p204437 .nil)))) (by decide +kernel)
private theorem p12356990467 : Nat.Prime 12356990467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (28212307, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p28212307 .nil)))) (by decide +kernel)
private theorem row27789 : Covered 27789 27790 :=
  one (certified_pair (j:=27789) (d:=225) p12356990017 p12356990467 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p16303271 : Nat.Prime 16303271 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (509, 1), (3203, 1)]) (.cons p2 (.cons p5 (.cons p509 (.cons p3203 .nil)))) (by decide +kernel)
private theorem p12357879419 : Nat.Prime 12357879419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (379, 1), (16303271, 1)]) (.cons p2 (.cons p379 (.cons p16303271 .nil))) (by decide +kernel)
private theorem p20061493 : Nat.Prime 20061493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 2), (421, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p421 .nil))))) (by decide +kernel)
private theorem p12357879689 : Nat.Prime 12357879689 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (7, 1), (11, 1), (20061493, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p20061493 .nil)))) (by decide +kernel)
private theorem row27790 : Covered 27790 27791 :=
  one (certified_pair (j:=27790) (d:=135) p12357879419 p12357879689 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12358768559 : Nat.Prime 12358768559 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (83, 1), (163, 1), (661, 1), (691, 1)]) (.cons p2 (.cons p83 (.cons p163 (.cons p661 (.cons p691 .nil))))) (by decide +kernel)
private theorem p62851 : Nat.Prime 62851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p419 .nil)))) (by decide +kernel)
private theorem p12358769237 : Nat.Prime 12358769237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (41, 1), (109, 1), (62851, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p109 (.cons p62851 .nil))))) (by decide +kernel)
private theorem row27791 : Covered 27791 27792 :=
  one (certified_pair (j:=27791) (d:=339) p12358768559 p12358769237 (by decide +kernel))
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p91423 : Nat.Prime 91423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1693, 1)]) (.cons p2 (.cons p3 (.cons p1693 .nil))) (by decide +kernel)
private theorem p12359658217 : Nat.Prime 12359658217 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (43, 1), (131, 1), (91423, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p131 (.cons p91423 .nil))))) (by decide +kernel)
private theorem p137329537 : Nat.Prime 137329537 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (17, 1), (109, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 (.cons p193 .nil))))) (by decide +kernel)
private theorem p12359658331 : Nat.Prime 12359658331 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (137329537, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137329537 .nil)))) (by decide +kernel)
private theorem row27792 : Covered 27792 27793 :=
  one (certified_pair (j:=27792) (d:=57) p12359658217 p12359658331 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p6180273821 : Nat.Prime 6180273821 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (53, 1), (263, 1), (3167, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p263 (.cons p3167 .nil)))))) (by decide +kernel)
private theorem p12360547643 : Nat.Prime 12360547643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6180273821, 1)]) (.cons p2 (.cons p6180273821 .nil)) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p309013693 : Nat.Prime 309013693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (109, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p109 (.cons p1069 .nil)))))) (by decide +kernel)
private theorem p12360547721 : Nat.Prime 12360547721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (309013693, 1)]) (.cons p2 (.cons p5 (.cons p309013693 .nil))) (by decide +kernel)
private theorem row27793 : Covered 27793 27794 :=
  one (certified_pair (j:=27793) (d:=39) p12360547643 p12360547721 (by decide +kernel))
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p12361436783 : Nat.Prime 12361436783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37, 1), (43, 1), (1489, 1), (2609, 1)]) (.cons p2 (.cons p37 (.cons p43 (.cons p1489 (.cons p2609 .nil))))) (by decide +kernel)
private theorem p2138657 : Nat.Prime 2138657 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (53, 1), (97, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p97 .nil)))) (by decide +kernel)
private theorem p12361437461 : Nat.Prime 12361437461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (17, 2), (2138657, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2138657 .nil)))) (by decide +kernel)
private theorem row27794 : Covered 27794 27795 :=
  one (certified_pair (j:=27794) (d:=339) p12361436783 p12361437461 (by decide +kernel))
private theorem p50263 : Nat.Prime 50263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8377, 1)]) (.cons p2 (.cons p3 (.cons p8377 .nil))) (by decide +kernel)
private theorem p301579 : Nat.Prime 301579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (50263, 1)]) (.cons p2 (.cons p3 (.cons p50263 .nil))) (by decide +kernel)
private theorem p12362326369 : Nat.Prime 12362326369 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (61, 1), (301579, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p301579 .nil))))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p14563 : Nat.Prime 14563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p141481 : Nat.Prime 141481 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p12362326819 : Nat.Prime 12362326819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (14563, 1), (141481, 1)]) (.cons p2 (.cons p3 (.cons p14563 (.cons p141481 .nil)))) (by decide +kernel)
private theorem row27795 : Covered 27795 27796 :=
  one (certified_pair (j:=27795) (d:=225) p12362326369 p12362326819 (by decide +kernel))
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p36795281 : Nat.Prime 36795281 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (131, 1), (3511, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p3511 .nil)))) (by decide +kernel)
private theorem p73590563 : Nat.Prime 73590563 :=
  certified_prime (a:=2) (f:=[(2, 1), (36795281, 1)]) (.cons p2 (.cons p36795281 .nil)) (by decide +kernel)
private theorem p441543379 : Nat.Prime 441543379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73590563, 1)]) (.cons p2 (.cons p3 (.cons p73590563 .nil))) (by decide +kernel)
private theorem p12363214613 : Nat.Prime 12363214613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (441543379, 1)]) (.cons p2 (.cons p7 (.cons p441543379 .nil))) (by decide +kernel)
private theorem p8807 : Nat.Prime 8807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p598877 : Nat.Prime 598877 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (8807, 1)]) (.cons p2 (.cons p17 (.cons p8807 .nil))) (by decide +kernel)
private theorem p15570803 : Nat.Prime 15570803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (598877, 1)]) (.cons p2 (.cons p13 (.cons p598877 .nil))) (by decide +kernel)
private theorem p12363217583 : Nat.Prime 12363217583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (397, 1), (15570803, 1)]) (.cons p2 (.cons p397 (.cons p15570803 .nil))) (by decide +kernel)
private theorem row27796 : Covered 27796 27797 :=
  one (certified_pair (j:=27796) (d:=1485) p12363214613 p12363217583 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p1236410491 : Nat.Prime 1236410491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (59, 1), (73, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p73 (.cons p1367 .nil))))))) (by decide +kernel)
private theorem p12364104911 : Nat.Prime 12364104911 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1236410491, 1)]) (.cons p2 (.cons p5 (.cons p1236410491 .nil))) (by decide +kernel)
private theorem p908591 : Nat.Prime 908591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (43, 1), (2113, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p2113 .nil)))) (by decide +kernel)
private theorem p441575227 : Nat.Prime 441575227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (908591, 1)]) (.cons p2 (.cons p3 (.cons p908591 .nil))) (by decide +kernel)
private theorem p12364106357 : Nat.Prime 12364106357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (441575227, 1)]) (.cons p2 (.cons p7 (.cons p441575227 .nil))) (by decide +kernel)
private theorem row27797 : Covered 27797 27798 :=
  one (certified_pair (j:=27797) (d:=723) p12364104911 p12364106357 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p46457 : Nat.Prime 46457 :=
  certified_prime (a:=3) (f:=[(2, 3), (5807, 1)]) (.cons p2 (.cons p5807 .nil)) (by decide +kernel)
private theorem p12364995121 : Nat.Prime 12364995121 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (1109, 1), (46457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1109 (.cons p46457 .nil))))) (by decide +kernel)
private theorem p17539 : Nat.Prime 17539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p79 .nil)))) (by decide +kernel)
private theorem p43847501 : Nat.Prime 43847501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 4), (17539, 1)]) (.cons p2 (.cons p5 (.cons p17539 .nil))) (by decide +kernel)
private theorem p12364995283 : Nat.Prime 12364995283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (43847501, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p43847501 .nil)))) (by decide +kernel)
private theorem row27798 : Covered 27798 27799 :=
  one (certified_pair (j:=27798) (d:=81) p12364995121 p12364995283 (by decide +kernel))
private theorem p55609 : Nat.Prime 55609 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 .nil)))) (by decide +kernel)
private theorem p213204907 : Nat.Prime 213204907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (71, 1), (55609, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p55609 .nil)))) (by decide +kernel)
private theorem p12365884607 : Nat.Prime 12365884607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (213204907, 1)]) (.cons p2 (.cons p29 (.cons p213204907 .nil))) (by decide +kernel)
private theorem p21391 : Nat.Prime 21391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p2695267 : Nat.Prime 2695267 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (21391, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p21391 .nil)))) (by decide +kernel)
private theorem p12365884997 : Nat.Prime 12365884997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (37, 1), (2695267, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p2695267 .nil)))) (by decide +kernel)
private theorem row27799 : Covered 27799 27800 :=
  one (certified_pair (j:=27799) (d:=195) p12365884607 p12365884997 (by decide +kernel))
private theorem p13903 : Nat.Prime 13903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 .nil)))) (by decide +kernel)
private theorem p40680179 : Nat.Prime 40680179 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (19, 1), (13903, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p13903 .nil))))) (by decide +kernel)
private theorem p6183387209 : Nat.Prime 6183387209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (40680179, 1)]) (.cons p2 (.cons p19 (.cons p40680179 .nil))) (by decide +kernel)
private theorem p12366774419 : Nat.Prime 12366774419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6183387209, 1)]) (.cons p2 (.cons p6183387209 .nil)) (by decide +kernel)
private theorem p12366774449 : Nat.Prime 12366774449 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 3), (31, 1), (157, 1), (463, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p157 (.cons p463 .nil))))) (by decide +kernel)
private theorem row27800 : Covered 27800 27801 :=
  one (certified_pair (j:=27800) (d:=15) p12366774419 p12366774449 (by decide +kernel))
private theorem p9431 : Nat.Prime 9431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p10204343 : Nat.Prime 10204343 :=
  certified_prime (a:=5) (f:=[(2, 1), (541, 1), (9431, 1)]) (.cons p2 (.cons p541 (.cons p9431 .nil))) (by decide +kernel)
private theorem p12367663717 : Nat.Prime 12367663717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (101, 1), (10204343, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p10204343 .nil)))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p12367664479 : Nat.Prime 12367664479 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (61, 1), (181, 1), (4787, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p181 (.cons p4787 .nil)))))) (by decide +kernel)
private theorem row27801 : Covered 27801 27802 :=
  one (certified_pair (j:=27801) (d:=381) p12367663717 p12367664479 (by decide +kernel))
private theorem p8447 : Nat.Prime 8447 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p41 (.cons p103 .nil))) (by decide +kernel)
private theorem p12368553539 : Nat.Prime 12368553539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (31, 1), (113, 1), (8447, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 (.cons p113 (.cons p8447 .nil)))))) (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p92779 : Nat.Prime 92779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (47, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p12368554049 : Nat.Prime 12368554049 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (2083, 1), (92779, 1)]) (.cons p2 (.cons p2083 (.cons p92779 .nil))) (by decide +kernel)
private theorem row27802 : Covered 27802 27803 :=
  one (certified_pair (j:=27802) (d:=255) p12368553539 p12368554049 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p6421 : Nat.Prime 6421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p5149643 : Nat.Prime 5149643 :=
  certified_prime (a:=2) (f:=[(2, 1), (401, 1), (6421, 1)]) (.cons p2 (.cons p401 (.cons p6421 .nil))) (by decide +kernel)
private theorem p12369442487 : Nat.Prime 12369442487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1201, 1), (5149643, 1)]) (.cons p2 (.cons p1201 (.cons p5149643 .nil))) (by decide +kernel)
private theorem p5779 : Nat.Prime 5779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p23117 : Nat.Prime 23117 :=
  certified_prime (a:=2) (f:=[(2, 2), (5779, 1)]) (.cons p2 (.cons p5779 .nil)) (by decide +kernel)
private theorem p63109411 : Nat.Prime 63109411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (23117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p23117 .nil)))))) (by decide +kernel)
private theorem p12369444557 : Nat.Prime 12369444557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (63109411, 1)]) (.cons p2 (.cons p7 (.cons p63109411 .nil))) (by decide +kernel)
private theorem row27803 : Covered 27803 27804 :=
  one (certified_pair (j:=27803) (d:=1035) p12369442487 p12369444557 (by decide +kernel))
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p12370333207 : Nat.Prime 12370333207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (29, 1), (271, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p271 (.cons p3407 .nil))))))) (by decide +kernel)
private theorem p145417 : Nat.Prime 145417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p83 .nil)))) (by decide +kernel)
private theorem p12370333357 : Nat.Prime 12370333357 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (17, 1), (139, 1), (145417, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p139 (.cons p145417 .nil))))) (by decide +kernel)
private theorem row27804 : Covered 27804 27805 :=
  one (certified_pair (j:=27804) (d:=75) p12370333207 p12370333357 (by decide +kernel))
private theorem p93523 : Nat.Prime 93523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p109 .nil))))) (by decide +kernel)
private theorem p12371222441 : Nat.Prime 12371222441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (3307, 1), (93523, 1)]) (.cons p2 (.cons p5 (.cons p3307 (.cons p93523 .nil)))) (by decide +kernel)
private theorem p101403473 : Nat.Prime 101403473 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (107, 1), (971, 1)]) (.cons p2 (.cons p61 (.cons p107 (.cons p971 .nil)))) (by decide +kernel)
private theorem p12371223707 : Nat.Prime 12371223707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (101403473, 1)]) (.cons p2 (.cons p61 (.cons p101403473 .nil))) (by decide +kernel)
private theorem row27805 : Covered 27805 27806 :=
  one (certified_pair (j:=27805) (d:=633) p12371222441 p12371223707 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p12372112769 : Nat.Prime 12372112769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (41, 1), (1039, 1), (2269, 1)]) (.cons p2 (.cons p41 (.cons p1039 (.cons p2269 .nil)))) (by decide +kernel)
private theorem p849733 : Nat.Prime 849733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (419, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p419 .nil)))) (by decide +kernel)
private theorem p33989321 : Nat.Prime 33989321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (849733, 1)]) (.cons p2 (.cons p5 (.cons p849733 .nil))) (by decide +kernel)
private theorem p67978643 : Nat.Prime 67978643 :=
  certified_prime (a:=2) (f:=[(2, 1), (33989321, 1)]) (.cons p2 (.cons p33989321 .nil)) (by decide +kernel)
private theorem p12372113027 : Nat.Prime 12372113027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (67978643, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p67978643 .nil)))) (by decide +kernel)
private theorem row27806 : Covered 27806 27807 :=
  one (certified_pair (j:=27806) (d:=129) p12372112769 p12372113027 (by decide +kernel))
private theorem p12373002157 : Nat.Prime 12373002157 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (71, 1), (139, 1), (191, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p139 (.cons p191 (.cons p547 .nil)))))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p37511 : Nat.Prime 37511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p12373003351 : Nat.Prime 12373003351 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (733, 1), (37511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p733 (.cons p37511 .nil))))) (by decide +kernel)
private theorem row27807 : Covered 27807 27808 :=
  one (certified_pair (j:=27807) (d:=597) p12373002157 p12373003351 (by decide +kernel))
private theorem p8419 : Nat.Prime 8419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p734879 : Nat.Prime 734879 :=
  certified_prime (a:=13) (f:=[(2, 1), (109, 1), (3371, 1)]) (.cons p2 (.cons p109 (.cons p3371 .nil))) (by decide +kernel)
private theorem p12373892603 : Nat.Prime 12373892603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (8419, 1), (734879, 1)]) (.cons p2 (.cons p8419 (.cons p734879 .nil))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p18196901 : Nat.Prime 18196901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (283, 1), (643, 1)]) (.cons p2 (.cons p5 (.cons p283 (.cons p643 .nil)))) (by decide +kernel)
private theorem p12373892681 : Nat.Prime 12373892681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (18196901, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p18196901 .nil)))) (by decide +kernel)
private theorem row27808 : Covered 27808 27809 :=
  one (certified_pair (j:=27808) (d:=39) p12373892603 p12373892681 (by decide +kernel))
private theorem p49037 : Nat.Prime 49037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p12374781173 : Nat.Prime 12374781173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (211, 1), (49037, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p211 (.cons p49037 .nil))))) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2097421 : Nat.Prime 2097421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2689 .nil))))) (by decide +kernel)
private theorem p247495679 : Nat.Prime 247495679 :=
  certified_prime (a:=7) (f:=[(2, 1), (59, 1), (2097421, 1)]) (.cons p2 (.cons p59 (.cons p2097421 .nil))) (by decide +kernel)
private theorem p12374783951 : Nat.Prime 12374783951 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 2), (247495679, 1)]) (.cons p2 (.cons p5 (.cons p247495679 .nil))) (by decide +kernel)
private theorem row27809 : Covered 27809 27810 :=
  one (certified_pair (j:=27809) (d:=1389) p12374781173 p12374783951 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p97583 : Nat.Prime 97583 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (503, 1)]) (.cons p2 (.cons p97 (.cons p503 .nil))) (by decide +kernel)
private theorem p12375671227 : Nat.Prime 12375671227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (919, 1), (97583, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p919 (.cons p97583 .nil))))) (by decide +kernel)
private theorem p2946589 : Nat.Prime 2946589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (53, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p53 (.cons p113 .nil))))) (by decide +kernel)
private theorem p12375673801 : Nat.Prime 12375673801 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (2946589, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2946589 .nil))))) (by decide +kernel)
private theorem row27810 : Covered 27810 27811 :=
  one (certified_pair (j:=27810) (d:=1287) p12375671227 p12375673801 (by decide +kernel))
private theorem p46229 : Nat.Prime 46229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p92459 : Nat.Prime 92459 :=
  certified_prime (a:=2) (f:=[(2, 1), (46229, 1)]) (.cons p2 (.cons p46229 .nil)) (by decide +kernel)
private theorem p269055691 : Nat.Prime 269055691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (97, 1), (92459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p92459 .nil))))) (by decide +kernel)
private theorem p12376561787 : Nat.Prime 12376561787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (269055691, 1)]) (.cons p2 (.cons p23 (.cons p269055691 .nil))) (by decide +kernel)
private theorem p11545301 : Nat.Prime 11545301 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 2), (13, 1), (83, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83 (.cons p107 .nil))))) (by decide +kernel)
private theorem p23090603 : Nat.Prime 23090603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11545301, 1)]) (.cons p2 (.cons p11545301 .nil)) (by decide +kernel)
private theorem p12376563209 : Nat.Prime 12376563209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (67, 1), (23090603, 1)]) (.cons p2 (.cons p67 (.cons p23090603 .nil))) (by decide +kernel)
private theorem row27811 : Covered 27811 27812 :=
  one (certified_pair (j:=27811) (d:=711) p12376561787 p12376563209 (by decide +kernel))
private theorem p2039119 : Nat.Prime 2039119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (31, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p577 .nil))))) (by decide +kernel)
private theorem p12377452331 : Nat.Prime 12377452331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (607, 1), (2039119, 1)]) (.cons p2 (.cons p5 (.cons p607 (.cons p2039119 .nil)))) (by decide +kernel)
private theorem p2065663 : Nat.Prime 2065663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (41, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p311 .nil)))) (by decide +kernel)
private theorem p12377452697 : Nat.Prime 12377452697 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (7, 1), (107, 1), (2065663, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p2065663 .nil)))) (by decide +kernel)
private theorem row27812 : Covered 27812 27813 :=
  one (certified_pair (j:=27812) (d:=183) p12377452331 p12377452697 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p147151 : Nat.Prime 147151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p206305703 : Nat.Prime 206305703 :=
  certified_prime (a:=5) (f:=[(2, 1), (701, 1), (147151, 1)]) (.cons p2 (.cons p701 (.cons p147151 .nil))) (by decide +kernel)
private theorem p12378342181 : Nat.Prime 12378342181 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (206305703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p206305703 .nil)))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p32746939 : Nat.Prime 32746939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (883, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p883 .nil)))) (by decide +kernel)
private theorem p12378342943 : Nat.Prime 12378342943 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (32746939, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p32746939 .nil)))) (by decide +kernel)
private theorem row27813 : Covered 27813 27814 :=
  one (certified_pair (j:=27813) (d:=381) p12378342181 p12378342943 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1036613 : Nat.Prime 1036613 :=
  certified_prime (a:=2) (f:=[(2, 2), (337, 1), (769, 1)]) (.cons p2 (.cons p337 (.cons p769 .nil))) (by decide +kernel)
private theorem p12379232447 : Nat.Prime 12379232447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (853, 1), (1036613, 1)]) (.cons p2 (.cons p7 (.cons p853 (.cons p1036613 .nil)))) (by decide +kernel)
private theorem p42394633 : Nat.Prime 42394633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (127, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p1987 .nil))))) (by decide +kernel)
private theorem p12379232837 : Nat.Prime 12379232837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (73, 1), (42394633, 1)]) (.cons p2 (.cons p73 (.cons p42394633 .nil))) (by decide +kernel)
private theorem row27814 : Covered 27814 27815 :=
  one (certified_pair (j:=27814) (d:=195) p12379232447 p12379232837 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2017621 : Nat.Prime 2017621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1019 .nil))))) (by decide +kernel)
private theorem p12380122457 : Nat.Prime 12380122457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (59, 1), (2017621, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p2017621 .nil)))) (by decide +kernel)
private theorem p11069 : Nat.Prime 11069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2767, 1)]) (.cons p2 (.cons p2767 .nil)) (by decide +kernel)
private theorem p22369 : Nat.Prime 22369 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p12380123051 : Nat.Prime 12380123051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (11069, 1), (22369, 1)]) (.cons p2 (.cons p5 (.cons p11069 (.cons p22369 .nil)))) (by decide +kernel)
private theorem row27815 : Covered 27815 27816 :=
  one (certified_pair (j:=27815) (d:=297) p12380122457 p12380123051 (by decide +kernel))
private theorem p12381012817 : Nat.Prime 12381012817 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (37, 1), (2273, 1), (3067, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p2273 (.cons p3067 .nil))))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12381012979 : Nat.Prime 12381012979 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (1733, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p1733 (.cons p2161 .nil)))))) (by decide +kernel)
private theorem row27816 : Covered 27816 27817 :=
  one (certified_pair (j:=27816) (d:=81) p12381012817 p12381012979 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p12381902807 : Nat.Prime 12381902807 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 3), (13, 1), (619, 1), (2243, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p619 (.cons p2243 .nil))))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p8747 : Nat.Prime 8747 :=
  certified_prime (a:=2) (f:=[(2, 1), (4373, 1)]) (.cons p2 (.cons p4373 .nil)) (by decide +kernel)
private theorem p619095167 : Nat.Prime 619095167 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (823, 1), (8747, 1)]) (.cons p2 (.cons p43 (.cons p823 (.cons p8747 .nil)))) (by decide +kernel)
private theorem p12381903341 : Nat.Prime 12381903341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (619095167, 1)]) (.cons p2 (.cons p5 (.cons p619095167 .nil))) (by decide +kernel)
private theorem row27817 : Covered 27817 27818 :=
  one (certified_pair (j:=27817) (d:=267) p12381902807 p12381903341 (by decide +kernel))
private theorem p7027 : Nat.Prime 7027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p323243 : Nat.Prime 323243 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (7027, 1)]) (.cons p2 (.cons p23 (.cons p7027 .nil))) (by decide +kernel)
private theorem p101498303 : Nat.Prime 101498303 :=
  certified_prime (a:=5) (f:=[(2, 1), (157, 1), (323243, 1)]) (.cons p2 (.cons p157 (.cons p323243 .nil))) (by decide +kernel)
private theorem p12382792967 : Nat.Prime 12382792967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (61, 1), (101498303, 1)]) (.cons p2 (.cons p61 (.cons p101498303 .nil))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p37752419 : Nat.Prime 37752419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1301, 1), (1319, 1)]) (.cons p2 (.cons p11 (.cons p1301 (.cons p1319 .nil)))) (by decide +kernel)
private theorem p75504839 : Nat.Prime 75504839 :=
  certified_prime (a:=7) (f:=[(2, 1), (37752419, 1)]) (.cons p2 (.cons p37752419 .nil)) (by decide +kernel)
private theorem p12382793597 : Nat.Prime 12382793597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (75504839, 1)]) (.cons p2 (.cons p41 (.cons p75504839 .nil))) (by decide +kernel)
private theorem row27818 : Covered 27818 27819 :=
  one (certified_pair (j:=27818) (d:=315) p12382792967 p12382793597 (by decide +kernel))
private theorem p64498351 : Nat.Prime 64498351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (19, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p53 (.cons p61 .nil))))))) (by decide +kernel)
private theorem p12383683393 : Nat.Prime 12383683393 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 1), (64498351, 1)]) (.cons p2 (.cons p3 (.cons p64498351 .nil))) (by decide +kernel)
private theorem p4673 : Nat.Prime 4673 :=
  certified_prime (a:=3) (f:=[(2, 6), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p12383683651 : Nat.Prime 12383683651 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 3), (5, 2), (13, 1), (151, 1), (4673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p151 (.cons p4673 .nil)))))) (by decide +kernel)
private theorem row27819 : Covered 27819 27820 :=
  one (certified_pair (j:=27819) (d:=129) p12383683393 p12383683651 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p6203 : Nat.Prime 6203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p1091729 : Nat.Prime 1091729 :=
  certified_prime (a:=6) (f:=[(2, 4), (11, 1), (6203, 1)]) (.cons p2 (.cons p11 (.cons p6203 .nil))) (by decide +kernel)
private theorem p6192286889 : Nat.Prime 6192286889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (709, 1), (1091729, 1)]) (.cons p2 (.cons p709 (.cons p1091729 .nil))) (by decide +kernel)
private theorem p12384573779 : Nat.Prime 12384573779 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6192286889, 1)]) (.cons p2 (.cons p6192286889 .nil)) (by decide +kernel)
private theorem p10603231 : Nat.Prime 10603231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (23, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p12384573809 : Nat.Prime 12384573809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (73, 1), (10603231, 1)]) (.cons p2 (.cons p73 (.cons p10603231 .nil))) (by decide +kernel)
private theorem row27820 : Covered 27820 27821 :=
  one (certified_pair (j:=27820) (d:=15) p12384573779 p12384573809 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p562975639 : Nat.Prime 562975639 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (17, 1), (1091, 1), (5059, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1091 (.cons p5059 .nil))))) (by decide +kernel)
private theorem p12385464059 : Nat.Prime 12385464059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (562975639, 1)]) (.cons p2 (.cons p11 (.cons p562975639 .nil))) (by decide +kernel)
private theorem p10459 : Nat.Prime 10459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p18503 : Nat.Prime 18503 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (29, 2)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p1548183017 : Nat.Prime 1548183017 :=
  certified_prime (a:=3) (f:=[(2, 3), (10459, 1), (18503, 1)]) (.cons p2 (.cons p10459 (.cons p18503 .nil))) (by decide +kernel)
private theorem p12385464137 : Nat.Prime 12385464137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1548183017, 1)]) (.cons p2 (.cons p1548183017 .nil)) (by decide +kernel)
private theorem row27821 : Covered 27821 27822 :=
  one (certified_pair (j:=27821) (d:=39) p12385464059 p12385464137 (by decide +kernel))
private theorem p24623 : Nat.Prime 24623 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (947, 1)]) (.cons p2 (.cons p13 (.cons p947 .nil))) (by decide +kernel)
private theorem p2064392321 : Nat.Prime 2064392321 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 1), (131, 1), (24623, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p24623 .nil)))) (by decide +kernel)
private theorem p12386353927 : Nat.Prime 12386353927 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2064392321, 1)]) (.cons p2 (.cons p3 (.cons p2064392321 .nil))) (by decide +kernel)
private theorem p22621 : Nat.Prime 22621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p68813083 : Nat.Prime 68813083 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (13, 2), (22621, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p22621 .nil)))) (by decide +kernel)
private theorem p12386354941 : Nat.Prime 12386354941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (68813083, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p68813083 .nil)))) (by decide +kernel)
private theorem row27822 : Covered 27822 27823 :=
  one (certified_pair (j:=27822) (d:=507) p12386353927 p12386354941 (by decide +kernel))
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p884803193 : Nat.Prime 884803193 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (13, 1), (23, 1), (7549, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 (.cons p7549 .nil))))) (by decide +kernel)
private theorem p12387244703 : Nat.Prime 12387244703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (884803193, 1)]) (.cons p2 (.cons p7 (.cons p884803193 .nil))) (by decide +kernel)
private theorem p123872449 : Nat.Prime 123872449 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (7, 1), (37, 1), (47, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p47 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p12387244901 : Nat.Prime 12387244901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (123872449, 1)]) (.cons p2 (.cons p5 (.cons p123872449 .nil))) (by decide +kernel)
private theorem row27823 : Covered 27823 27824 :=
  one (certified_pair (j:=27823) (d:=99) p12387244703 p12387244901 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p12388134851 : Nat.Prime 12388134851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (13, 1), (1201, 1), (2267, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p1201 (.cons p2267 .nil)))))) (by decide +kernel)
private theorem p15101 : Nat.Prime 15101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p12388135553 : Nat.Prime 12388135553 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (13, 1), (17, 1), (29, 1), (15101, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p29 (.cons p15101 .nil))))) (by decide +kernel)
private theorem row27824 : Covered 27824 27825 :=
  one (certified_pair (j:=27824) (d:=351) p12388134851 p12388135553 (by decide +kernel))
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p8111 : Nat.Prime 8111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p502883 : Nat.Prime 502883 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (8111, 1)]) (.cons p2 (.cons p31 (.cons p8111 .nil))) (by decide +kernel)
private theorem p12389025589 : Nat.Prime 12389025589 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (2053, 1), (502883, 1)]) (.cons p2 (.cons p3 (.cons p2053 (.cons p502883 .nil)))) (by decide +kernel)
private theorem p10337 : Nat.Prime 10337 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p1736617 : Nat.Prime 1736617 :=
  certified_prime (a:=30) (f:=[(2, 3), (3, 1), (7, 1), (10337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10337 .nil)))) (by decide +kernel)
private theorem p12389025679 : Nat.Prime 12389025679 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (41, 1), (1736617, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p1736617 .nil))))) (by decide +kernel)
private theorem row27825 : Covered 27825 27826 :=
  one (certified_pair (j:=27825) (d:=45) p12389025589 p12389025679 (by decide +kernel))
private theorem p144068783 : Nat.Prime 144068783 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (13, 2), (38749, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p38749 .nil)))) (by decide +kernel)
private theorem p12389915339 : Nat.Prime 12389915339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (144068783, 1)]) (.cons p2 (.cons p43 (.cons p144068783 .nil))) (by decide +kernel)
private theorem p503819 : Nat.Prime 503819 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (53, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1548739607 : Nat.Prime 1548739607 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (53, 1), (503819, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p503819 .nil)))) (by decide +kernel)
private theorem p12389916857 : Nat.Prime 12389916857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1548739607, 1)]) (.cons p2 (.cons p1548739607 .nil)) (by decide +kernel)
private theorem row27826 : Covered 27826 27827 :=
  one (certified_pair (j:=27826) (d:=759) p12389915339 p12389916857 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p220933 : Nat.Prime 220933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (17, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p885057599 : Nat.Prime 885057599 :=
  certified_prime (a:=17) (f:=[(2, 1), (2003, 1), (220933, 1)]) (.cons p2 (.cons p2003 (.cons p220933 .nil))) (by decide +kernel)
private theorem p12390806387 : Nat.Prime 12390806387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (885057599, 1)]) (.cons p2 (.cons p7 (.cons p885057599 .nil))) (by decide +kernel)
private theorem p26053 : Nat.Prime 26053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p12390806801 : Nat.Prime 12390806801 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 2), (29, 1), (41, 1), (26053, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p41 (.cons p26053 .nil))))) (by decide +kernel)
private theorem row27827 : Covered 27827 27828 :=
  one (certified_pair (j:=27827) (d:=207) p12390806387 p12390806801 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12391696927 : Nat.Prime 12391696927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (7, 2), (29, 1), (167, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p167 (.cons p967 .nil)))))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p218641 : Nat.Prime 218641 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p911 .nil)))) (by decide +kernel)
private theorem p12391697317 : Nat.Prime 12391697317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (4723, 1), (218641, 1)]) (.cons p2 (.cons p3 (.cons p4723 (.cons p218641 .nil)))) (by decide +kernel)
private theorem row27828 : Covered 27828 27829 :=
  one (certified_pair (j:=27828) (d:=195) p12391696927 p12391697317 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p59023 : Nat.Prime 59023 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (1093, 1)]) (.cons p2 (.cons p3 (.cons p1093 .nil))) (by decide +kernel)
private theorem p12392587127 : Nat.Prime 12392587127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (61, 1), (1721, 1), (59023, 1)]) (.cons p2 (.cons p61 (.cons p1721 (.cons p59023 .nil)))) (by decide +kernel)
private theorem p761777 : Nat.Prime 761777 :=
  certified_prime (a:=3) (f:=[(2, 4), (47, 1), (1013, 1)]) (.cons p2 (.cons p47 (.cons p1013 .nil))) (by decide +kernel)
private theorem p12392588237 : Nat.Prime 12392588237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (83, 1), (761777, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p761777 .nil)))) (by decide +kernel)
private theorem row27829 : Covered 27829 27830 :=
  one (certified_pair (j:=27829) (d:=555) p12392587127 p12392588237 (by decide +kernel))
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p151343 : Nat.Prime 151343 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (2441, 1)]) (.cons p2 (.cons p31 (.cons p2441 .nil))) (by decide +kernel)
private theorem p12393478271 : Nat.Prime 12393478271 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (431, 1), (151343, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p431 (.cons p151343 .nil))))) (by decide +kernel)
private theorem p9277 : Nat.Prime 9277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p55663 : Nat.Prime 55663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9277, 1)]) (.cons p2 (.cons p3 (.cons p9277 .nil))) (by decide +kernel)
private theorem p12393478277 : Nat.Prime 12393478277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (55663, 2)]) (.cons p2 (.cons p55663 .nil)) (by decide +kernel)
private theorem row27830 : Covered 27830 27831 :=
  one (certified_pair (j:=27830) (d:=3) p12393478271 p12393478277 (by decide +kernel))
private theorem p39799 : Nat.Prime 39799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2547137 : Nat.Prime 2547137 :=
  certified_prime (a:=3) (f:=[(2, 6), (39799, 1)]) (.cons p2 (.cons p39799 .nil)) (by decide +kernel)
private theorem p12394368643 : Nat.Prime 12394368643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (811, 1), (2547137, 1)]) (.cons p2 (.cons p3 (.cons p811 (.cons p2547137 .nil)))) (by decide +kernel)
private theorem p16301 : Nat.Prime 16301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p32603 : Nat.Prime 32603 :=
  certified_prime (a:=2) (f:=[(2, 1), (16301, 1)]) (.cons p2 (.cons p16301 .nil)) (by decide +kernel)
private theorem p978091 : Nat.Prime 978091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (32603, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p32603 .nil)))) (by decide +kernel)
private theorem p12394369153 : Nat.Prime 12394369153 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 7), (3, 2), (11, 1), (978091, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p978091 .nil)))) (by decide +kernel)
private theorem row27831 : Covered 27831 27832 :=
  one (certified_pair (j:=27831) (d:=255) p12394368643 p12394369153 (by decide +kernel))
private theorem p9743 : Nat.Prime 9743 :=
  certified_prime (a:=5) (f:=[(2, 1), (4871, 1)]) (.cons p2 (.cons p4871 .nil)) (by decide +kernel)
private theorem p136403 : Nat.Prime 136403 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (9743, 1)]) (.cons p2 (.cons p7 (.cons p9743 .nil))) (by decide +kernel)
private theorem p272807 : Nat.Prime 272807 :=
  certified_prime (a:=5) (f:=[(2, 1), (136403, 1)]) (.cons p2 (.cons p136403 .nil)) (by decide +kernel)
private theorem p20187719 : Nat.Prime 20187719 :=
  certified_prime (a:=13) (f:=[(2, 1), (37, 1), (272807, 1)]) (.cons p2 (.cons p37 (.cons p272807 .nil))) (by decide +kernel)
private theorem p12395259467 : Nat.Prime 12395259467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (307, 1), (20187719, 1)]) (.cons p2 (.cons p307 (.cons p20187719 .nil))) (by decide +kernel)
private theorem p16319 : Nat.Prime 16319 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (199, 1)]) (.cons p2 (.cons p41 (.cons p199 .nil))) (by decide +kernel)
private theorem p12395259641 : Nat.Prime 12395259641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (1117, 1), (16319, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1117 (.cons p16319 .nil))))) (by decide +kernel)
private theorem row27832 : Covered 27832 27833 :=
  one (certified_pair (j:=27832) (d:=87) p12395259467 p12395259641 (by decide +kernel))
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p41981 : Nat.Prime 41981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2099, 1)]) (.cons p2 (.cons p5 (.cons p2099 .nil))) (by decide +kernel)
private theorem p12396149681 : Nat.Prime 12396149681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (3691, 1), (41981, 1)]) (.cons p2 (.cons p5 (.cons p3691 (.cons p41981 .nil)))) (by decide +kernel)
private theorem p198529 : Nat.Prime 198529 :=
  certified_prime (a:=17) (f:=[(2, 7), (3, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p442719671 : Nat.Prime 442719671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (223, 1), (198529, 1)]) (.cons p2 (.cons p5 (.cons p223 (.cons p198529 .nil)))) (by decide +kernel)
private theorem p885439343 : Nat.Prime 885439343 :=
  certified_prime (a:=5) (f:=[(2, 1), (442719671, 1)]) (.cons p2 (.cons p442719671 .nil)) (by decide +kernel)
private theorem p12396150803 : Nat.Prime 12396150803 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (885439343, 1)]) (.cons p2 (.cons p7 (.cons p885439343 .nil))) (by decide +kernel)
private theorem row27833 : Covered 27833 27834 :=
  one (certified_pair (j:=27833) (d:=561) p12396149681 p12396150803 (by decide +kernel))
private theorem p55201 : Nat.Prime 55201 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12397040581 : Nat.Prime 12397040581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (197, 1), (55201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p197 (.cons p55201 .nil)))))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p141161 : Nat.Prime 141161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3529, 1)]) (.cons p2 (.cons p5 (.cons p3529 .nil))) (by decide +kernel)
private theorem p12397041343 : Nat.Prime 12397041343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (41, 1), (141161, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p41 (.cons p141161 .nil)))))) (by decide +kernel)
private theorem row27834 : Covered 27834 27835 :=
  one (certified_pair (j:=27834) (d:=381) p12397040581 p12397041343 (by decide +kernel))
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p206632177 : Nat.Prime 206632177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (773, 1), (5569, 1)]) (.cons p2 (.cons p3 (.cons p773 (.cons p5569 .nil)))) (by decide +kernel)
private theorem p1239793063 : Nat.Prime 1239793063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (206632177, 1)]) (.cons p2 (.cons p3 (.cons p206632177 .nil))) (by decide +kernel)
private theorem p12397930631 : Nat.Prime 12397930631 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1239793063, 1)]) (.cons p2 (.cons p5 (.cons p1239793063 .nil))) (by decide +kernel)
private theorem p14797 : Nat.Prime 14797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p12397932797 : Nat.Prime 12397932797 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (29, 1), (31, 1), (233, 1), (14797, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p233 (.cons p14797 .nil))))) (by decide +kernel)
private theorem row27835 : Covered 27835 27836 :=
  one (certified_pair (j:=27835) (d:=1083) p12397930631 p12397932797 (by decide +kernel))
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p13023973 : Nat.Prime 13023973 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (17, 1), (1637, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p1637 .nil))))) (by decide +kernel)
private theorem p12398822297 : Nat.Prime 12398822297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (13023973, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p13023973 .nil)))) (by decide +kernel)
private theorem p56843 : Nat.Prime 56843 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (293, 1)]) (.cons p2 (.cons p97 (.cons p293 .nil))) (by decide +kernel)
private theorem p74691703 : Nat.Prime 74691703 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (73, 1), (56843, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p56843 .nil)))) (by decide +kernel)
private theorem p12398822699 : Nat.Prime 12398822699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (83, 1), (74691703, 1)]) (.cons p2 (.cons p83 (.cons p74691703 .nil))) (by decide +kernel)
private theorem row27836 : Covered 27836 27837 :=
  one (certified_pair (j:=27836) (d:=201) p12398822297 p12398822699 (by decide +kernel))
private theorem p2248769 : Nat.Prime 2248769 :=
  certified_prime (a:=3) (f:=[(2, 6), (41, 1), (857, 1)]) (.cons p2 (.cons p41 (.cons p857 .nil))) (by decide +kernel)
private theorem p12399712267 : Nat.Prime 12399712267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (919, 1), (2248769, 1)]) (.cons p2 (.cons p3 (.cons p919 (.cons p2248769 .nil)))) (by decide +kernel)
private theorem p1043747 : Nat.Prime 1043747 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (19, 1), (227, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p227 .nil)))) (by decide +kernel)
private theorem p12399714361 : Nat.Prime 12399714361 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 3), (5, 1), (11, 1), (1043747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1043747 .nil))))) (by decide +kernel)
private theorem row27837 : Covered 27837 27838 :=
  one (certified_pair (j:=27837) (d:=1047) p12399712267 p12399714361 (by decide +kernel))
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p28669 : Nat.Prime 28669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (2389, 1)]) (.cons p2 (.cons p3 (.cons p2389 .nil))) (by decide +kernel)
private theorem p12400603937 : Nat.Prime 12400603937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (1931, 1), (28669, 1)]) (.cons p2 (.cons p7 (.cons p1931 (.cons p28669 .nil)))) (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p83417 : Nat.Prime 83417 :=
  certified_prime (a:=3) (f:=[(2, 3), (10427, 1)]) (.cons p2 (.cons p10427 .nil)) (by decide +kernel)
private theorem p12400604387 : Nat.Prime 12400604387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (239, 1), (311, 1), (83417, 1)]) (.cons p2 (.cons p239 (.cons p311 (.cons p83417 .nil)))) (by decide +kernel)
private theorem row27838 : Covered 27838 27839 :=
  one (certified_pair (j:=27838) (d:=225) p12400603937 p12400604387 (by decide +kernel))
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p26261 : Nat.Prime 26261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p6200747321 : Nat.Prime 6200747321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (5903, 1), (26261, 1)]) (.cons p2 (.cons p5 (.cons p5903 (.cons p26261 .nil)))) (by decide +kernel)
private theorem p12401494643 : Nat.Prime 12401494643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6200747321, 1)]) (.cons p2 (.cons p6200747321 .nil)) (by decide +kernel)
private theorem p94351 : Nat.Prime 94351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p12401495441 : Nat.Prime 12401495441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (31, 1), (53, 1), (94351, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p53 (.cons p94351 .nil))))) (by decide +kernel)
private theorem row27839 : Covered 27839 27840 :=
  one (certified_pair (j:=27839) (d:=399) p12401494643 p12401495441 (by decide +kernel))
private theorem p79502473 : Nat.Prime 79502473 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 4), (7, 1), (17, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p1031 .nil))))) (by decide +kernel)
private theorem p12402385789 : Nat.Prime 12402385789 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (79502473, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79502473 .nil)))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p21499 : Nat.Prime 21499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3583, 1)]) (.cons p2 (.cons p3 (.cons p3583 .nil))) (by decide +kernel)
private theorem p12402386119 : Nat.Prime 12402386119 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 5), (1187, 1), (21499, 1)]) (.cons p2 (.cons p3 (.cons p1187 (.cons p21499 .nil)))) (by decide +kernel)
private theorem row27840 : Covered 27840 27841 :=
  one (certified_pair (j:=27840) (d:=165) p12402385789 p12402386119 (by decide +kernel))
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p12941 : Nat.Prime 12941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p647 .nil))) (by decide +kernel)
private theorem p12403275569 : Nat.Prime 12403275569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (37, 1), (1619, 1), (12941, 1)]) (.cons p2 (.cons p37 (.cons p1619 (.cons p12941 .nil)))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8707 : Nat.Prime 8707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p12403278227 : Nat.Prime 12403278227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (389, 1), (1831, 1), (8707, 1)]) (.cons p2 (.cons p389 (.cons p1831 (.cons p8707 .nil)))) (by decide +kernel)
private theorem row27841 : Covered 27841 27842 :=
  one (certified_pair (j:=27841) (d:=1329) p12403275569 p12403278227 (by decide +kernel))
private theorem p129361 : Nat.Prime 129361 :=
  certified_prime (a:=52) (f:=[(2, 4), (3, 1), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p1550520947 : Nat.Prime 1550520947 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (461, 1), (129361, 1)]) (.cons p2 (.cons p13 (.cons p461 (.cons p129361 .nil)))) (by decide +kernel)
private theorem p12404167577 : Nat.Prime 12404167577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1550520947, 1)]) (.cons p2 (.cons p1550520947 .nil)) (by decide +kernel)
private theorem p27847 : Nat.Prime 27847 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p25842017 : Nat.Prime 25842017 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (27847, 1)]) (.cons p2 (.cons p29 (.cons p27847 .nil))) (by decide +kernel)
private theorem p1240416817 : Nat.Prime 1240416817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (25842017, 1)]) (.cons p2 (.cons p3 (.cons p25842017 .nil))) (by decide +kernel)
private theorem p12404168171 : Nat.Prime 12404168171 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (1240416817, 1)]) (.cons p2 (.cons p5 (.cons p1240416817 .nil))) (by decide +kernel)
private theorem row27842 : Covered 27842 27843 :=
  one (certified_pair (j:=27842) (d:=297) p12404167577 p12404168171 (by decide +kernel))
private theorem p98452847 : Nat.Prime 98452847 :=
  certified_prime (a:=5) (f:=[(2, 1), (167, 1), (281, 1), (1049, 1)]) (.cons p2 (.cons p167 (.cons p281 (.cons p1049 .nil)))) (by decide +kernel)
private theorem p12405058723 : Nat.Prime 12405058723 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (98452847, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p98452847 .nil)))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p12405059041 : Nat.Prime 12405059041 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (11, 1), (673, 1), (3491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p673 (.cons p3491 .nil)))))) (by decide +kernel)
private theorem row27843 : Covered 27843 27844 :=
  one (certified_pair (j:=27843) (d:=159) p12405058723 p12405059041 (by decide +kernel))
private theorem p15737 : Nat.Prime 15737 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (281, 1)]) (.cons p2 (.cons p7 (.cons p281 .nil))) (by decide +kernel)
private theorem p12405949211 : Nat.Prime 12405949211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (2543, 1), (15737, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p2543 (.cons p15737 .nil))))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p510617 : Nat.Prime 510617 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (769, 1)]) (.cons p2 (.cons p83 (.cons p769 .nil))) (by decide +kernel)
private theorem p12405950633 : Nat.Prime 12405950633 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (3037, 1), (510617, 1)]) (.cons p2 (.cons p3037 (.cons p510617 .nil))) (by decide +kernel)
private theorem row27844 : Covered 27844 27845 :=
  one (certified_pair (j:=27844) (d:=711) p12405949211 p12405950633 (by decide +kernel))
private theorem p55691 : Nat.Prime 55691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5569, 1)]) (.cons p2 (.cons p5 (.cons p5569 .nil))) (by decide +kernel)
private theorem p1240684099 : Nat.Prime 1240684099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (79, 1), (55691, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p79 (.cons p55691 .nil))))) (by decide +kernel)
private theorem p12406840991 : Nat.Prime 12406840991 :=
  certified_prime_with_fuel (fuel:=34) (a:=31) (f:=[(2, 1), (5, 1), (1240684099, 1)]) (.cons p2 (.cons p5 (.cons p1240684099 .nil))) (by decide +kernel)
private theorem p12406840997 : Nat.Prime 12406840997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (61, 2), (83, 2)]) (.cons p2 (.cons p11 (.cons p61 (.cons p83 .nil)))) (by decide +kernel)
private theorem row27845 : Covered 27845 27846 :=
  one (certified_pair (j:=27845) (d:=3) p12406840991 p12406840997 (by decide +kernel))
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p4281481 : Nat.Prime 4281481 :=
  certified_prime (a:=38) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1699 .nil))))) (by decide +kernel)
private theorem p12407731939 : Nat.Prime 12407731939 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (4281481, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p4281481 .nil))))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p12407732257 : Nat.Prime 12407732257 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 5), (3, 1), (41, 1), (991, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p991 (.cons p3181 .nil))))) (by decide +kernel)
private theorem row27846 : Covered 27846 27847 :=
  one (certified_pair (j:=27846) (d:=159) p12407731939 p12407732257 (by decide +kernel))
private theorem p5914501 : Nat.Prime 5914501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (3943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3943 .nil)))) (by decide +kernel)
private theorem p12408623099 : Nat.Prime 12408623099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1049, 1), (5914501, 1)]) (.cons p2 (.cons p1049 (.cons p5914501 .nil))) (by decide +kernel)
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p7219 : Nat.Prime 7219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p433141 : Nat.Prime 433141 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7219, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7219 .nil)))) (by decide +kernel)
private theorem p12408623369 : Nat.Prime 12408623369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (3581, 1), (433141, 1)]) (.cons p2 (.cons p3581 (.cons p433141 .nil))) (by decide +kernel)
private theorem row27847 : Covered 27847 27848 :=
  one (certified_pair (j:=27847) (d:=135) p12408623099 p12408623369 (by decide +kernel))
private theorem p4714861 : Nat.Prime 4714861 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (179, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 (.cons p439 .nil))))) (by decide +kernel)
private theorem p12409514153 : Nat.Prime 12409514153 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (47, 1), (4714861, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p4714861 .nil)))) (by decide +kernel)
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p59107 : Nat.Prime 59107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9851, 1)]) (.cons p2 (.cons p3 (.cons p9851 .nil))) (by decide +kernel)
private theorem p12409514651 : Nat.Prime 12409514651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (17, 1), (19, 1), (59107, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p19 (.cons p59107 .nil)))))) (by decide +kernel)
private theorem row27848 : Covered 27848 27849 :=
  one (certified_pair (j:=27848) (d:=249) p12409514153 p12409514651 (by decide +kernel))
private theorem p12410405281 : Nat.Prime 12410405281 :=
  certified_prime_with_fuel (fuel:=34) (a:=41) (f:=[(2, 5), (3, 4), (5, 1), (7, 1), (13, 1), (17, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p619 .nil))))))) (by decide +kernel)
private theorem p7689223 : Nat.Prime 7689223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (23, 1), (41, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p151 .nil))))) (by decide +kernel)
private theorem p12410405923 : Nat.Prime 12410405923 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (269, 1), (7689223, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p7689223 .nil)))) (by decide +kernel)
private theorem row27849 : Covered 27849 27850 :=
  one (certified_pair (j:=27849) (d:=321) p12410405281 p12410405923 (by decide +kernel))
private theorem p12411296801 : Nat.Prime 12411296801 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (5, 2), (7, 1), (23, 1), (173, 1), (557, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p173 (.cons p557 .nil)))))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p1195463 : Nat.Prime 1195463 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (4363, 1)]) (.cons p2 (.cons p137 (.cons p4363 .nil))) (by decide +kernel)
private theorem p12411296867 : Nat.Prime 12411296867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (179, 1), (1195463, 1)]) (.cons p2 (.cons p29 (.cons p179 (.cons p1195463 .nil)))) (by decide +kernel)
private theorem row27850 : Covered 27850 27851 :=
  one (certified_pair (j:=27850) (d:=33) p12411296801 p12411296867 (by decide +kernel))
private theorem p10753 : Nat.Prime 10753 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6206093951 : Nat.Prime 6206093951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (17, 1), (97, 1), (10753, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p97 (.cons p10753 .nil)))))) (by decide +kernel)
private theorem p12412187903 : Nat.Prime 12412187903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6206093951, 1)]) (.cons p2 (.cons p6206093951 .nil)) (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p7159 : Nat.Prime 7159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p1193 .nil))) (by decide +kernel)
private theorem p12412188293 : Nat.Prime 12412188293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (3259, 1), (7159, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p3259 (.cons p7159 .nil))))) (by decide +kernel)
private theorem row27851 : Covered 27851 27852 :=
  one (certified_pair (j:=27851) (d:=195) p12412187903 p12412188293 (by decide +kernel))
private theorem p84761 : Nat.Prime 84761 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p689615497 : Nat.Prime 689615497 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (113, 1), (84761, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p84761 .nil)))) (by decide +kernel)
private theorem p12413078947 : Nat.Prime 12413078947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (689615497, 1)]) (.cons p2 (.cons p3 (.cons p689615497 .nil))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p12413079841 : Nat.Prime 12413079841 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (7, 2), (311, 1), (1697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p311 (.cons p1697 .nil)))))) (by decide +kernel)
private theorem row27852 : Covered 27852 27853 :=
  one (certified_pair (j:=27852) (d:=447) p12413078947 p12413079841 (by decide +kernel))
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p128053 : Nat.Prime 128053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (3557, 1)]) (.cons p2 (.cons p3 (.cons p3557 .nil))) (by decide +kernel)
private theorem p21256799 : Nat.Prime 21256799 :=
  certified_prime (a:=7) (f:=[(2, 1), (83, 1), (128053, 1)]) (.cons p2 (.cons p83 (.cons p128053 .nil))) (by decide +kernel)
private theorem p12413970617 : Nat.Prime 12413970617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (73, 1), (21256799, 1)]) (.cons p2 (.cons p73 (.cons p21256799 .nil))) (by decide +kernel)
private theorem p1133903 : Nat.Prime 1133903 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (37, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p37 (.cons p199 .nil))))) (by decide +kernel)
private theorem p15874643 : Nat.Prime 15874643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1133903, 1)]) (.cons p2 (.cons p7 (.cons p1133903 .nil))) (by decide +kernel)
private theorem p12413970827 : Nat.Prime 12413970827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (23, 1), (15874643, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p15874643 .nil)))) (by decide +kernel)
private theorem row27853 : Covered 27853 27854 :=
  one (certified_pair (j:=27853) (d:=105) p12413970617 p12413970827 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p436651 : Nat.Prime 436651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (41, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p71 .nil))))) (by decide +kernel)
private theorem p12414861233 : Nat.Prime 12414861233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (1777, 1), (436651, 1)]) (.cons p2 (.cons p1777 (.cons p436651 .nil))) (by decide +kernel)
private theorem p9619 : Nat.Prime 9619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p2827987 : Nat.Prime 2827987 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (9619, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9619 .nil)))) (by decide +kernel)
private theorem p12414862931 : Nat.Prime 12414862931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (439, 1), (2827987, 1)]) (.cons p2 (.cons p5 (.cons p439 (.cons p2827987 .nil)))) (by decide +kernel)
private theorem row27854 : Covered 27854 27855 :=
  one (certified_pair (j:=27854) (d:=849) p12414861233 p12414862931 (by decide +kernel))
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p12415753219 : Nat.Prime 12415753219 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (61, 1), (503, 1), (6131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 (.cons p503 (.cons p6131 .nil)))))) (by decide +kernel)
private theorem p384913 : Nat.Prime 384913 :=
  certified_prime (a:=30) (f:=[(2, 4), (3, 7), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p12415753729 : Nat.Prime 12415753729 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 9), (3, 2), (7, 1), (384913, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p384913 .nil)))) (by decide +kernel)
private theorem row27855 : Covered 27855 27856 :=
  one (certified_pair (j:=27855) (d:=255) p12415753219 p12415753729 (by decide +kernel))
private theorem p28087 : Nat.Prime 28087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p151 .nil)))) (by decide +kernel)
private theorem p12416644787 : Nat.Prime 12416644787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (13, 1), (347, 1), (28087, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p347 (.cons p28087 .nil))))) (by decide +kernel)
private theorem p40844227 : Nat.Prime 40844227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (251, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p251 (.cons p733 .nil))))) (by decide +kernel)
private theorem p12416645009 : Nat.Prime 12416645009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (19, 1), (40844227, 1)]) (.cons p2 (.cons p19 (.cons p40844227 .nil))) (by decide +kernel)
private theorem row27856 : Covered 27856 27857 :=
  one (certified_pair (j:=27856) (d:=111) p12416644787 p12416645009 (by decide +kernel))
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p141108361 : Nat.Prime 141108361 :=
  certified_prime (a:=34) (f:=[(2, 3), (3, 1), (5, 1), (211, 1), (5573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p5573 .nil))))) (by decide +kernel)
private theorem p12417535769 : Nat.Prime 12417535769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (141108361, 1)]) (.cons p2 (.cons p11 (.cons p141108361 .nil))) (by decide +kernel)
private theorem p189361 : Nat.Prime 189361 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 .nil)))) (by decide +kernel)
private theorem p6208768469 : Nat.Prime 6208768469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (1171, 1), (189361, 1)]) (.cons p2 (.cons p7 (.cons p1171 (.cons p189361 .nil)))) (by decide +kernel)
private theorem p12417536939 : Nat.Prime 12417536939 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6208768469, 1)]) (.cons p2 (.cons p6208768469 .nil)) (by decide +kernel)
private theorem row27857 : Covered 27857 27858 :=
  one (certified_pair (j:=27857) (d:=585) p12417535769 p12417536939 (by decide +kernel))
private theorem p4098491 : Nat.Prime 4098491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p37 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p12418427731 : Nat.Prime 12418427731 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (101, 1), (4098491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p4098491 .nil))))) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p12418427953 : Nat.Prime 12418427953 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 3), (7, 1), (739, 1), (5557, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p739 (.cons p5557 .nil))))) (by decide +kernel)
private theorem row27858 : Covered 27858 27859 :=
  one (certified_pair (j:=27858) (d:=111) p12418427731 p12418427953 (by decide +kernel))
private theorem p12419319347 : Nat.Prime 12419319347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (79, 1), (89, 1), (281, 1), (449, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p89 (.cons p281 (.cons p449 .nil)))))) (by decide +kernel)
private theorem p58379 : Nat.Prime 58379 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (101, 1)]) (.cons p2 (.cons p17 (.cons p101 .nil))) (by decide +kernel)
private theorem p2802193 : Nat.Prime 2802193 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (58379, 1)]) (.cons p2 (.cons p3 (.cons p58379 .nil))) (by decide +kernel)
private theorem p12419319377 : Nat.Prime 12419319377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (277, 1), (2802193, 1)]) (.cons p2 (.cons p277 (.cons p2802193 .nil))) (by decide +kernel)
private theorem row27859 : Covered 27859 27860 :=
  one (certified_pair (j:=27859) (d:=15) p12419319347 p12419319377 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p23977241 : Nat.Prime 23977241 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (19, 1), (4507, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p4507 .nil))))) (by decide +kernel)
private theorem p12420210839 : Nat.Prime 12420210839 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (23977241, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p23977241 .nil)))) (by decide +kernel)
private theorem p94889 : Nat.Prime 94889 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (409, 1)]) (.cons p2 (.cons p29 (.cons p409 .nil))) (by decide +kernel)
private theorem p12420210989 : Nat.Prime 12420210989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43, 1), (761, 1), (94889, 1)]) (.cons p2 (.cons p43 (.cons p761 (.cons p94889 .nil)))) (by decide +kernel)
private theorem row27860 : Covered 27860 27861 :=
  one (certified_pair (j:=27860) (d:=75) p12420210839 p12420210989 (by decide +kernel))
private theorem p847741 : Nat.Prime 847741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p199 .nil))))) (by decide +kernel)
private theorem p2070183523 : Nat.Prime 2070183523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (37, 1), (847741, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p847741 .nil))))) (by decide +kernel)
private theorem p12421101139 : Nat.Prime 12421101139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2070183523, 1)]) (.cons p2 (.cons p3 (.cons p2070183523 .nil))) (by decide +kernel)
private theorem p36857 : Nat.Prime 36857 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (271, 1)]) (.cons p2 (.cons p17 (.cons p271 .nil))) (by decide +kernel)
private theorem p12421103857 : Nat.Prime 12421103857 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (17, 1), (59, 1), (36857, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p59 (.cons p36857 .nil)))))) (by decide +kernel)
private theorem row27861 : Covered 27861 27862 :=
  one (certified_pair (j:=27861) (d:=1359) p12421101139 p12421103857 (by decide +kernel))
private theorem p2043091 : Nat.Prime 2043091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p20430911 : Nat.Prime 20430911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2043091, 1)]) (.cons p2 (.cons p5 (.cons p2043091 .nil))) (by decide +kernel)
private theorem p12421993889 : Nat.Prime 12421993889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (19, 1), (20430911, 1)]) (.cons p2 (.cons p19 (.cons p20430911 .nil))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p12421994339 : Nat.Prime 12421994339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (73, 1), (1447, 1), (4523, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p1447 (.cons p4523 .nil))))) (by decide +kernel)
private theorem row27862 : Covered 27862 27863 :=
  one (certified_pair (j:=27862) (d:=225) p12421993889 p12421994339 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p394327 : Nat.Prime 394327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p1577309 : Nat.Prime 1577309 :=
  certified_prime (a:=2) (f:=[(2, 2), (394327, 1)]) (.cons p2 (.cons p394327 .nil)) (by decide +kernel)
private theorem p6211442843 : Nat.Prime 6211442843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (179, 1), (1577309, 1)]) (.cons p2 (.cons p11 (.cons p179 (.cons p1577309 .nil)))) (by decide +kernel)
private theorem p12422885687 : Nat.Prime 12422885687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6211442843, 1)]) (.cons p2 (.cons p6211442843 .nil)) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p78283 : Nat.Prime 78283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4349, 1)]) (.cons p2 (.cons p3 (.cons p4349 .nil))) (by decide +kernel)
private theorem p12422885837 : Nat.Prime 12422885837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (97, 1), (409, 1), (78283, 1)]) (.cons p2 (.cons p97 (.cons p409 (.cons p78283 .nil)))) (by decide +kernel)
private theorem row27863 : Covered 27863 27864 :=
  one (certified_pair (j:=27863) (d:=75) p12422885687 p12422885837 (by decide +kernel))
private theorem p17293 : Nat.Prime 17293 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p15114083 : Nat.Prime 15114083 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (23, 1), (17293, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p17293 .nil)))) (by decide +kernel)
private theorem p12423776227 : Nat.Prime 12423776227 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (15114083, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p15114083 .nil)))) (by decide +kernel)
private theorem p13009 : Nat.Prime 13009 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p156109 : Nat.Prime 156109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13009, 1)]) (.cons p2 (.cons p3 (.cons p13009 .nil))) (by decide +kernel)
private theorem p12423778657 : Nat.Prime 12423778657 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 1), (829, 1), (156109, 1)]) (.cons p2 (.cons p3 (.cons p829 (.cons p156109 .nil)))) (by decide +kernel)
private theorem row27864 : Covered 27864 27865 :=
  one (certified_pair (j:=27864) (d:=1215) p12423776227 p12423778657 (by decide +kernel))
private theorem p16901 : Nat.Prime 16901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p30631 : Nat.Prime 30631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p3106167187 : Nat.Prime 3106167187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (16901, 1), (30631, 1)]) (.cons p2 (.cons p3 (.cons p16901 (.cons p30631 .nil)))) (by decide +kernel)
private theorem p12424668749 : Nat.Prime 12424668749 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3106167187, 1)]) (.cons p2 (.cons p3106167187 .nil)) (by decide +kernel)
private theorem p9739 : Nat.Prime 9739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p3135959 : Nat.Prime 3135959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (9739, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p9739 .nil)))) (by decide +kernel)
private theorem p12424669559 : Nat.Prime 12424669559 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (7, 1), (283, 1), (3135959, 1)]) (.cons p2 (.cons p7 (.cons p283 (.cons p3135959 .nil)))) (by decide +kernel)
private theorem row27865 : Covered 27865 27866 :=
  one (certified_pair (j:=27865) (d:=405) p12424668749 p12424669559 (by decide +kernel))
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7963 : Nat.Prime 7963 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p12425560757 : Nat.Prime 12425560757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (2423, 1), (7963, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p2423 (.cons p7963 .nil))))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p526373 : Nat.Prime 526373 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (1709, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1709 .nil)))) (by decide +kernel)
private theorem p12425561039 : Nat.Prime 12425561039 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (29, 1), (37, 1), (526373, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p37 (.cons p526373 .nil))))) (by decide +kernel)
private theorem row27866 : Covered 27866 27867 :=
  one (certified_pair (j:=27866) (d:=141) p12425560757 p12425561039 (by decide +kernel))
private theorem p215737 : Nat.Prime 215737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (89, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p101 .nil)))) (by decide +kernel)
private theorem p345179201 : Nat.Prime 345179201 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 2), (215737, 1)]) (.cons p2 (.cons p5 (.cons p215737 .nil))) (by decide +kernel)
private theorem p12426451237 : Nat.Prime 12426451237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (345179201, 1)]) (.cons p2 (.cons p3 (.cons p345179201 .nil))) (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p59173591 : Nat.Prime 59173591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (43, 1), (6553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p6553 .nil)))))) (by decide +kernel)
private theorem p12426454111 : Nat.Prime 12426454111 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (59173591, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59173591 .nil))))) (by decide +kernel)
private theorem row27867 : Covered 27867 27868 :=
  one (certified_pair (j:=27867) (d:=1437) p12426451237 p12426454111 (by decide +kernel))
private theorem p28900801 : Nat.Prime 28900801 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 4), (5, 2), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p12427344431 : Nat.Prime 12427344431 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (5, 1), (43, 1), (28900801, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p28900801 .nil)))) (by decide +kernel)
private theorem p1889803 : Nat.Prime 1889803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (67, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p1567 .nil)))) (by decide +kernel)
private theorem p3106836133 : Nat.Prime 3106836133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (137, 1), (1889803, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p1889803 .nil)))) (by decide +kernel)
private theorem p12427344533 : Nat.Prime 12427344533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3106836133, 1)]) (.cons p2 (.cons p3106836133 .nil)) (by decide +kernel)
private theorem row27868 : Covered 27868 27869 :=
  one (certified_pair (j:=27868) (d:=51) p12427344431 p12427344533 (by decide +kernel))
private theorem p6841 : Nat.Prime 6841 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3107059063 : Nat.Prime 3107059063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (1283, 1), (6841, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1283 (.cons p6841 .nil))))) (by decide +kernel)
private theorem p12428236253 : Nat.Prime 12428236253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3107059063, 1)]) (.cons p2 (.cons p3107059063 .nil)) (by decide +kernel)
private theorem p1242823639 : Nat.Prime 1242823639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (61, 1), (227, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p227 (.cons p2137 .nil)))))) (by decide +kernel)
private theorem p12428236391 : Nat.Prime 12428236391 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1242823639, 1)]) (.cons p2 (.cons p5 (.cons p1242823639 .nil))) (by decide +kernel)
private theorem row27869 : Covered 27869 27870 :=
  one (certified_pair (j:=27869) (d:=69) p12428236253 p12428236391 (by decide +kernel))
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p9601 : Nat.Prime 9601 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12429128167 : Nat.Prime 12429128167 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (2371, 1), (9601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p2371 (.cons p9601 .nil)))))) (by decide +kernel)
private theorem p6682327 : Nat.Prime 6682327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 3), (17, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p191 .nil))))) (by decide +kernel)
private theorem p12429128221 : Nat.Prime 12429128221 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (6682327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p6682327 .nil))))) (by decide +kernel)
private theorem row27870 : Covered 27870 27871 :=
  one (certified_pair (j:=27870) (d:=27) p12429128167 p12429128221 (by decide +kernel))
private theorem p54133 : Nat.Prime 54133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p347 .nil)))) (by decide +kernel)
private theorem p69831571 : Nat.Prime 69831571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (54133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p54133 .nil))))) (by decide +kernel)
private theorem p12430019639 : Nat.Prime 12430019639 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (89, 1), (69831571, 1)]) (.cons p2 (.cons p89 (.cons p69831571 .nil))) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p12430020557 : Nat.Prime 12430020557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (857, 1), (1031, 1), (3517, 1)]) (.cons p2 (.cons p857 (.cons p1031 (.cons p3517 .nil)))) (by decide +kernel)
private theorem row27871 : Covered 27871 27872 :=
  one (certified_pair (j:=27871) (d:=459) p12430019639 p12430020557 (by decide +kernel))
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p13799 : Nat.Prime 13799 :=
  certified_prime (a:=7) (f:=[(2, 1), (6899, 1)]) (.cons p2 (.cons p6899 .nil)) (by decide +kernel)
private theorem p6215455973 : Nat.Prime 6215455973 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (29, 1), (353, 1), (13799, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p353 (.cons p13799 .nil))))) (by decide +kernel)
private theorem p12430911947 : Nat.Prime 12430911947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6215455973, 1)]) (.cons p2 (.cons p6215455973 .nil)) (by decide +kernel)
private theorem p1228351 : Nat.Prime 1228351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (19, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p431 .nil))))) (by decide +kernel)
private theorem p12430912121 : Nat.Prime 12430912121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (23, 1), (1228351, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p1228351 .nil))))) (by decide +kernel)
private theorem row27872 : Covered 27872 27873 :=
  one (certified_pair (j:=27872) (d:=87) p12430911947 p12430912121 (by decide +kernel))
private theorem p361663 : Nat.Prime 361663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (79, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p109 .nil))))) (by decide +kernel)
private theorem p12431803963 : Nat.Prime 12431803963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (337, 1), (361663, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p337 (.cons p361663 .nil))))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p9293 : Nat.Prime 9293 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (101, 1)]) (.cons p2 (.cons p23 (.cons p101 .nil))) (by decide +kernel)
private theorem p34532789 : Nat.Prime 34532789 :=
  certified_prime (a:=2) (f:=[(2, 2), (929, 1), (9293, 1)]) (.cons p2 (.cons p929 (.cons p9293 .nil))) (by decide +kernel)
private theorem p12431804041 : Nat.Prime 12431804041 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (34532789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p34532789 .nil)))) (by decide +kernel)
private theorem row27873 : Covered 27873 27874 :=
  one (certified_pair (j:=27873) (d:=39) p12431803963 p12431804041 (by decide +kernel))
private theorem p12432695753 : Nat.Prime 12432695753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19, 1), (103, 1), (373, 1), (2129, 1)]) (.cons p2 (.cons p19 (.cons p103 (.cons p373 (.cons p2129 .nil))))) (by decide +kernel)
private theorem p12432696251 : Nat.Prime 12432696251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 4), (13, 2), (229, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p229 (.cons p257 .nil))))) (by decide +kernel)
private theorem row27874 : Covered 27874 27875 :=
  one (certified_pair (j:=27874) (d:=249) p12432695753 p12432696251 (by decide +kernel))
private theorem p6037 : Nat.Prime 6037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p39607 : Nat.Prime 39607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p12433587869 : Nat.Prime 12433587869 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (6037, 1), (39607, 1)]) (.cons p2 (.cons p13 (.cons p6037 (.cons p39607 .nil)))) (by decide +kernel)
private theorem p193549 : Nat.Prime 193549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (127, 2)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p42580781 : Nat.Prime 42580781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (193549, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p193549 .nil)))) (by decide +kernel)
private theorem p85161563 : Nat.Prime 85161563 :=
  certified_prime (a:=2) (f:=[(2, 1), (42580781, 1)]) (.cons p2 (.cons p42580781 .nil)) (by decide +kernel)
private theorem p12433588199 : Nat.Prime 12433588199 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (73, 1), (85161563, 1)]) (.cons p2 (.cons p73 (.cons p85161563 .nil))) (by decide +kernel)
private theorem row27875 : Covered 27875 27876 :=
  one (certified_pair (j:=27875) (d:=165) p12433587869 p12433588199 (by decide +kernel))
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p8513 : Nat.Prime 8513 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p12434479399 : Nat.Prime 12434479399 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (2459, 1), (8513, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2459 (.cons p8513 .nil))))) (by decide +kernel)
private theorem p99991 : Nat.Prime 99991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p101 .nil))))) (by decide +kernel)
private theorem p12434480797 : Nat.Prime 12434480797 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (43, 1), (241, 1), (99991, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p241 (.cons p99991 .nil))))) (by decide +kernel)
private theorem row27876 : Covered 27876 27877 :=
  one (certified_pair (j:=27876) (d:=699) p12434479399 p12434480797 (by decide +kernel))
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p467671 : Nat.Prime 467671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p12435371891 : Nat.Prime 12435371891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (2659, 1), (467671, 1)]) (.cons p2 (.cons p5 (.cons p2659 (.cons p467671 .nil)))) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p12435372497 : Nat.Prime 12435372497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (241, 1), (1153, 1), (2797, 1)]) (.cons p2 (.cons p241 (.cons p1153 (.cons p2797 .nil)))) (by decide +kernel)
private theorem row27877 : Covered 27877 27878 :=
  one (certified_pair (j:=27877) (d:=303) p12435371891 p12435372497 (by decide +kernel))
private theorem p44415229 : Nat.Prime 44415229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 2), (13, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p181 .nil))))) (by decide +kernel)
private theorem p12436264121 : Nat.Prime 12436264121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (44415229, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p44415229 .nil)))) (by decide +kernel)
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p691903 : Nat.Prime 691903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (4271, 1)]) (.cons p2 (.cons p3 (.cons p4271 .nil))) (by decide +kernel)
private theorem p12436264523 : Nat.Prime 12436264523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (43, 1), (691903, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p43 (.cons p691903 .nil))))) (by decide +kernel)
private theorem row27878 : Covered 27878 27879 :=
  one (certified_pair (j:=27878) (d:=201) p12436264121 p12436264523 (by decide +kernel))
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p298339 : Nat.Prime 298339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (2617, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2617 .nil)))) (by decide +kernel)
private theorem p12437156233 : Nat.Prime 12437156233 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (193, 1), (298339, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p298339 .nil)))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p12437156731 : Nat.Prime 12437156731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (73, 1), (1237, 1), (4591, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p1237 (.cons p4591 .nil)))))) (by decide +kernel)
private theorem row27879 : Covered 27879 27880 :=
  one (certified_pair (j:=27879) (d:=249) p12437156233 p12437156731 (by decide +kernel))
private theorem p15131 : Nat.Prime 15131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p3813013 : Nat.Prime 3813013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (15131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p15131 .nil)))) (by decide +kernel)
private theorem p12438048407 : Nat.Prime 12438048407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (233, 1), (3813013, 1)]) (.cons p2 (.cons p7 (.cons p233 (.cons p3813013 .nil)))) (by decide +kernel)
private theorem p28268293 : Nat.Prime 28268293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (53, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p263 .nil))))) (by decide +kernel)
private theorem p621902447 : Nat.Prime 621902447 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (28268293, 1)]) (.cons p2 (.cons p11 (.cons p28268293 .nil))) (by decide +kernel)
private theorem p12438048941 : Nat.Prime 12438048941 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (621902447, 1)]) (.cons p2 (.cons p5 (.cons p621902447 .nil))) (by decide +kernel)
private theorem row27880 : Covered 27880 27881 :=
  one (certified_pair (j:=27880) (d:=267) p12438048407 p12438048941 (by decide +kernel))
private theorem p7757 : Nat.Prime 7757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p277 .nil))) (by decide +kernel)
private theorem p6857189 : Nat.Prime 6857189 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (7757, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p7757 .nil)))) (by decide +kernel)
private theorem p12438940847 : Nat.Prime 12438940847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (907, 1), (6857189, 1)]) (.cons p2 (.cons p907 (.cons p6857189 .nil))) (by decide +kernel)
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p12438940949 : Nat.Prime 12438940949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (277, 1), (337, 1), (4759, 1)]) (.cons p2 (.cons p7 (.cons p277 (.cons p337 (.cons p4759 .nil))))) (by decide +kernel)
private theorem row27881 : Covered 27881 27882 :=
  one (certified_pair (j:=27881) (d:=51) p12438940847 p12438940949 (by decide +kernel))
private theorem p12439832131 : Nat.Prime 12439832131 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 3), (113, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p113 (.cons p919 .nil)))))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p12439834177 : Nat.Prime 12439834177 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (11, 1), (349, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p349 (.cons p2411 .nil)))))) (by decide +kernel)
private theorem row27882 : Covered 27882 27883 :=
  one (certified_pair (j:=27882) (d:=1023) p12439832131 p12439834177 (by decide +kernel))
private theorem p52727 : Nat.Prime 52727 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (643, 1)]) (.cons p2 (.cons p41 (.cons p643 .nil))) (by decide +kernel)
private theorem p117973 : Nat.Prime 117973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (29, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p113 .nil)))) (by decide +kernel)
private theorem p12440724743 : Nat.Prime 12440724743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (52727, 1), (117973, 1)]) (.cons p2 (.cons p52727 (.cons p117973 .nil))) (by decide +kernel)
private theorem p14057 : Nat.Prime 14057 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (251, 1)]) (.cons p2 (.cons p7 (.cons p251 .nil))) (by decide +kernel)
private theorem p12440726141 : Nat.Prime 12440726141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (19, 1), (137, 1), (14057, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p137 (.cons p14057 .nil)))))) (by decide +kernel)
private theorem row27883 : Covered 27883 27884 :=
  one (certified_pair (j:=27883) (d:=699) p12440724743 p12440726141 (by decide +kernel))
private theorem p97200137 : Nat.Prime 97200137 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (47, 1), (71, 1), (331, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p71 (.cons p331 .nil))))) (by decide +kernel)
private theorem p12441617537 : Nat.Prime 12441617537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (97200137, 1)]) (.cons p2 (.cons p97200137 .nil)) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6427 : Nat.Prime 6427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p888686999 : Nat.Prime 888686999 :=
  certified_prime (a:=7) (f:=[(2, 1), (47, 1), (1471, 1), (6427, 1)]) (.cons p2 (.cons p47 (.cons p1471 (.cons p6427 .nil)))) (by decide +kernel)
private theorem p12441617987 : Nat.Prime 12441617987 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (888686999, 1)]) (.cons p2 (.cons p7 (.cons p888686999 .nil))) (by decide +kernel)
private theorem row27884 : Covered 27884 27885 :=
  one (certified_pair (j:=27884) (d:=225) p12441617537 p12441617987 (by decide +kernel))
private theorem p6199 : Nat.Prime 6199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p12442508821 : Nat.Prime 12442508821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 5), (5, 1), (7, 1), (59, 1), (6199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p6199 .nil)))))) (by decide +kernel)
private theorem p47251 : Nat.Prime 47251 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p159519377 : Nat.Prime 159519377 :=
  certified_prime (a:=3) (f:=[(2, 4), (211, 1), (47251, 1)]) (.cons p2 (.cons p211 (.cons p47251 .nil))) (by decide +kernel)
private theorem p12442511407 : Nat.Prime 12442511407 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (159519377, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p159519377 .nil)))) (by decide +kernel)
private theorem row27885 : Covered 27885 27886 :=
  one (certified_pair (j:=27885) (d:=1293) p12442508821 p12442511407 (by decide +kernel))
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p18299119 : Nat.Prime 18299119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (739, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p739 (.cons p4127 .nil)))) (by decide +kernel)
private theorem p182991191 : Nat.Prime 182991191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (18299119, 1)]) (.cons p2 (.cons p5 (.cons p18299119 .nil))) (by decide +kernel)
private theorem p12443400989 : Nat.Prime 12443400989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (182991191, 1)]) (.cons p2 (.cons p17 (.cons p182991191 .nil))) (by decide +kernel)
private theorem p18899 : Nat.Prime 18899 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (859, 1)]) (.cons p2 (.cons p11 (.cons p859 .nil))) (by decide +kernel)
private theorem p565609273 : Nat.Prime 565609273 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (29, 1), (43, 1), (18899, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 (.cons p18899 .nil))))) (by decide +kernel)
private theorem p12443404007 : Nat.Prime 12443404007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (565609273, 1)]) (.cons p2 (.cons p11 (.cons p565609273 .nil))) (by decide +kernel)
private theorem row27886 : Covered 27886 27887 :=
  one (certified_pair (j:=27886) (d:=1509) p12443400989 p12443404007 (by decide +kernel))
private theorem p88887809 : Nat.Prime 88887809 :=
  certified_prime (a:=3) (f:=[(2, 9), (127, 1), (1367, 1)]) (.cons p2 (.cons p127 (.cons p1367 .nil))) (by decide +kernel)
private theorem p12444293261 : Nat.Prime 12444293261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (88887809, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p88887809 .nil)))) (by decide +kernel)
private theorem p346831 : Nat.Prime 346831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1051 .nil))))) (by decide +kernel)
private theorem p47862679 : Nat.Prime 47862679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (346831, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p346831 .nil)))) (by decide +kernel)
private theorem p478626791 : Nat.Prime 478626791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (47862679, 1)]) (.cons p2 (.cons p5 (.cons p47862679 .nil))) (by decide +kernel)
private theorem p12444296567 : Nat.Prime 12444296567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (478626791, 1)]) (.cons p2 (.cons p13 (.cons p478626791 .nil))) (by decide +kernel)
private theorem row27887 : Covered 27887 27888 :=
  one (certified_pair (j:=27887) (d:=1653) p12444293261 p12444296567 (by decide +kernel))
private theorem p1037098943 : Nat.Prime 1037098943 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (61, 1), (727, 1), (1063, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p727 (.cons p1063 .nil))))) (by decide +kernel)
private theorem p12445187317 : Nat.Prime 12445187317 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (1037098943, 1)]) (.cons p2 (.cons p3 (.cons p1037098943 .nil))) (by decide +kernel)
private theorem p6913993 : Nat.Prime 6913993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (9293, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p9293 .nil)))) (by decide +kernel)
private theorem p2074197901 : Nat.Prime 2074197901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (6913993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6913993 .nil)))) (by decide +kernel)
private theorem p12445187407 : Nat.Prime 12445187407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (2074197901, 1)]) (.cons p2 (.cons p3 (.cons p2074197901 .nil))) (by decide +kernel)
private theorem row27888 : Covered 27888 27889 :=
  one (certified_pair (j:=27888) (d:=45) p12445187317 p12445187407 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p63500407 : Nat.Prime 63500407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (617, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p617 (.cons p1009 .nil))))) (by decide +kernel)
private theorem p12446079773 : Nat.Prime 12446079773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (63500407, 1)]) (.cons p2 (.cons p7 (.cons p63500407 .nil))) (by decide +kernel)
private theorem p17477 : Nat.Prime 17477 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (257, 1)]) (.cons p2 (.cons p17 (.cons p257 .nil))) (by decide +kernel)
private theorem p1363207 : Nat.Prime 1363207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17477, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17477 .nil)))) (by decide +kernel)
private theorem p12446079911 : Nat.Prime 12446079911 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (83, 1), (1363207, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p1363207 .nil))))) (by decide +kernel)
private theorem row27889 : Covered 27889 27890 :=
  one (certified_pair (j:=27889) (d:=69) p12446079773 p12446079911 (by decide +kernel))
private theorem p6571 : Nat.Prime 6571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p67651 : Nat.Prime 67651 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem p12446972189 : Nat.Prime 12446972189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (6571, 1), (67651, 1)]) (.cons p2 (.cons p7 (.cons p6571 (.cons p67651 .nil)))) (by decide +kernel)
private theorem p267217 : Nat.Prime 267217 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p293 .nil)))) (by decide +kernel)
private theorem p2672171 : Nat.Prime 2672171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (267217, 1)]) (.cons p2 (.cons p5 (.cons p267217 .nil))) (by decide +kernel)
private theorem p12446972519 : Nat.Prime 12446972519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (17, 1), (137, 1), (2672171, 1)]) (.cons p2 (.cons p17 (.cons p137 (.cons p2672171 .nil)))) (by decide +kernel)
private theorem row27890 : Covered 27890 27891 :=
  one (certified_pair (j:=27890) (d:=165) p12446972189 p12446972519 (by decide +kernel))
private theorem p18593 : Nat.Prime 18593 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p12447864757 : Nat.Prime 12447864757 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 3), (6199, 1), (18593, 1)]) (.cons p2 (.cons p3 (.cons p6199 (.cons p18593 .nil)))) (by decide +kernel)
private theorem p253531 : Nat.Prime 253531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 .nil)))) (by decide +kernel)
private theorem p12447865039 : Nat.Prime 12447865039 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (167, 1), (253531, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p167 (.cons p253531 .nil))))) (by decide +kernel)
private theorem row27891 : Covered 27891 27892 :=
  one (certified_pair (j:=27891) (d:=141) p12447864757 p12447865039 (by decide +kernel))
private theorem p15559 : Nat.Prime 15559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p2593 .nil))) (by decide +kernel)
private theorem p9802171 : Nat.Prime 9802171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (15559, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p15559 .nil))))) (by decide +kernel)
private theorem p12448757171 : Nat.Prime 12448757171 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (127, 1), (9802171, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p9802171 .nil)))) (by decide +kernel)
private theorem p13297 : Nat.Prime 13297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p12448757777 : Nat.Prime 12448757777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (643, 1), (13297, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p643 (.cons p13297 .nil))))) (by decide +kernel)
private theorem row27892 : Covered 27892 27893 :=
  one (certified_pair (j:=27892) (d:=303) p12448757171 p12448757777 (by decide +kernel))
private theorem p3112412473 : Nat.Prime 3112412473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13, 1), (29, 1), (37, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p37 (.cons p1033 .nil)))))) (by decide +kernel)
private theorem p12449649893 : Nat.Prime 12449649893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3112412473, 1)]) (.cons p2 (.cons p3112412473 .nil)) (by decide +kernel)
private theorem p13553 : Nat.Prime 13553 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p12449650271 : Nat.Prime 12449650271 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (97, 1), (947, 1), (13553, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p947 (.cons p13553 .nil))))) (by decide +kernel)
private theorem row27893 : Covered 27893 27894 :=
  one (certified_pair (j:=27893) (d:=189) p12449649893 p12449650271 (by decide +kernel))
private theorem p59887 : Nat.Prime 59887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p359323 : Nat.Prime 359323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59887, 1)]) (.cons p2 (.cons p3 (.cons p59887 .nil))) (by decide +kernel)
private theorem p12450541951 : Nat.Prime 12450541951 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (359323, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p359323 .nil)))))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p302227 : Nat.Prime 302227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (2963, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2963 .nil)))) (by decide +kernel)
private theorem p12450543493 : Nat.Prime 12450543493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (3433, 1), (302227, 1)]) (.cons p2 (.cons p3 (.cons p3433 (.cons p302227 .nil)))) (by decide +kernel)
private theorem row27894 : Covered 27894 27895 :=
  one (certified_pair (j:=27894) (d:=771) p12450541951 p12450543493 (by decide +kernel))
private theorem p41269 : Nat.Prime 41269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p181 .nil)))) (by decide +kernel)
private theorem p12451435067 : Nat.Prime 12451435067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (937, 1), (41269, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p937 (.cons p41269 .nil))))) (by decide +kernel)
private theorem p1365289 : Nat.Prime 1365289 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (163, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p349 .nil)))) (by decide +kernel)
private theorem p311285893 : Nat.Prime 311285893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (1365289, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1365289 .nil)))) (by decide +kernel)
private theorem p12451435721 : Nat.Prime 12451435721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (311285893, 1)]) (.cons p2 (.cons p5 (.cons p311285893 .nil))) (by decide +kernel)
private theorem row27895 : Covered 27895 27896 :=
  one (certified_pair (j:=27895) (d:=327) p12451435067 p12451435721 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p11489 : Nat.Prime 11489 :=
  certified_prime (a:=3) (f:=[(2, 5), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p137869 : Nat.Prime 137869 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (11489, 1)]) (.cons p2 (.cons p3 (.cons p11489 .nil))) (by decide +kernel)
private theorem p1556541011 : Nat.Prime 1556541011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1129, 1), (137869, 1)]) (.cons p2 (.cons p5 (.cons p1129 (.cons p137869 .nil)))) (by decide +kernel)
private theorem p12452328089 : Nat.Prime 12452328089 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1556541011, 1)]) (.cons p2 (.cons p1556541011 .nil)) (by decide +kernel)
private theorem p1556541013 : Nat.Prime 1556541013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (29, 1), (37, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p29 (.cons p37 (.cons p547 .nil))))))) (by decide +kernel)
private theorem p6226164053 : Nat.Prime 6226164053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1556541013, 1)]) (.cons p2 (.cons p1556541013 .nil)) (by decide +kernel)
private theorem p12452328107 : Nat.Prime 12452328107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6226164053, 1)]) (.cons p2 (.cons p6226164053 .nil)) (by decide +kernel)
private theorem row27896 : Covered 27896 27897 :=
  one (certified_pair (j:=27896) (d:=9) p12452328089 p12452328107 (by decide +kernel))
private theorem p102953 : Nat.Prime 102953 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (757, 1)]) (.cons p2 (.cons p17 (.cons p757 .nil))) (by decide +kernel)
private theorem p617719 : Nat.Prime 617719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (102953, 1)]) (.cons p2 (.cons p3 (.cons p102953 .nil))) (by decide +kernel)
private theorem p2470877 : Nat.Prime 2470877 :=
  certified_prime (a:=2) (f:=[(2, 2), (617719, 1)]) (.cons p2 (.cons p617719 .nil)) (by decide +kernel)
private theorem p34592279 : Nat.Prime 34592279 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (2470877, 1)]) (.cons p2 (.cons p7 (.cons p2470877 .nil))) (by decide +kernel)
private theorem p69184559 : Nat.Prime 69184559 :=
  certified_prime (a:=11) (f:=[(2, 1), (34592279, 1)]) (.cons p2 (.cons p34592279 .nil)) (by decide +kernel)
private theorem p12453220621 : Nat.Prime 12453220621 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (69184559, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p69184559 .nil)))) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p12453221047 : Nat.Prime 12453221047 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2039, 1), (145417, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2039 (.cons p145417 .nil))))) (by decide +kernel)
private theorem row27897 : Covered 27897 27898 :=
  one (certified_pair (j:=27897) (d:=213) p12453220621 p12453221047 (by decide +kernel))
private theorem p857249 : Nat.Prime 857249 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (43, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p89 .nil)))) (by decide +kernel)
private theorem p12454113473 : Nat.Prime 12454113473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (227, 1), (857249, 1)]) (.cons p2 (.cons p227 (.cons p857249 .nil))) (by decide +kernel)
private theorem p12454113731 : Nat.Prime 12454113731 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (19, 2), (457, 1), (7549, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p457 (.cons p7549 .nil))))) (by decide +kernel)
private theorem row27898 : Covered 27898 27899 :=
  one (certified_pair (j:=27898) (d:=129) p12454113473 p12454113731 (by decide +kernel))
private theorem p28751 : Nat.Prime 28751 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 4), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p172507 : Nat.Prime 172507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (28751, 1)]) (.cons p2 (.cons p3 (.cons p28751 .nil))) (by decide +kernel)
private theorem p13110533 : Nat.Prime 13110533 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (172507, 1)]) (.cons p2 (.cons p19 (.cons p172507 .nil))) (by decide +kernel)
private theorem p12455006351 : Nat.Prime 12455006351 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (19, 1), (13110533, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p13110533 .nil)))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p12455006453 : Nat.Prime 12455006453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (3049, 1), (3943, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p3049 (.cons p3943 .nil))))) (by decide +kernel)
private theorem row27899 : Covered 27899 27900 :=
  one (certified_pair (j:=27899) (d:=51) p12455006351 p12455006453 (by decide +kernel))
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p7841 : Nat.Prime 7841 :=
  certified_prime (a:=12) (f:=[(2, 5), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p103799159 : Nat.Prime 103799159 :=
  certified_prime (a:=7) (f:=[(2, 1), (6619, 1), (7841, 1)]) (.cons p2 (.cons p6619 (.cons p7841 .nil))) (by decide +kernel)
private theorem p12455899081 : Nat.Prime 12455899081 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (103799159, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103799159 .nil)))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p12455899387 : Nat.Prime 12455899387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (103, 1), (293, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p103 (.cons p293 (.cons p317 .nil))))))) (by decide +kernel)
private theorem row27900 : Covered 27900 27901 :=
  one (certified_pair (j:=27900) (d:=153) p12455899081 p12455899387 (by decide +kernel))
private theorem p43961 : Nat.Prime 43961 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p157 .nil)))) (by decide +kernel)
private theorem p4044413 : Nat.Prime 4044413 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (43961, 1)]) (.cons p2 (.cons p23 (.cons p43961 .nil))) (by decide +kernel)
private theorem p444885431 : Nat.Prime 444885431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (4044413, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4044413 .nil)))) (by decide +kernel)
private theorem p889770863 : Nat.Prime 889770863 :=
  certified_prime (a:=5) (f:=[(2, 1), (444885431, 1)]) (.cons p2 (.cons p444885431 .nil)) (by decide +kernel)
private theorem p12456792083 : Nat.Prime 12456792083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (889770863, 1)]) (.cons p2 (.cons p7 (.cons p889770863 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p5155957 : Nat.Prime 5155957 :=
  certified_prime (a:=15) (f:=[(2, 2), (3, 2), (13, 1), (23, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p479 .nil))))) (by decide +kernel)
private theorem p12456792113 : Nat.Prime 12456792113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (151, 1), (5155957, 1)]) (.cons p2 (.cons p151 (.cons p5155957 .nil))) (by decide +kernel)
private theorem row27901 : Covered 27901 27902 :=
  one (certified_pair (j:=27901) (d:=15) p12456792083 p12456792113 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p15359 : Nat.Prime 15359 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (1097, 1)]) (.cons p2 (.cons p7 (.cons p1097 .nil))) (by decide +kernel)
private theorem p12457684901 : Nat.Prime 12457684901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (8111, 1), (15359, 1)]) (.cons p2 (.cons p5 (.cons p8111 (.cons p15359 .nil)))) (by decide +kernel)
private theorem p66361 : Nat.Prime 66361 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 .nil))))) (by decide +kernel)
private theorem p12457685087 : Nat.Prime 12457685087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (23, 1), (53, 1), (66361, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p53 (.cons p66361 .nil)))))) (by decide +kernel)
private theorem row27902 : Covered 27902 27903 :=
  one (certified_pair (j:=27902) (d:=93) p12457684901 p12457685087 (by decide +kernel))
private theorem p182431 : Nat.Prime 182431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2027 .nil)))) (by decide +kernel)
private theorem p12458577853 : Nat.Prime 12458577853 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (271, 1), (182431, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 (.cons p182431 .nil))))) (by decide +kernel)
private theorem p12589 : Nat.Prime 12589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p1049 .nil))) (by decide +kernel)
private theorem p415285933 : Nat.Prime 415285933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2749, 1), (12589, 1)]) (.cons p2 (.cons p3 (.cons p2749 (.cons p12589 .nil)))) (by decide +kernel)
private theorem p12458577991 : Nat.Prime 12458577991 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (415285933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p415285933 .nil)))) (by decide +kernel)
private theorem row27903 : Covered 27903 27904 :=
  one (certified_pair (j:=27903) (d:=69) p12458577853 p12458577991 (by decide +kernel))
private theorem p3114867559 : Nat.Prime 3114867559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (53, 1), (397, 1), (2243, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p397 (.cons p2243 .nil)))))) (by decide +kernel)
private theorem p12459470237 : Nat.Prime 12459470237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3114867559, 1)]) (.cons p2 (.cons p3114867559 .nil)) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p12459471527 : Nat.Prime 12459471527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (347, 1), (2341, 1), (7669, 1)]) (.cons p2 (.cons p347 (.cons p2341 (.cons p7669 .nil)))) (by decide +kernel)
private theorem row27904 : Covered 27904 27905 :=
  one (certified_pair (j:=27904) (d:=645) p12459470237 p12459471527 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p40988039 : Nat.Prime 40988039 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (113, 1), (1993, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p113 (.cons p1993 .nil))))) (by decide +kernel)
private theorem p6230181929 : Nat.Prime 6230181929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (40988039, 1)]) (.cons p2 (.cons p19 (.cons p40988039 .nil))) (by decide +kernel)
private theorem p12460363859 : Nat.Prime 12460363859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6230181929, 1)]) (.cons p2 (.cons p6230181929 .nil)) (by decide +kernel)
private theorem p111253249 : Nat.Prime 111253249 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 2), (109, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p443 .nil)))) (by decide +kernel)
private theorem p12460363889 : Nat.Prime 12460363889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (111253249, 1)]) (.cons p2 (.cons p7 (.cons p111253249 .nil))) (by decide +kernel)
private theorem row27905 : Covered 27905 27906 :=
  one (certified_pair (j:=27905) (d:=15) p12460363859 p12460363889 (by decide +kernel))
private theorem p9437 : Nat.Prime 9437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p337 .nil))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p110039 : Nat.Prime 110039 :=
  certified_prime (a:=13) (f:=[(2, 1), (37, 1), (1487, 1)]) (.cons p2 (.cons p37 (.cons p1487 .nil))) (by decide +kernel)
private theorem p12461256517 : Nat.Prime 12461256517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (9437, 1), (110039, 1)]) (.cons p2 (.cons p3 (.cons p9437 (.cons p110039 .nil)))) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p40723063 : Nat.Prime 40723063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1889, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p1889 (.cons p3593 .nil)))) (by decide +kernel)
private theorem p12461257279 : Nat.Prime 12461257279 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (40723063, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p40723063 .nil)))) (by decide +kernel)
private theorem row27906 : Covered 27906 27907 :=
  one (certified_pair (j:=27906) (d:=381) p12461256517 p12461257279 (by decide +kernel))
private theorem p19231 : Nat.Prime 19231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p641 .nil)))) (by decide +kernel)
private theorem p3115537387 : Nat.Prime 3115537387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (31, 1), (67, 1), (19231, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p67 (.cons p19231 .nil)))))) (by decide +kernel)
private theorem p12462149549 : Nat.Prime 12462149549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3115537387, 1)]) (.cons p2 (.cons p3115537387 .nil)) (by decide +kernel)
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p85889 : Nat.Prime 85889 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (61, 1)]) (.cons p2 (.cons p11 (.cons p61 .nil))) (by decide +kernel)
private theorem p890153597 : Nat.Prime 890153597 :=
  certified_prime (a:=2) (f:=[(2, 2), (2591, 1), (85889, 1)]) (.cons p2 (.cons p2591 (.cons p85889 .nil))) (by decide +kernel)
private theorem p12462150359 : Nat.Prime 12462150359 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (890153597, 1)]) (.cons p2 (.cons p7 (.cons p890153597 .nil))) (by decide +kernel)
private theorem row27907 : Covered 27907 27908 :=
  one (certified_pair (j:=27907) (d:=405) p12462149549 p12462150359 (by decide +kernel))
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p95737 : Nat.Prime 95737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3989, 1)]) (.cons p2 (.cons p3 (.cons p3989 .nil))) (by decide +kernel)
private theorem p12463042661 : Nat.Prime 12463042661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (283, 1), (95737, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p283 (.cons p95737 .nil))))) (by decide +kernel)
private theorem p16067 : Nat.Prime 16067 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (277, 1)]) (.cons p2 (.cons p29 (.cons p277 .nil))) (by decide +kernel)
private theorem p214880059 : Nat.Prime 214880059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (743, 1), (16067, 1)]) (.cons p2 (.cons p3 (.cons p743 (.cons p16067 .nil)))) (by decide +kernel)
private theorem p12463043423 : Nat.Prime 12463043423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (214880059, 1)]) (.cons p2 (.cons p29 (.cons p214880059 .nil))) (by decide +kernel)
private theorem row27908 : Covered 27908 27909 :=
  one (certified_pair (j:=27908) (d:=381) p12463042661 p12463043423 (by decide +kernel))
private theorem p692440849 : Nat.Prime 692440849 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (11, 1), (47, 1), (71, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p71 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p12463935283 : Nat.Prime 12463935283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (692440849, 1)]) (.cons p2 (.cons p3 (.cons p692440849 .nil))) (by decide +kernel)
private theorem p51933071 : Nat.Prime 51933071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (491, 1), (1511, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p491 (.cons p1511 .nil))))) (by decide +kernel)
private theorem p12463937041 : Nat.Prime 12463937041 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (51933071, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p51933071 .nil)))) (by decide +kernel)
private theorem row27909 : Covered 27909 27910 :=
  one (certified_pair (j:=27909) (d:=879) p12463935283 p12463937041 (by decide +kernel))
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p12464828801 : Nat.Prime 12464828801 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 7), (5, 2), (823, 1), (4733, 1)]) (.cons p2 (.cons p5 (.cons p823 (.cons p4733 .nil)))) (by decide +kernel)
private theorem p8273 : Nat.Prime 8273 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p6232414913 : Nat.Prime 6232414913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (79, 1), (149, 1), (8273, 1)]) (.cons p2 (.cons p79 (.cons p149 (.cons p8273 .nil)))) (by decide +kernel)
private theorem p12464829827 : Nat.Prime 12464829827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6232414913, 1)]) (.cons p2 (.cons p6232414913 .nil)) (by decide +kernel)
private theorem row27910 : Covered 27910 27911 :=
  one (certified_pair (j:=27910) (d:=513) p12464828801 p12464829827 (by decide +kernel))
private theorem p19477691 : Nat.Prime 19477691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1), (5581, 1)]) (.cons p2 (.cons p5 (.cons p349 (.cons p5581 .nil)))) (by decide +kernel)
private theorem p389553821 : Nat.Prime 389553821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19477691, 1)]) (.cons p2 (.cons p5 (.cons p19477691 .nil))) (by decide +kernel)
private theorem p12465722273 : Nat.Prime 12465722273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (389553821, 1)]) (.cons p2 (.cons p389553821 .nil)) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p22159 : Nat.Prime 22159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (1231, 1)]) (.cons p2 (.cons p3 (.cons p1231 .nil))) (by decide +kernel)
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p140639 : Nat.Prime 140639 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (3701, 1)]) (.cons p2 (.cons p19 (.cons p3701 .nil))) (by decide +kernel)
private theorem p281279 : Nat.Prime 281279 :=
  certified_prime (a:=11) (f:=[(2, 1), (140639, 1)]) (.cons p2 (.cons p140639 .nil)) (by decide +kernel)
private theorem p12465722723 : Nat.Prime 12465722723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (22159, 1), (281279, 1)]) (.cons p2 (.cons p22159 (.cons p281279 .nil))) (by decide +kernel)
private theorem row27911 : Covered 27911 27912 :=
  one (certified_pair (j:=27911) (d:=225) p12465722273 p12465722723 (by decide +kernel))
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p14841209 : Nat.Prime 14841209 :=
  certified_prime (a:=3) (f:=[(2, 3), (313, 1), (5927, 1)]) (.cons p2 (.cons p313 (.cons p5927 .nil))) (by decide +kernel)
private theorem p12466615561 : Nat.Prime 12466615561 :=
  certified_prime_with_fuel (fuel:=34) (a:=38) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (14841209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p14841209 .nil))))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p677239 : Nat.Prime 677239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (41, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2753 .nil)))) (by decide +kernel)
private theorem p35216429 : Nat.Prime 35216429 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (677239, 1)]) (.cons p2 (.cons p13 (.cons p677239 .nil))) (by decide +kernel)
private theorem p12466615867 : Nat.Prime 12466615867 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (35216429, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p35216429 .nil)))) (by decide +kernel)
private theorem row27912 : Covered 27912 27913 :=
  one (certified_pair (j:=27912) (d:=153) p12466615561 p12466615867 (by decide +kernel))
private theorem p4475057 : Nat.Prime 4475057 :=
  certified_prime (a:=3) (f:=[(2, 4), (389, 1), (719, 1)]) (.cons p2 (.cons p389 (.cons p719 .nil))) (by decide +kernel)
private theorem p12467508803 : Nat.Prime 12467508803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (199, 1), (4475057, 1)]) (.cons p2 (.cons p7 (.cons p199 (.cons p4475057 .nil)))) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p24943 : Nat.Prime 24943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (4157, 1)]) (.cons p2 (.cons p3 (.cons p4157 .nil))) (by decide +kernel)
private theorem p12467509121 : Nat.Prime 12467509121 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 7), (5, 1), (11, 1), (71, 1), (24943, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p71 (.cons p24943 .nil))))) (by decide +kernel)
private theorem row27913 : Covered 27913 27914 :=
  one (certified_pair (j:=27913) (d:=159) p12467508803 p12467509121 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p100267 : Nat.Prime 100267 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p983 .nil)))) (by decide +kernel)
private theorem p1558550249 : Nat.Prime 1558550249 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (67, 1), (100267, 1)]) (.cons p2 (.cons p29 (.cons p67 (.cons p100267 .nil)))) (by decide +kernel)
private theorem p12468401993 : Nat.Prime 12468401993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1558550249, 1)]) (.cons p2 (.cons p1558550249 .nil)) (by decide +kernel)
private theorem p52667 : Nat.Prime 52667 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1549, 1)]) (.cons p2 (.cons p17 (.cons p1549 .nil))) (by decide +kernel)
private theorem p737339 : Nat.Prime 737339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (52667, 1)]) (.cons p2 (.cons p7 (.cons p52667 .nil))) (by decide +kernel)
private theorem p12468402491 : Nat.Prime 12468402491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (89, 1), (737339, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p89 (.cons p737339 .nil))))) (by decide +kernel)
private theorem row27914 : Covered 27914 27915 :=
  one (certified_pair (j:=27914) (d:=249) p12468401993 p12468402491 (by decide +kernel))
private theorem p27241 : Nat.Prime 27241 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p12469295341 : Nat.Prime 12469295341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (2543, 1), (27241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2543 (.cons p27241 .nil))))) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p51955399 : Nat.Prime 51955399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (47, 1), (1861, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p1861 .nil))))) (by decide +kernel)
private theorem p2078215961 : Nat.Prime 2078215961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (51955399, 1)]) (.cons p2 (.cons p5 (.cons p51955399 .nil))) (by decide +kernel)
private theorem p12469295767 : Nat.Prime 12469295767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (2078215961, 1)]) (.cons p2 (.cons p3 (.cons p2078215961 .nil))) (by decide +kernel)
private theorem row27915 : Covered 27915 27916 :=
  one (certified_pair (j:=27915) (d:=213) p12469295341 p12469295767 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p373717 : Nat.Prime 373717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (1483, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1483 .nil)))) (by decide +kernel)
private theorem p6235094429 : Nat.Prime 6235094429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 1), (97, 1), (373717, 1)]) (.cons p2 (.cons p43 (.cons p97 (.cons p373717 .nil)))) (by decide +kernel)
private theorem p12470188859 : Nat.Prime 12470188859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6235094429, 1)]) (.cons p2 (.cons p6235094429 .nil)) (by decide +kernel)
private theorem p28909 : Nat.Prime 28909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p4625441 : Nat.Prime 4625441 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (28909, 1)]) (.cons p2 (.cons p5 (.cons p28909 .nil))) (by decide +kernel)
private theorem p12470188937 : Nat.Prime 12470188937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (337, 1), (4625441, 1)]) (.cons p2 (.cons p337 (.cons p4625441 .nil))) (by decide +kernel)
private theorem row27916 : Covered 27916 27917 :=
  one (certified_pair (j:=27916) (d:=39) p12470188859 p12470188937 (by decide +kernel))
private theorem p99349 : Nat.Prime 99349 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (17, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p487 .nil)))) (by decide +kernel)
private theorem p14107559 : Nat.Prime 14107559 :=
  certified_prime (a:=7) (f:=[(2, 1), (71, 1), (99349, 1)]) (.cons p2 (.cons p71 (.cons p99349 .nil))) (by decide +kernel)
private theorem p12471082157 : Nat.Prime 12471082157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (14107559, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p14107559 .nil)))) (by decide +kernel)
private theorem p95931403 : Nat.Prime 95931403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (859, 1), (2659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p859 (.cons p2659 .nil))))) (by decide +kernel)
private theorem p12471082391 : Nat.Prime 12471082391 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 1), (5, 1), (13, 1), (95931403, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p95931403 .nil)))) (by decide +kernel)
private theorem row27917 : Covered 27917 27918 :=
  one (certified_pair (j:=27917) (d:=117) p12471082157 p12471082391 (by decide +kernel))
private theorem p286633 : Nat.Prime 286633 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p12471975097 : Nat.Prime 12471975097 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (37, 1), (286633, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p286633 .nil))))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p69288757 : Nat.Prime 69288757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2203, 1), (2621, 1)]) (.cons p2 (.cons p3 (.cons p2203 (.cons p2621 .nil)))) (by decide +kernel)
private theorem p2078662711 : Nat.Prime 2078662711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (69288757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p69288757 .nil)))) (by decide +kernel)
private theorem p12471976267 : Nat.Prime 12471976267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2078662711, 1)]) (.cons p2 (.cons p3 (.cons p2078662711 .nil))) (by decide +kernel)
private theorem row27918 : Covered 27918 27919 :=
  one (certified_pair (j:=27918) (d:=585) p12471975097 p12471976267 (by decide +kernel))
private theorem p12472868663 : Nat.Prime 12472868663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (31, 1), (107, 1), (787, 1), (2389, 1)]) (.cons p2 (.cons p31 (.cons p107 (.cons p787 (.cons p2389 .nil))))) (by decide +kernel)
private theorem p12433 : Nat.Prime 12433 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p149197 : Nat.Prime 149197 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (12433, 1)]) (.cons p2 (.cons p3 (.cons p12433 .nil))) (by decide +kernel)
private theorem p32823341 : Nat.Prime 32823341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (149197, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p149197 .nil)))) (by decide +kernel)
private theorem p12472869581 : Nat.Prime 12472869581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (32823341, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p32823341 .nil)))) (by decide +kernel)
private theorem row27919 : Covered 27919 27920 :=
  one (certified_pair (j:=27919) (d:=459) p12472868663 p12472869581 (by decide +kernel))
private theorem p5507 : Nat.Prime 5507 :=
  certified_prime (a:=2) (f:=[(2, 1), (2753, 1)]) (.cons p2 (.cons p2753 .nil)) (by decide +kernel)
private theorem p12473762519 : Nat.Prime 12473762519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (29, 1), (797, 1), (5507, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p797 (.cons p5507 .nil))))) (by decide +kernel)
private theorem p23537 : Nat.Prime 23537 :=
  certified_prime (a:=3) (f:=[(2, 4), (1471, 1)]) (.cons p2 (.cons p1471 .nil)) (by decide +kernel)
private theorem p13249 : Nat.Prime 13249 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p132491 : Nat.Prime 132491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13249, 1)]) (.cons p2 (.cons p5 (.cons p13249 .nil))) (by decide +kernel)
private theorem p12473762669 : Nat.Prime 12473762669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23537, 1), (132491, 1)]) (.cons p2 (.cons p23537 (.cons p132491 .nil))) (by decide +kernel)
private theorem row27920 : Covered 27920 27921 :=
  one (certified_pair (j:=27920) (d:=75) p12473762519 p12473762669 (by decide +kernel))
private theorem p44236369 : Nat.Prime 44236369 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 4), (11, 1), (29, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p107 .nil))))) (by decide +kernel)
private theorem p12474656059 : Nat.Prime 12474656059 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (44236369, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p44236369 .nil)))) (by decide +kernel)
private theorem p11437 : Nat.Prime 11437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p953 .nil))) (by decide +kernel)
private theorem p15149 : Nat.Prime 15149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (541, 1)]) (.cons p2 (.cons p7 (.cons p541 .nil))) (by decide +kernel)
private theorem p12474656137 : Nat.Prime 12474656137 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 2), (11437, 1), (15149, 1)]) (.cons p2 (.cons p3 (.cons p11437 (.cons p15149 .nil)))) (by decide +kernel)
private theorem row27921 : Covered 27921 27922 :=
  one (certified_pair (j:=27921) (d:=39) p12474656059 p12474656137 (by decide +kernel))
private theorem p6361 : Nat.Prime 6361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p183463963 : Nat.Prime 183463963 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (23, 1), (6361, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p23 (.cons p6361 .nil)))))) (by decide +kernel)
private theorem p6237774743 : Nat.Prime 6237774743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (183463963, 1)]) (.cons p2 (.cons p17 (.cons p183463963 .nil))) (by decide +kernel)
private theorem p12475549487 : Nat.Prime 12475549487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6237774743, 1)]) (.cons p2 (.cons p6237774743 .nil)) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p298601 : Nat.Prime 298601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (1493, 1)]) (.cons p2 (.cons p5 (.cons p1493 .nil))) (by decide +kernel)
private theorem p12475549781 : Nat.Prime 12475549781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (2089, 1), (298601, 1)]) (.cons p2 (.cons p5 (.cons p2089 (.cons p298601 .nil)))) (by decide +kernel)
private theorem row27922 : Covered 27922 27923 :=
  one (certified_pair (j:=27922) (d:=147) p12475549487 p12475549781 (by decide +kernel))
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p623822159 : Nat.Prime 623822159 :=
  certified_prime (a:=7) (f:=[(2, 1), (307, 1), (709, 1), (1433, 1)]) (.cons p2 (.cons p307 (.cons p709 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p12476443181 : Nat.Prime 12476443181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (623822159, 1)]) (.cons p2 (.cons p5 (.cons p623822159 .nil))) (by decide +kernel)
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p32497 : Nat.Prime 32497 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p12476443223 : Nat.Prime 12476443223 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (97, 1), (1979, 1), (32497, 1)]) (.cons p2 (.cons p97 (.cons p1979 (.cons p32497 .nil)))) (by decide +kernel)
private theorem row27923 : Covered 27923 27924 :=
  one (certified_pair (j:=27923) (d:=21) p12476443181 p12476443223 (by decide +kernel))
private theorem p33008827 : Nat.Prime 33008827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2069, 1), (2659, 1)]) (.cons p2 (.cons p3 (.cons p2069 (.cons p2659 .nil)))) (by decide +kernel)
private theorem p12477336607 : Nat.Prime 12477336607 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (33008827, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p33008827 .nil)))) (by decide +kernel)
private theorem p17683 : Nat.Prime 17683 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p421 .nil)))) (by decide +kernel)
private theorem p12477336997 : Nat.Prime 12477336997 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (127, 1), (463, 1), (17683, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p463 (.cons p17683 .nil))))) (by decide +kernel)
private theorem row27924 : Covered 27924 27925 :=
  one (certified_pair (j:=27924) (d:=195) p12477336607 p12477336997 (by decide +kernel))
private theorem p12478229969 : Nat.Prime 12478229969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (29, 1), (257, 1), (269, 1), (389, 1)]) (.cons p2 (.cons p29 (.cons p257 (.cons p269 (.cons p389 .nil))))) (by decide +kernel)
private theorem p108961 : Nat.Prime 108961 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p1089611 : Nat.Prime 1089611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (108961, 1)]) (.cons p2 (.cons p5 (.cons p108961 .nil))) (by decide +kernel)
private theorem p2179223 : Nat.Prime 2179223 :=
  certified_prime (a:=5) (f:=[(2, 1), (1089611, 1)]) (.cons p2 (.cons p1089611 .nil)) (by decide +kernel)
private theorem p12478230899 : Nat.Prime 12478230899 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (409, 1), (2179223, 1)]) (.cons p2 (.cons p7 (.cons p409 (.cons p2179223 .nil)))) (by decide +kernel)
private theorem row27925 : Covered 27925 27926 :=
  one (certified_pair (j:=27925) (d:=465) p12478229969 p12478230899 (by decide +kernel))
private theorem p29453 : Nat.Prime 29453 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (199, 1)]) (.cons p2 (.cons p37 (.cons p199 .nil))) (by decide +kernel)
private theorem p2474053 : Nat.Prime 2474053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29453, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29453 .nil)))) (by decide +kernel)
private theorem p12479123333 : Nat.Prime 12479123333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (97, 1), (2474053, 1)]) (.cons p2 (.cons p13 (.cons p97 (.cons p2474053 .nil)))) (by decide +kernel)
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p142433 : Nat.Prime 142433 :=
  certified_prime (a:=3) (f:=[(2, 5), (4451, 1)]) (.cons p2 (.cons p4451 .nil)) (by decide +kernel)
private theorem p12479124863 : Nat.Prime 12479124863 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (71, 1), (617, 1), (142433, 1)]) (.cons p2 (.cons p71 (.cons p617 (.cons p142433 .nil)))) (by decide +kernel)
private theorem row27926 : Covered 27926 27927 :=
  one (certified_pair (j:=27926) (d:=765) p12479123333 p12479124863 (by decide +kernel))
private theorem p299281 : Nat.Prime 299281 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (5, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p43 .nil))))) (by decide +kernel)
private theorem p12480017701 : Nat.Prime 12480017701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (139, 1), (299281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p299281 .nil))))) (by decide +kernel)
private theorem p99047761 : Nat.Prime 99047761 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (19, 1), (29, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p29 (.cons p107 .nil))))))) (by decide +kernel)
private theorem p12480017887 : Nat.Prime 12480017887 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (99047761, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p99047761 .nil)))) (by decide +kernel)
private theorem row27927 : Covered 27927 27928 :=
  one (certified_pair (j:=27927) (d:=93) p12480017701 p12480017887 (by decide +kernel))
private theorem p12480911213 : Nat.Prime 12480911213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (59, 1), (733, 1), (937, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p59 (.cons p733 (.cons p937 .nil)))))) (by decide +kernel)
private theorem p26501 : Nat.Prime 26501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p21518813 : Nat.Prime 21518813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (26501, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p26501 .nil)))) (by decide +kernel)
private theorem p43037627 : Nat.Prime 43037627 :=
  certified_prime (a:=2) (f:=[(2, 1), (21518813, 1)]) (.cons p2 (.cons p21518813 .nil)) (by decide +kernel)
private theorem p12480911831 : Nat.Prime 12480911831 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (29, 1), (43037627, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p43037627 .nil)))) (by decide +kernel)
private theorem row27928 : Covered 27928 27929 :=
  one (certified_pair (j:=27928) (d:=309) p12480911213 p12480911831 (by decide +kernel))
private theorem p10859 : Nat.Prime 10859 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p61 (.cons p89 .nil))) (by decide +kernel)
private theorem p347489 : Nat.Prime 347489 :=
  certified_prime (a:=3) (f:=[(2, 5), (10859, 1)]) (.cons p2 (.cons p10859 .nil)) (by decide +kernel)
private theorem p6240902441 : Nat.Prime 6240902441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (449, 1), (347489, 1)]) (.cons p2 (.cons p5 (.cons p449 (.cons p347489 .nil)))) (by decide +kernel)
private theorem p12481804883 : Nat.Prime 12481804883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6240902441, 1)]) (.cons p2 (.cons p6240902441 .nil)) (by decide +kernel)
private theorem p2197501 : Nat.Prime 2197501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 4), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 .nil)))) (by decide +kernel)
private theorem p12481805681 : Nat.Prime 12481805681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (71, 1), (2197501, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p2197501 .nil)))) (by decide +kernel)
private theorem row27929 : Covered 27929 27930 :=
  one (certified_pair (j:=27929) (d:=399) p12481804883 p12481805681 (by decide +kernel))
private theorem p65099 : Nat.Prime 65099 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (269, 1)]) (.cons p2 (.cons p11 (.cons p269 .nil))) (by decide +kernel)
private theorem p130199 : Nat.Prime 130199 :=
  certified_prime (a:=11) (f:=[(2, 1), (65099, 1)]) (.cons p2 (.cons p65099 .nil)) (by decide +kernel)
private theorem p12482698927 : Nat.Prime 12482698927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (29, 2), (130199, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p130199 .nil))))) (by decide +kernel)
private theorem p17389 : Nat.Prime 17389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p69557 : Nat.Prime 69557 :=
  certified_prime (a:=2) (f:=[(2, 2), (17389, 1)]) (.cons p2 (.cons p17389 .nil)) (by decide +kernel)
private theorem p12482699221 : Nat.Prime 12482699221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (997, 1), (69557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p997 (.cons p69557 .nil))))) (by decide +kernel)
private theorem row27930 : Covered 27930 27931 :=
  one (certified_pair (j:=27930) (d:=147) p12482698927 p12482699221 (by decide +kernel))
private theorem p28051 : Nat.Prime 28051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p3120898159 : Nat.Prime 3120898159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (883, 1), (28051, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p883 (.cons p28051 .nil))))) (by decide +kernel)
private theorem p12483592637 : Nat.Prime 12483592637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3120898159, 1)]) (.cons p2 (.cons p3120898159 .nil)) (by decide +kernel)
private theorem p7121 : Nat.Prime 7121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p14243 : Nat.Prime 14243 :=
  certified_prime (a:=2) (f:=[(2, 1), (7121, 1)]) (.cons p2 (.cons p7121 .nil)) (by decide +kernel)
private theorem p5070509 : Nat.Prime 5070509 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (14243, 1)]) (.cons p2 (.cons p89 (.cons p14243 .nil))) (by decide +kernel)
private theorem p12483593159 : Nat.Prime 12483593159 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (1231, 1), (5070509, 1)]) (.cons p2 (.cons p1231 (.cons p5070509 .nil))) (by decide +kernel)
private theorem row27931 : Covered 27931 27932 :=
  one (certified_pair (j:=27931) (d:=261) p12483592637 p12483593159 (by decide +kernel))
private theorem p71161 : Nat.Prime 71161 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p593 .nil)))) (by decide +kernel)
private theorem p29033689 : Nat.Prime 29033689 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1), (71161, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71161 .nil)))) (by decide +kernel)
private theorem p12484486271 : Nat.Prime 12484486271 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (43, 1), (29033689, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p29033689 .nil)))) (by decide +kernel)
private theorem p12484487237 : Nat.Prime 12484487237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (47, 1), (79, 1), (64661, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p79 (.cons p64661 .nil))))) (by decide +kernel)
private theorem row27932 : Covered 27932 27933 :=
  one (certified_pair (j:=27932) (d:=483) p12484486271 p12484487237 (by decide +kernel))
private theorem p2080896751 : Nat.Prime 2080896751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 3), (149, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p2069 .nil))))) (by decide +kernel)
private theorem p12485380507 : Nat.Prime 12485380507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2080896751, 1)]) (.cons p2 (.cons p3 (.cons p2080896751 .nil))) (by decide +kernel)
private theorem p2489111 : Nat.Prime 2489111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (41, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 (.cons p467 .nil))))) (by decide +kernel)
private theorem p12485380777 : Nat.Prime 12485380777 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (19, 1), (2489111, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p2489111 .nil))))) (by decide +kernel)
private theorem row27933 : Covered 27933 27934 :=
  one (certified_pair (j:=27933) (d:=135) p12485380507 p12485380777 (by decide +kernel))
private theorem p82471 : Nat.Prime 82471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2749 .nil)))) (by decide +kernel)
private theorem p12486274343 : Nat.Prime 12486274343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (61, 1), (73, 1), (82471, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p73 (.cons p82471 .nil))))) (by decide +kernel)
private theorem p1221749 : Nat.Prime 1221749 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (27767, 1)]) (.cons p2 (.cons p11 (.cons p27767 .nil))) (by decide +kernel)
private theorem p12486274781 : Nat.Prime 12486274781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (73, 1), (1221749, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 (.cons p1221749 .nil))))) (by decide +kernel)
private theorem row27934 : Covered 27934 27935 :=
  one (certified_pair (j:=27934) (d:=219) p12486274343 p12486274781 (by decide +kernel))
private theorem p11093 : Nat.Prime 11093 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (59, 1)]) (.cons p2 (.cons p47 (.cons p59 .nil))) (by decide +kernel)
private theorem p14071 : Nat.Prime 14071 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 .nil))))) (by decide +kernel)
private theorem p12487168241 : Nat.Prime 12487168241 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (11093, 1), (14071, 1)]) (.cons p2 (.cons p5 (.cons p11093 (.cons p14071 .nil)))) (by decide +kernel)
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12487168787 : Nat.Prime 12487168787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 2), (2381, 1), (4957, 1)]) (.cons p2 (.cons p23 (.cons p2381 (.cons p4957 .nil)))) (by decide +kernel)
private theorem row27935 : Covered 27935 27936 :=
  one (certified_pair (j:=27935) (d:=273) p12487168241 p12487168787 (by decide +kernel))
private theorem p23041 : Nat.Prime 23041 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p506903 : Nat.Prime 506903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23041, 1)]) (.cons p2 (.cons p11 (.cons p23041 .nil))) (by decide +kernel)
private theorem p12488062309 : Nat.Prime 12488062309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (2053, 1), (506903, 1)]) (.cons p2 (.cons p3 (.cons p2053 (.cons p506903 .nil)))) (by decide +kernel)
private theorem p20129 : Nat.Prime 20129 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p402581 : Nat.Prime 402581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (20129, 1)]) (.cons p2 (.cons p5 (.cons p20129 .nil))) (by decide +kernel)
private theorem p189213071 : Nat.Prime 189213071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (402581, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p402581 .nil)))) (by decide +kernel)
private theorem p12488062687 : Nat.Prime 12488062687 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (189213071, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p189213071 .nil)))) (by decide +kernel)
private theorem row27936 : Covered 27936 27937 :=
  one (certified_pair (j:=27936) (d:=189) p12488062309 p12488062687 (by decide +kernel))
private theorem p324557 : Nat.Prime 324557 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (1979, 1)]) (.cons p2 (.cons p41 (.cons p1979 .nil))) (by decide +kernel)
private theorem p8438483 : Nat.Prime 8438483 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (324557, 1)]) (.cons p2 (.cons p13 (.cons p324557 .nil))) (by decide +kernel)
private theorem p16876967 : Nat.Prime 16876967 :=
  certified_prime (a:=5) (f:=[(2, 1), (8438483, 1)]) (.cons p2 (.cons p8438483 .nil)) (by decide +kernel)
private theorem p12488955581 : Nat.Prime 12488955581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (16876967, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p16876967 .nil)))) (by decide +kernel)
private theorem p181721 : Nat.Prime 181721 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p12488957447 : Nat.Prime 12488957447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (4909, 1), (181721, 1)]) (.cons p2 (.cons p7 (.cons p4909 (.cons p181721 .nil)))) (by decide +kernel)
private theorem row27937 : Covered 27937 27938 :=
  one (certified_pair (j:=27937) (d:=933) p12488955581 p12488957447 (by decide +kernel))
private theorem p1345889 : Nat.Prime 1345889 :=
  certified_prime (a:=3) (f:=[(2, 5), (137, 1), (307, 1)]) (.cons p2 (.cons p137 (.cons p307 .nil))) (by decide +kernel)
private theorem p43068449 : Nat.Prime 43068449 :=
  certified_prime (a:=3) (f:=[(2, 5), (1345889, 1)]) (.cons p2 (.cons p1345889 .nil)) (by decide +kernel)
private theorem p12489850211 : Nat.Prime 12489850211 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (43068449, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p43068449 .nil)))) (by decide +kernel)
private theorem p5068933 : Nat.Prime 5068933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (3491, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3491 .nil)))) (by decide +kernel)
private theorem p12489850913 : Nat.Prime 12489850913 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (11, 1), (5068933, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p5068933 .nil)))) (by decide +kernel)
private theorem row27938 : Covered 27938 27939 :=
  one (certified_pair (j:=27938) (d:=351) p12489850211 p12489850913 (by decide +kernel))
private theorem p11579 : Nat.Prime 11579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (827, 1)]) (.cons p2 (.cons p7 (.cons p827 .nil))) (by decide +kernel)
private theorem p903163 : Nat.Prime 903163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (11579, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p11579 .nil)))) (by decide +kernel)
private theorem p12490744291 : Nat.Prime 12490744291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (461, 1), (903163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 (.cons p903163 .nil))))) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p17093 : Nat.Prime 17093 :=
  certified_prime (a:=2) (f:=[(2, 2), (4273, 1)]) (.cons p2 (.cons p4273 .nil)) (by decide +kernel)
private theorem p11828357 : Nat.Prime 11828357 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (17093, 1)]) (.cons p2 (.cons p173 (.cons p17093 .nil))) (by decide +kernel)
private theorem p12490744993 : Nat.Prime 12490744993 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (11828357, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p11828357 .nil)))) (by decide +kernel)
private theorem row27939 : Covered 27939 27940 :=
  one (certified_pair (j:=27939) (d:=351) p12490744291 p12490744993 (by decide +kernel))
private theorem p6752237 : Nat.Prime 6752237 :=
  certified_prime (a:=2) (f:=[(2, 2), (271, 1), (6229, 1)]) (.cons p2 (.cons p271 (.cons p6229 .nil))) (by decide +kernel)
private theorem p12491638451 : Nat.Prime 12491638451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (37, 1), (6752237, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p6752237 .nil)))) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p12491639057 : Nat.Prime 12491639057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 2), (1999, 1), (2311, 1)]) (.cons p2 (.cons p13 (.cons p1999 (.cons p2311 .nil)))) (by decide +kernel)
private theorem row27940 : Covered 27940 27941 :=
  one (certified_pair (j:=27940) (d:=303) p12491638451 p12491639057 (by decide +kernel))
private theorem p26267 : Nat.Prime 26267 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (571, 1)]) (.cons p2 (.cons p23 (.cons p571 .nil))) (by decide +kernel)
private theorem p12492532667 : Nat.Prime 12492532667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (6427, 1), (26267, 1)]) (.cons p2 (.cons p37 (.cons p6427 (.cons p26267 .nil)))) (by decide +kernel)
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p107843 : Nat.Prime 107843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (7703, 1)]) (.cons p2 (.cons p7 (.cons p7703 .nil))) (by decide +kernel)
private theorem p1561566641 : Nat.Prime 1561566641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (181, 1), (107843, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p107843 .nil)))) (by decide +kernel)
private theorem p12492533129 : Nat.Prime 12492533129 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1561566641, 1)]) (.cons p2 (.cons p1561566641 .nil)) (by decide +kernel)
private theorem row27941 : Covered 27941 27942 :=
  one (certified_pair (j:=27941) (d:=231) p12492532667 p12492533129 (by decide +kernel))
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6277 : Nat.Prime 6277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p12493426951 : Nat.Prime 12493426951 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (4423, 1), (6277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4423 (.cons p6277 .nil))))) (by decide +kernel)
private theorem p9377 : Nat.Prime 9377 :=
  certified_prime (a:=3) (f:=[(2, 5), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p111029 : Nat.Prime 111029 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (677, 1)]) (.cons p2 (.cons p41 (.cons p677 .nil))) (by decide +kernel)
private theorem p12493427197 : Nat.Prime 12493427197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (9377, 1), (111029, 1)]) (.cons p2 (.cons p3 (.cons p9377 (.cons p111029 .nil)))) (by decide +kernel)
private theorem row27942 : Covered 27942 27943 :=
  one (certified_pair (j:=27942) (d:=123) p12493426951 p12493427197 (by decide +kernel))
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p12821 : Nat.Prime 12821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p641 .nil))) (by decide +kernel)
private theorem p208238683 : Nat.Prime 208238683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2707, 1), (12821, 1)]) (.cons p2 (.cons p3 (.cons p2707 (.cons p12821 .nil)))) (by decide +kernel)
private theorem p1249432099 : Nat.Prime 1249432099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (208238683, 1)]) (.cons p2 (.cons p3 (.cons p208238683 .nil))) (by decide +kernel)
private theorem p12494320991 : Nat.Prime 12494320991 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1249432099, 1)]) (.cons p2 (.cons p5 (.cons p1249432099 .nil))) (by decide +kernel)
private theorem p39551 : Nat.Prime 39551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p113 .nil)))) (by decide +kernel)
private theorem p5062529 : Nat.Prime 5062529 :=
  certified_prime (a:=3) (f:=[(2, 7), (39551, 1)]) (.cons p2 (.cons p39551 .nil)) (by decide +kernel)
private theorem p12494321573 : Nat.Prime 12494321573 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (617, 1), (5062529, 1)]) (.cons p2 (.cons p617 (.cons p5062529 .nil))) (by decide +kernel)
private theorem row27943 : Covered 27943 27944 :=
  one (certified_pair (j:=27943) (d:=291) p12494320991 p12494321573 (by decide +kernel))
private theorem p1416691 : Nat.Prime 1416691 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 5), (5, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p178503067 : Nat.Prime 178503067 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (1416691, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1416691 .nil)))) (by decide +kernel)
private theorem p12495214691 : Nat.Prime 12495214691 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (178503067, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p178503067 .nil)))) (by decide +kernel)
private theorem p551519 : Nat.Prime 551519 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 2), (43, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6618229 : Nat.Prime 6618229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (551519, 1)]) (.cons p2 (.cons p3 (.cons p551519 .nil))) (by decide +kernel)
private theorem p12495216353 : Nat.Prime 12495216353 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (59, 1), (6618229, 1)]) (.cons p2 (.cons p59 (.cons p6618229 .nil))) (by decide +kernel)
private theorem row27944 : Covered 27944 27945 :=
  one (certified_pair (j:=27944) (d:=831) p12495214691 p12495216353 (by decide +kernel))
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p12496109629 : Nat.Prime 12496109629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (127, 1), (337, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p127 (.cons p337 (.cons p839 .nil)))))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p29921 : Nat.Prime 29921 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p538579 : Nat.Prime 538579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29921, 1)]) (.cons p2 (.cons p3 (.cons p29921 .nil))) (by decide +kernel)
private theorem p12496109959 : Nat.Prime 12496109959 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (1289, 1), (538579, 1)]) (.cons p2 (.cons p3 (.cons p1289 (.cons p538579 .nil)))) (by decide +kernel)
private theorem row27945 : Covered 27945 27946 :=
  one (certified_pair (j:=27945) (d:=165) p12496109629 p12496109959 (by decide +kernel))
private theorem p80317 : Nat.Prime 80317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p97 .nil)))) (by decide +kernel)
private theorem p12497003933 : Nat.Prime 12497003933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (5557, 1), (80317, 1)]) (.cons p2 (.cons p7 (.cons p5557 (.cons p80317 .nil)))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p128393 : Nat.Prime 128393 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1459, 1)]) (.cons p2 (.cons p11 (.cons p1459 .nil))) (by decide +kernel)
private theorem p12497004263 : Nat.Prime 12497004263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (1187, 1), (128393, 1)]) (.cons p2 (.cons p41 (.cons p1187 (.cons p128393 .nil)))) (by decide +kernel)
private theorem row27946 : Covered 27946 27947 :=
  one (certified_pair (j:=27946) (d:=165) p12497003933 p12497004263 (by decide +kernel))
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p25610447 : Nat.Prime 25610447 :=
  certified_prime (a:=5) (f:=[(2, 1), (2939, 1), (4357, 1)]) (.cons p2 (.cons p2939 (.cons p4357 .nil))) (by decide +kernel)
private theorem p12497898137 : Nat.Prime 12497898137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (61, 1), (25610447, 1)]) (.cons p2 (.cons p61 (.cons p25610447 .nil))) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7321 : Nat.Prime 7321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p12497898731 : Nat.Prime 12497898731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (3221, 1), (7321, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p3221 (.cons p7321 .nil))))) (by decide +kernel)
private theorem row27947 : Covered 27947 27948 :=
  one (certified_pair (j:=27947) (d:=297) p12497898137 p12497898731 (by decide +kernel))
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1108049 : Nat.Prime 1108049 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (3011, 1)]) (.cons p2 (.cons p23 (.cons p3011 .nil))) (by decide +kernel)
private theorem p12498792721 : Nat.Prime 12498792721 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (47, 1), (1108049, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p1108049 .nil))))) (by decide +kernel)
private theorem p4969 : Nat.Prime 4969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p258389 : Nat.Prime 258389 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (4969, 1)]) (.cons p2 (.cons p13 (.cons p4969 .nil))) (by decide +kernel)
private theorem p71832143 : Nat.Prime 71832143 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (258389, 1)]) (.cons p2 (.cons p139 (.cons p258389 .nil))) (by decide +kernel)
private theorem p12498792883 : Nat.Prime 12498792883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (71832143, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p71832143 .nil)))) (by decide +kernel)
private theorem row27948 : Covered 27948 27949 :=
  one (certified_pair (j:=27948) (d:=81) p12498792721 p12498792883 (by decide +kernel))
private theorem p678593 : Nat.Prime 678593 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (461, 1)]) (.cons p2 (.cons p23 (.cons p461 .nil))) (by decide +kernel)
private theorem p4071559 : Nat.Prime 4071559 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (678593, 1)]) (.cons p2 (.cons p3 (.cons p678593 .nil))) (by decide +kernel)
private theorem p12499686131 : Nat.Prime 12499686131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (307, 1), (4071559, 1)]) (.cons p2 (.cons p5 (.cons p307 (.cons p4071559 .nil)))) (by decide +kernel)
private theorem p493201 : Nat.Prime 493201 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p5918413 : Nat.Prime 5918413 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (493201, 1)]) (.cons p2 (.cons p3 (.cons p493201 .nil))) (by decide +kernel)
private theorem p781230517 : Nat.Prime 781230517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (5918413, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5918413 .nil)))) (by decide +kernel)
private theorem p12499688273 : Nat.Prime 12499688273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (781230517, 1)]) (.cons p2 (.cons p781230517 .nil)) (by decide +kernel)
private theorem row27949 : Covered 27949 27950 :=
  one (certified_pair (j:=27949) (d:=1071) p12499686131 p12499688273 (by decide +kernel))
private theorem p6250290719 : Nat.Prime 6250290719 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (193, 1), (353, 1), (6553, 1)]) (.cons p2 (.cons p7 (.cons p193 (.cons p353 (.cons p6553 .nil))))) (by decide +kernel)
private theorem p12500581439 : Nat.Prime 12500581439 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (6250290719, 1)]) (.cons p2 (.cons p6250290719 .nil)) (by decide +kernel)
private theorem p82219 : Nat.Prime 82219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p193 .nil)))) (by decide +kernel)
private theorem p2466571 : Nat.Prime 2466571 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (82219, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p82219 .nil)))) (by decide +kernel)
private theorem p12500581829 : Nat.Prime 12500581829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (181, 1), (2466571, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p2466571 .nil)))) (by decide +kernel)
private theorem row27950 : Covered 27950 27951 :=
  one (certified_pair (j:=27950) (d:=195) p12500581439 p12500581829 (by decide +kernel))
private theorem p2083579343 : Nat.Prime 2083579343 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (157, 1), (467, 1), (1093, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p467 (.cons p1093 .nil))))) (by decide +kernel)
private theorem p12501476059 : Nat.Prime 12501476059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2083579343, 1)]) (.cons p2 (.cons p3 (.cons p2083579343 .nil))) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p67273 : Nat.Prime 67273 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (2803, 1)]) (.cons p2 (.cons p3 (.cons p2803 .nil))) (by decide +kernel)
private theorem p12501476137 : Nat.Prime 12501476137 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (29, 1), (89, 1), (67273, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p89 (.cons p67273 .nil))))) (by decide +kernel)
private theorem row27951 : Covered 27951 27952 :=
  one (certified_pair (j:=27951) (d:=39) p12501476059 p12501476137 (by decide +kernel))
private theorem p70321 : Nat.Prime 70321 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 .nil)))) (by decide +kernel)
private theorem p12502370591 : Nat.Prime 12502370591 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (773, 1), (70321, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p773 (.cons p70321 .nil))))) (by decide +kernel)
private theorem p12502370597 : Nat.Prime 12502370597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 2), (1511, 2)]) (.cons p2 (.cons p37 (.cons p1511 .nil))) (by decide +kernel)
private theorem row27952 : Covered 27952 27953 :=
  one (certified_pair (j:=27952) (d:=3) p12502370591 p12502370597 (by decide +kernel))
private theorem p27179 : Nat.Prime 27179 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (127, 1)]) (.cons p2 (.cons p107 (.cons p127 .nil))) (by decide +kernel)
private theorem p12503264087 : Nat.Prime 12503264087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (27179, 1), (230017, 1)]) (.cons p2 (.cons p27179 (.cons p230017 .nil))) (by decide +kernel)
private theorem p7547 : Nat.Prime 7547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p40074571 : Nat.Prime 40074571 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (59, 1), (7547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p7547 .nil))))) (by decide +kernel)
private theorem p3125816539 : Nat.Prime 3125816539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (40074571, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p40074571 .nil)))) (by decide +kernel)
private theorem p12503266157 : Nat.Prime 12503266157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3125816539, 1)]) (.cons p2 (.cons p3125816539 .nil)) (by decide +kernel)
private theorem row27953 : Covered 27953 27954 :=
  one (certified_pair (j:=27953) (d:=1035) p12503264087 p12503266157 (by decide +kernel))
private theorem p15211873 : Nat.Prime 15211873 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (13, 1), (17, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p239 .nil))))) (by decide +kernel)
private theorem p12504159607 : Nat.Prime 12504159607 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (15211873, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p15211873 .nil)))) (by decide +kernel)
private theorem p1754231 : Nat.Prime 1754231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 2), (607, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p607 .nil)))) (by decide +kernel)
private theorem p10525387 : Nat.Prime 10525387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1754231, 1)]) (.cons p2 (.cons p3 (.cons p1754231 .nil))) (by decide +kernel)
private theorem p12504159757 : Nat.Prime 12504159757 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 3), (11, 1), (10525387, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p10525387 .nil)))) (by decide +kernel)
private theorem row27954 : Covered 27954 27955 :=
  one (certified_pair (j:=27954) (d:=75) p12504159607 p12504159757 (by decide +kernel))
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p197677 : Nat.Prime 197677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (17, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1976771 : Nat.Prime 1976771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (197677, 1)]) (.cons p2 (.cons p5 (.cons p197677 .nil))) (by decide +kernel)
private theorem p12505053347 : Nat.Prime 12505053347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3163, 1), (1976771, 1)]) (.cons p2 (.cons p3163 (.cons p1976771 .nil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p12505055201 : Nat.Prime 12505055201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 2), (11, 1), (19, 1), (29, 1), (2579, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p29 (.cons p2579 .nil)))))) (by decide +kernel)
private theorem row27955 : Covered 27955 27956 :=
  one (certified_pair (j:=27955) (d:=927) p12505053347 p12505055201 (by decide +kernel))
private theorem p55921 : Nat.Prime 55921 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p12505948757 : Nat.Prime 12505948757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 3), (163, 1), (55921, 1)]) (.cons p2 (.cons p7 (.cons p163 (.cons p55921 .nil)))) (by decide +kernel)
private theorem p321341 : Nat.Prime 321341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (16067, 1)]) (.cons p2 (.cons p5 (.cons p16067 .nil))) (by decide +kernel)
private theorem p12505949039 : Nat.Prime 12505949039 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (29, 1), (61, 1), (321341, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p61 (.cons p321341 .nil))))) (by decide +kernel)
private theorem row27956 : Covered 27956 27957 :=
  one (certified_pair (j:=27956) (d:=141) p12505948757 p12505949039 (by decide +kernel))
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p12506843071 : Nat.Prime 12506843071 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 5), (5, 1), (821, 1), (6269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p821 (.cons p6269 .nil))))) (by decide +kernel)
private theorem p12506844037 : Nat.Prime 12506844037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (29, 2), (269, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p269 (.cons p271 .nil)))))) (by decide +kernel)
private theorem row27957 : Covered 27957 27958 :=
  one (certified_pair (j:=27957) (d:=483) p12506843071 p12506844037 (by decide +kernel))
private theorem p95701 : Nat.Prime 95701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p12507737897 : Nat.Prime 12507737897 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (17, 1), (31, 2), (95701, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p95701 .nil)))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6291619 : Nat.Prime 6291619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (157, 1), (6679, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p6679 .nil)))) (by decide +kernel)
private theorem p893409899 : Nat.Prime 893409899 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (6291619, 1)]) (.cons p2 (.cons p71 (.cons p6291619 .nil))) (by decide +kernel)
private theorem p12507738587 : Nat.Prime 12507738587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (893409899, 1)]) (.cons p2 (.cons p7 (.cons p893409899 .nil))) (by decide +kernel)
private theorem row27958 : Covered 27958 27959 :=
  one (certified_pair (j:=27958) (d:=345) p12507737897 p12507738587 (by decide +kernel))
private theorem p13921 : Nat.Prime 13921 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p9911753 : Nat.Prime 9911753 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (13921, 1)]) (.cons p2 (.cons p89 (.cons p13921 .nil))) (by decide +kernel)
private theorem p12508632287 : Nat.Prime 12508632287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (631, 1), (9911753, 1)]) (.cons p2 (.cons p631 (.cons p9911753 .nil))) (by decide +kernel)
private theorem p158017 : Nat.Prime 158017 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p823 .nil))) (by decide +kernel)
private theorem p1580171 : Nat.Prime 1580171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (158017, 1)]) (.cons p2 (.cons p5 (.cons p158017 .nil))) (by decide +kernel)
private theorem p12508633637 : Nat.Prime 12508633637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1979, 1), (1580171, 1)]) (.cons p2 (.cons p1979 (.cons p1580171 .nil))) (by decide +kernel)
private theorem row27959 : Covered 27959 27960 :=
  one (certified_pair (j:=27959) (d:=675) p12508632287 p12508633637 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12509526637 : Nat.Prime 12509526637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (71, 1), (223, 1), (1291, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 (.cons p223 (.cons p1291 .nil)))))) (by decide +kernel)
private theorem p272717 : Nat.Prime 272717 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (2351, 1)]) (.cons p2 (.cons p29 (.cons p2351 .nil))) (by decide +kernel)
private theorem p12509528791 : Nat.Prime 12509528791 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (139, 1), (272717, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p139 (.cons p272717 .nil)))))) (by decide +kernel)
private theorem row27960 : Covered 27960 27961 :=
  one (certified_pair (j:=27960) (d:=1077) p12509526637 p12509528791 (by decide +kernel))
private theorem p91397 : Nat.Prime 91397 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (313, 1)]) (.cons p2 (.cons p73 (.cons p313 .nil))) (by decide +kernel)
private theorem p53924231 : Nat.Prime 53924231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (59, 1), (91397, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p91397 .nil)))) (by decide +kernel)
private theorem p107848463 : Nat.Prime 107848463 :=
  certified_prime (a:=5) (f:=[(2, 1), (53924231, 1)]) (.cons p2 (.cons p53924231 .nil)) (by decide +kernel)
private theorem p12510421709 : Nat.Prime 12510421709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (107848463, 1)]) (.cons p2 (.cons p29 (.cons p107848463 .nil))) (by decide +kernel)
private theorem p662839 : Nat.Prime 662839 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p12510423287 : Nat.Prime 12510423287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (9437, 1), (662839, 1)]) (.cons p2 (.cons p9437 (.cons p662839 .nil))) (by decide +kernel)
private theorem row27961 : Covered 27961 27962 :=
  one (certified_pair (j:=27961) (d:=789) p12510421709 p12510423287 (by decide +kernel))
private theorem p27611 : Nat.Prime 27611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p251 .nil)))) (by decide +kernel)
private theorem p12511317209 : Nat.Prime 12511317209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (4357, 1), (27611, 1)]) (.cons p2 (.cons p13 (.cons p4357 (.cons p27611 .nil)))) (by decide +kernel)
private theorem p364379 : Nat.Prime 364379 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (1531, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1531 .nil)))) (by decide +kernel)
private theorem p169071857 : Nat.Prime 169071857 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (364379, 1)]) (.cons p2 (.cons p29 (.cons p364379 .nil))) (by decide +kernel)
private theorem p12511317419 : Nat.Prime 12511317419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (169071857, 1)]) (.cons p2 (.cons p37 (.cons p169071857 .nil))) (by decide +kernel)
private theorem row27962 : Covered 27962 27963 :=
  one (certified_pair (j:=27962) (d:=105) p12511317209 p12511317419 (by decide +kernel))
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p12512212021 : Nat.Prime 12512212021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (11, 1), (113, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p113 (.cons p2663 .nil))))))) (by decide +kernel)
private theorem p19421 : Nat.Prime 19421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p971 .nil))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p107377 : Nat.Prime 107377 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p2237 .nil))) (by decide +kernel)
private theorem p12512212303 : Nat.Prime 12512212303 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19421, 1), (107377, 1)]) (.cons p2 (.cons p3 (.cons p19421 (.cons p107377 .nil)))) (by decide +kernel)
private theorem row27963 : Covered 27963 27964 :=
  one (certified_pair (j:=27963) (d:=141) p12512212021 p12512212303 (by decide +kernel))
private theorem p9323 : Nat.Prime 9323 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p59 (.cons p79 .nil))) (by decide +kernel)
private theorem p142194397 : Nat.Prime 142194397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (41, 1), (9323, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p9323 .nil))))) (by decide +kernel)
private theorem p12513106937 : Nat.Prime 12513106937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (142194397, 1)]) (.cons p2 (.cons p11 (.cons p142194397 .nil))) (by decide +kernel)
private theorem p14723 : Nat.Prime 14723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (433, 1)]) (.cons p2 (.cons p17 (.cons p433 .nil))) (by decide +kernel)
private theorem p12513107147 : Nat.Prime 12513107147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (409, 1), (1039, 1), (14723, 1)]) (.cons p2 (.cons p409 (.cons p1039 (.cons p14723 .nil)))) (by decide +kernel)
private theorem row27964 : Covered 27964 27965 :=
  one (certified_pair (j:=27964) (d:=105) p12513106937 p12513107147 (by decide +kernel))
private theorem p576151 : Nat.Prime 576151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (23, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p167 .nil))))) (by decide +kernel)
private theorem p6913813 : Nat.Prime 6913813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (576151, 1)]) (.cons p2 (.cons p3 (.cons p576151 .nil))) (by decide +kernel)
private theorem p12514001531 : Nat.Prime 12514001531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (181, 1), (6913813, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p6913813 .nil)))) (by decide +kernel)
private theorem p94849 : Nat.Prime 94849 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2655773 : Nat.Prime 2655773 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (94849, 1)]) (.cons p2 (.cons p7 (.cons p94849 .nil))) (by decide +kernel)
private theorem p12514002377 : Nat.Prime 12514002377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19, 1), (31, 1), (2655773, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p2655773 .nil)))) (by decide +kernel)
private theorem row27965 : Covered 27965 27966 :=
  one (certified_pair (j:=27965) (d:=423) p12514001531 p12514002377 (by decide +kernel))
private theorem p4514753 : Nat.Prime 4514753 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 3), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p12514895317 : Nat.Prime 12514895317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (4514753, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p4514753 .nil))))) (by decide +kernel)
private theorem p23623 : Nat.Prime 23623 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p127 .nil)))) (by decide +kernel)
private theorem p521454103 : Nat.Prime 521454103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (283, 1), (23623, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p283 (.cons p23623 .nil))))) (by decide +kernel)
private theorem p2085816413 : Nat.Prime 2085816413 :=
  certified_prime (a:=2) (f:=[(2, 2), (521454103, 1)]) (.cons p2 (.cons p521454103 .nil)) (by decide +kernel)
private theorem p12514898479 : Nat.Prime 12514898479 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2085816413, 1)]) (.cons p2 (.cons p3 (.cons p2085816413 .nil))) (by decide +kernel)
private theorem row27966 : Covered 27966 27967 :=
  one (certified_pair (j:=27966) (d:=1581) p12514895317 p12514898479 (by decide +kernel))
private theorem p12515791829 : Nat.Prime 12515791829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (277, 1), (397, 1), (769, 1)]) (.cons p2 (.cons p37 (.cons p277 (.cons p397 (.cons p769 .nil))))) (by decide +kernel)
private theorem p99409 : Nat.Prime 99409 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (19, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p109 .nil)))) (by decide +kernel)
private theorem p12515791919 : Nat.Prime 12515791919 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (23, 2), (99409, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p99409 .nil))))) (by decide +kernel)
private theorem row27967 : Covered 27967 27968 :=
  one (certified_pair (j:=27967) (d:=45) p12515791829 p12515791919 (by decide +kernel))
private theorem p7949 : Nat.Prime 7949 :=
  certified_prime (a:=2) (f:=[(2, 2), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p49207 : Nat.Prime 49207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p139 .nil)))) (by decide +kernel)
private theorem p12516686177 : Nat.Prime 12516686177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7949, 1), (49207, 1)]) (.cons p2 (.cons p7949 (.cons p49207 .nil))) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p1851581 : Nat.Prime 1851581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (2153, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p2153 .nil)))) (by decide +kernel)
private theorem p481411061 : Nat.Prime 481411061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (1851581, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1851581 .nil)))) (by decide +kernel)
private theorem p12516687587 : Nat.Prime 12516687587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (481411061, 1)]) (.cons p2 (.cons p13 (.cons p481411061 .nil))) (by decide +kernel)
private theorem row27968 : Covered 27968 27969 :=
  one (certified_pair (j:=27968) (d:=705) p12516686177 p12516687587 (by decide +kernel))
private theorem p1686551 : Nat.Prime 1686551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (89, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p379 .nil)))) (by decide +kernel)
private theorem p12517581523 : Nat.Prime 12517581523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1237, 1), (1686551, 1)]) (.cons p2 (.cons p3 (.cons p1237 (.cons p1686551 .nil)))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12517582321 : Nat.Prime 12517582321 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (1259, 1), (4603, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1259 (.cons p4603 .nil))))) (by decide +kernel)
private theorem row27969 : Covered 27969 27970 :=
  one (certified_pair (j:=27969) (d:=399) p12517581523 p12517582321 (by decide +kernel))
private theorem p77713 : Nat.Prime 77713 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1619, 1)]) (.cons p2 (.cons p3 (.cons p1619 .nil))) (by decide +kernel)
private theorem p12518476319 : Nat.Prime 12518476319 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (239, 1), (337, 1), (77713, 1)]) (.cons p2 (.cons p239 (.cons p337 (.cons p77713 .nil)))) (by decide +kernel)
private theorem p21211 : Nat.Prime 21211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 .nil))))) (by decide +kernel)
private theorem p147547 : Nat.Prime 147547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p12518477669 : Nat.Prime 12518477669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (21211, 1), (147547, 1)]) (.cons p2 (.cons p21211 (.cons p147547 .nil))) (by decide +kernel)
private theorem row27970 : Covered 27970 27971 :=
  one (certified_pair (j:=27970) (d:=675) p12518476319 p12518477669 (by decide +kernel))
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p5659 : Nat.Prime 5659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p12519371747 : Nat.Prime 12519371747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (5449, 1), (5659, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p5449 (.cons p5659 .nil))))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p12519372449 : Nat.Prime 12519372449 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 2), (563, 1), (5743, 1)]) (.cons p2 (.cons p11 (.cons p563 (.cons p5743 .nil)))) (by decide +kernel)
private theorem row27971 : Covered 27971 27972 :=
  one (certified_pair (j:=27971) (d:=351) p12519371747 p12519372449 (by decide +kernel))
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p639311 : Nat.Prime 639311 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (9133, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9133 .nil)))) (by decide +kernel)
private theorem p65209723 : Nat.Prime 65209723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (639311, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p639311 .nil)))) (by decide +kernel)
private theorem p12520266817 : Nat.Prime 12520266817 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 1), (65209723, 1)]) (.cons p2 (.cons p3 (.cons p65209723 .nil))) (by decide +kernel)
private theorem p29411 : Nat.Prime 29411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p173 .nil)))) (by decide +kernel)
private theorem p2529347 : Nat.Prime 2529347 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (29411, 1)]) (.cons p2 (.cons p43 (.cons p29411 .nil))) (by decide +kernel)
private theorem p12520267651 : Nat.Prime 12520267651 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (2529347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2529347 .nil))))) (by decide +kernel)
private theorem row27972 : Covered 27972 27973 :=
  one (certified_pair (j:=27972) (d:=417) p12520266817 p12520267651 (by decide +kernel))
private theorem p202529 : Nat.Prime 202529 :=
  certified_prime (a:=3) (f:=[(2, 5), (6329, 1)]) (.cons p2 (.cons p6329 .nil)) (by decide +kernel)
private theorem p1620233 : Nat.Prime 1620233 :=
  certified_prime (a:=3) (f:=[(2, 3), (202529, 1)]) (.cons p2 (.cons p202529 .nil)) (by decide +kernel)
private theorem p38885593 : Nat.Prime 38885593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1620233, 1)]) (.cons p2 (.cons p3 (.cons p1620233 .nil))) (by decide +kernel)
private theorem p12521160947 : Nat.Prime 12521160947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (38885593, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p38885593 .nil)))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p90127 : Nat.Prime 90127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1669, 1)]) (.cons p2 (.cons p3 (.cons p1669 .nil))) (by decide +kernel)
private theorem p12521163857 : Nat.Prime 12521163857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (19, 1), (457, 1), (90127, 1)]) (.cons p2 (.cons p19 (.cons p457 (.cons p90127 .nil)))) (by decide +kernel)
private theorem row27973 : Covered 27973 27974 :=
  one (certified_pair (j:=27973) (d:=1455) p12521160947 p12521163857 (by decide +kernel))
private theorem p38447 : Nat.Prime 38447 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (409, 1)]) (.cons p2 (.cons p47 (.cons p409 .nil))) (by decide +kernel)
private theorem p538259 : Nat.Prime 538259 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (38447, 1)]) (.cons p2 (.cons p7 (.cons p38447 .nil))) (by decide +kernel)
private theorem p12522057377 : Nat.Prime 12522057377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (727, 1), (538259, 1)]) (.cons p2 (.cons p727 (.cons p538259 .nil))) (by decide +kernel)
private theorem p118132621 : Nat.Prime 118132621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (163, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p163 (.cons p257 .nil)))))) (by decide +kernel)
private theorem p12522057827 : Nat.Prime 12522057827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (53, 1), (118132621, 1)]) (.cons p2 (.cons p53 (.cons p118132621 .nil))) (by decide +kernel)
private theorem row27974 : Covered 27974 27975 :=
  one (certified_pair (j:=27974) (d:=225) p12522057377 p12522057827 (by decide +kernel))
private theorem p12522952609 : Nat.Prime 12522952609 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 1), (29, 1), (43, 1), (73, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 (.cons p73 (.cons p1433 .nil)))))) (by decide +kernel)
private theorem p1232089 : Nat.Prime 1232089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (13, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p359 .nil))))) (by decide +kernel)
private theorem p27105959 : Nat.Prime 27105959 :=
  certified_prime (a:=17) (f:=[(2, 1), (11, 1), (1232089, 1)]) (.cons p2 (.cons p11 (.cons p1232089 .nil))) (by decide +kernel)
private theorem p12522953059 : Nat.Prime 12522953059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (27105959, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p27105959 .nil))))) (by decide +kernel)
private theorem row27975 : Covered 27975 27976 :=
  one (certified_pair (j:=27975) (d:=225) p12522952609 p12522953059 (by decide +kernel))
private theorem p255923 : Nat.Prime 255923 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (3121, 1)]) (.cons p2 (.cons p41 (.cons p3121 .nil))) (by decide +kernel)
private theorem p3130961983 : Nat.Prime 3130961983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2039, 1), (255923, 1)]) (.cons p2 (.cons p3 (.cons p2039 (.cons p255923 .nil)))) (by decide +kernel)
private theorem p12523847933 : Nat.Prime 12523847933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3130961983, 1)]) (.cons p2 (.cons p3130961983 .nil)) (by decide +kernel)
private theorem p42899 : Nat.Prime 42899 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (241, 1)]) (.cons p2 (.cons p89 (.cons p241 .nil))) (by decide +kernel)
private theorem p145969 : Nat.Prime 145969 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (3041, 1)]) (.cons p2 (.cons p3 (.cons p3041 .nil))) (by decide +kernel)
private theorem p12523848263 : Nat.Prime 12523848263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (42899, 1), (145969, 1)]) (.cons p2 (.cons p42899 (.cons p145969 .nil))) (by decide +kernel)
private theorem row27976 : Covered 27976 27977 :=
  one (certified_pair (j:=27976) (d:=165) p12523847933 p12523848263 (by decide +kernel))
private theorem p1851677 : Nat.Prime 1851677 :=
  certified_prime (a:=2) (f:=[(2, 2), (449, 1), (1031, 1)]) (.cons p2 (.cons p449 (.cons p1031 .nil))) (by decide +kernel)
private theorem p12524743229 : Nat.Prime 12524743229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (89, 1), (1851677, 1)]) (.cons p2 (.cons p19 (.cons p89 (.cons p1851677 .nil)))) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p53681 : Nat.Prime 53681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p12524743559 : Nat.Prime 12524743559 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (43, 1), (2713, 1), (53681, 1)]) (.cons p2 (.cons p43 (.cons p2713 (.cons p53681 .nil)))) (by decide +kernel)
private theorem row27977 : Covered 27977 27978 :=
  one (certified_pair (j:=27977) (d:=165) p12524743229 p12524743559 (by decide +kernel))
private theorem p6231661 : Nat.Prime 6231661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (283, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 (.cons p367 .nil))))) (by decide +kernel)
private theorem p12525638611 : Nat.Prime 12525638611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (67, 1), (6231661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p6231661 .nil))))) (by decide +kernel)
private theorem p12525638833 : Nat.Prime 12525638833 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (103, 1), (223, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p223 (.cons p541 .nil)))))) (by decide +kernel)
private theorem row27978 : Covered 27978 27979 :=
  one (certified_pair (j:=27978) (d:=111) p12525638611 p12525638833 (by decide +kernel))
private theorem p58579 : Nat.Prime 58579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p751 .nil)))) (by decide +kernel)
private theorem p34795927 : Nat.Prime 34795927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (58579, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p58579 .nil)))) (by decide +kernel)
private theorem p208775563 : Nat.Prime 208775563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (34795927, 1)]) (.cons p2 (.cons p3 (.cons p34795927 .nil))) (by decide +kernel)
private theorem p1252653379 : Nat.Prime 1252653379 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (208775563, 1)]) (.cons p2 (.cons p3 (.cons p208775563 .nil))) (by decide +kernel)
private theorem p12526533791 : Nat.Prime 12526533791 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (1252653379, 1)]) (.cons p2 (.cons p5 (.cons p1252653379 .nil))) (by decide +kernel)
private theorem p480091 : Nat.Prime 480091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1231 .nil))))) (by decide +kernel)
private theorem p12526534373 : Nat.Prime 12526534373 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (593, 1), (480091, 1)]) (.cons p2 (.cons p11 (.cons p593 (.cons p480091 .nil)))) (by decide +kernel)
private theorem row27979 : Covered 27979 27980 :=
  one (certified_pair (j:=27979) (d:=291) p12526533791 p12526534373 (by decide +kernel))
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p12527429339 : Nat.Prime 12527429339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (43, 1), (1087, 1), (4621, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p1087 (.cons p4621 .nil))))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p92113453 : Nat.Prime 92113453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (823, 1), (3109, 1)]) (.cons p2 (.cons p3 (.cons p823 (.cons p3109 .nil)))) (by decide +kernel)
private theorem p12527429609 : Nat.Prime 12527429609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (92113453, 1)]) (.cons p2 (.cons p17 (.cons p92113453 .nil))) (by decide +kernel)
private theorem row27980 : Covered 27980 27981 :=
  one (certified_pair (j:=27980) (d:=135) p12527429339 p12527429609 (by decide +kernel))
private theorem p29129 : Nat.Prime 29129 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (331, 1)]) (.cons p2 (.cons p11 (.cons p331 .nil))) (by decide +kernel)
private theorem p12528324643 : Nat.Prime 12528324643 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (739, 1), (29129, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p739 (.cons p29129 .nil))))) (by decide +kernel)
private theorem p6214447 : Nat.Prime 6214447 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (31, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p37 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p12528325153 : Nat.Prime 12528325153 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 5), (3, 2), (7, 1), (6214447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6214447 .nil)))) (by decide +kernel)
private theorem row27981 : Covered 27981 27982 :=
  one (certified_pair (j:=27981) (d:=255) p12528324643 p12528325153 (by decide +kernel))
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p12529220009 : Nat.Prime 12529220009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19, 1), (23, 1), (1321, 1), (2713, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p1321 (.cons p2713 .nil))))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p4065289 : Nat.Prime 4065289 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (113, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p1499 .nil)))) (by decide +kernel)
private theorem p12529220699 : Nat.Prime 12529220699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (67, 1), (4065289, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p4065289 .nil)))) (by decide +kernel)
private theorem row27982 : Covered 27982 27983 :=
  one (certified_pair (j:=27982) (d:=345) p12529220009 p12529220699 (by decide +kernel))
private theorem p179001649 : Nat.Prime 179001649 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (7, 1), (311, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p311 (.cons p571 .nil))))) (by decide +kernel)
private theorem p12530115431 : Nat.Prime 12530115431 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (179001649, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p179001649 .nil)))) (by decide +kernel)
private theorem p241931 : Nat.Prime 241931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (1861, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1861 .nil)))) (by decide +kernel)
private theorem p483863 : Nat.Prime 483863 :=
  certified_prime (a:=5) (f:=[(2, 1), (241931, 1)]) (.cons p2 (.cons p241931 .nil)) (by decide +kernel)
private theorem p3132529063 : Nat.Prime 3132529063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (83, 1), (483863, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 (.cons p483863 .nil))))) (by decide +kernel)
private theorem p12530116253 : Nat.Prime 12530116253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3132529063, 1)]) (.cons p2 (.cons p3132529063 .nil)) (by decide +kernel)
private theorem row27983 : Covered 27983 27984 :=
  one (certified_pair (j:=27983) (d:=411) p12530115431 p12530116253 (by decide +kernel))
private theorem p761671 : Nat.Prime 761671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p12531011293 : Nat.Prime 12531011293 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (457, 1), (761671, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p761671 .nil)))) (by decide +kernel)
private theorem p12531011431 : Nat.Prime 12531011431 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1619, 1), (36857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1619 (.cons p36857 .nil)))))) (by decide +kernel)
private theorem row27984 : Covered 27984 27985 :=
  one (certified_pair (j:=27984) (d:=69) p12531011293 p12531011431 (by decide +kernel))
private theorem p142993 : Nat.Prime 142993 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p12531906521 : Nat.Prime 12531906521 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (313, 1), (142993, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p313 (.cons p142993 .nil))))) (by decide +kernel)
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p12107 : Nat.Prime 12107 :=
  certified_prime (a:=2) (f:=[(2, 1), (6053, 1)]) (.cons p2 (.cons p6053 .nil)) (by decide +kernel)
private theorem p368585509 : Nat.Prime 368585509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (59, 1), (12107, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p59 (.cons p12107 .nil))))) (by decide +kernel)
private theorem p12531907307 : Nat.Prime 12531907307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (368585509, 1)]) (.cons p2 (.cons p17 (.cons p368585509 .nil))) (by decide +kernel)
private theorem row27985 : Covered 27985 27986 :=
  one (certified_pair (j:=27985) (d:=393) p12531906521 p12531907307 (by decide +kernel))
private theorem p21187 : Nat.Prime 21187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 .nil)))) (by decide +kernel)
private theorem p127123 : Nat.Prime 127123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (21187, 1)]) (.cons p2 (.cons p3 (.cons p21187 .nil))) (by decide +kernel)
private theorem p127885739 : Nat.Prime 127885739 :=
  certified_prime (a:=2) (f:=[(2, 1), (503, 1), (127123, 1)]) (.cons p2 (.cons p503 (.cons p127123 .nil))) (by decide +kernel)
private theorem p12532802423 : Nat.Prime 12532802423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (127885739, 1)]) (.cons p2 (.cons p7 (.cons p127885739 .nil))) (by decide +kernel)
private theorem p1541171 : Nat.Prime 1541171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (229, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p673 .nil)))) (by decide +kernel)
private theorem p12532802573 : Nat.Prime 12532802573 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (107, 1), (1541171, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p1541171 .nil)))) (by decide +kernel)
private theorem row27986 : Covered 27986 27987 :=
  one (certified_pair (j:=27986) (d:=75) p12532802423 p12532802573 (by decide +kernel))
private theorem p12533698081 : Nat.Prime 12533698081 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 5), (3, 3), (5, 1), (19, 1), (311, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p311 (.cons p491 .nil)))))) (by decide +kernel)
private theorem p1167011 : Nat.Prime 1167011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (47, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p47 (.cons p191 .nil))))) (by decide +kernel)
private theorem p2088949691 : Nat.Prime 2088949691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (179, 1), (1167011, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p1167011 .nil)))) (by decide +kernel)
private theorem p12533698147 : Nat.Prime 12533698147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2088949691, 1)]) (.cons p2 (.cons p3 (.cons p2088949691 .nil))) (by decide +kernel)
private theorem row27987 : Covered 27987 27988 :=
  one (certified_pair (j:=27987) (d:=33) p12533698081 p12533698147 (by decide +kernel))
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p12842821 : Nat.Prime 12842821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (17, 1), (1399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1399 .nil))))) (by decide +kernel)
private theorem p12534593297 : Nat.Prime 12534593297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (61, 1), (12842821, 1)]) (.cons p2 (.cons p61 (.cons p12842821 .nil))) (by decide +kernel)
private theorem p4243 : Nat.Prime 4243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p19183 : Nat.Prime 19183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p139 .nil)))) (by decide +kernel)
private theorem p12534594227 : Nat.Prime 12534594227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (4243, 1), (19183, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p4243 (.cons p19183 .nil))))) (by decide +kernel)
private theorem row27988 : Covered 27988 27989 :=
  one (certified_pair (j:=27988) (d:=465) p12534593297 p12534594227 (by decide +kernel))
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6542531 : Nat.Prime 6542531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (229, 1), (2857, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p2857 .nil)))) (by decide +kernel)
private theorem p12535489397 : Nat.Prime 12535489397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (479, 1), (6542531, 1)]) (.cons p2 (.cons p479 (.cons p6542531 .nil))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p12535489487 : Nat.Prime 12535489487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 2), (23, 1), (41, 1), (67, 1), (587, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p41 (.cons p67 (.cons p587 .nil)))))) (by decide +kernel)
private theorem row27989 : Covered 27989 27990 :=
  one (certified_pair (j:=27989) (d:=45) p12535489397 p12535489487 (by decide +kernel))
private theorem p9923 : Nat.Prime 9923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (41, 1)]) (.cons p2 (.cons p11 (.cons p41 .nil))) (by decide +kernel)
private theorem p198461 : Nat.Prime 198461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (9923, 1)]) (.cons p2 (.cons p5 (.cons p9923 .nil))) (by decide +kernel)
private theorem p12536384449 : Nat.Prime 12536384449 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 6), (3, 1), (7, 1), (47, 1), (198461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p198461 .nil))))) (by decide +kernel)
private theorem p12536385859 : Nat.Prime 12536385859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (47, 1), (787, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 (.cons p787 (.cons p991 .nil)))))) (by decide +kernel)
private theorem row27990 : Covered 27990 27991 :=
  one (certified_pair (j:=27990) (d:=705) p12536384449 p12536385859 (by decide +kernel))
private theorem p410789 : Nat.Prime 410789 :=
  certified_prime (a:=12) (f:=[(2, 2), (7, 1), (17, 1), (863, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p863 .nil)))) (by decide +kernel)
private theorem p57510461 : Nat.Prime 57510461 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (410789, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p410789 .nil)))) (by decide +kernel)
private theorem p12537280499 : Nat.Prime 12537280499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (109, 1), (57510461, 1)]) (.cons p2 (.cons p109 (.cons p57510461 .nil))) (by decide +kernel)
private theorem p6934337 : Nat.Prime 6934337 :=
  certified_prime (a:=3) (f:=[(2, 6), (97, 1), (1117, 1)]) (.cons p2 (.cons p97 (.cons p1117 .nil))) (by decide +kernel)
private theorem p12537281297 : Nat.Prime 12537281297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (113, 1), (6934337, 1)]) (.cons p2 (.cons p113 (.cons p6934337 .nil))) (by decide +kernel)
private theorem row27991 : Covered 27991 27992 :=
  one (certified_pair (j:=27991) (d:=399) p12537280499 p12537281297 (by decide +kernel))
private theorem p31345441 : Nat.Prime 31345441 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (19, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p491 .nil)))))) (by decide +kernel)
private theorem p12538176401 : Nat.Prime 12538176401 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 2), (31345441, 1)]) (.cons p2 (.cons p5 (.cons p31345441 .nil))) (by decide +kernel)
private theorem p4093 : Nat.Prime 4093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1531661 : Nat.Prime 1531661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 (.cons p137 .nil))))) (by decide +kernel)
private theorem p12538176947 : Nat.Prime 12538176947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4093, 1), (1531661, 1)]) (.cons p2 (.cons p4093 (.cons p1531661 .nil))) (by decide +kernel)
private theorem row27992 : Covered 27992 27993 :=
  one (certified_pair (j:=27992) (d:=273) p12538176401 p12538176947 (by decide +kernel))
private theorem p65677 : Nat.Prime 65677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p421 .nil)))) (by decide +kernel)
private theorem p656771 : Nat.Prime 656771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (65677, 1)]) (.cons p2 (.cons p5 (.cons p65677 .nil))) (by decide +kernel)
private theorem p12539071933 : Nat.Prime 12539071933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (43, 1), (656771, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 (.cons p656771 .nil))))) (by decide +kernel)
private theorem p37997191 : Nat.Prime 37997191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (5483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p5483 .nil)))))) (by decide +kernel)
private theorem p12539073031 : Nat.Prime 12539073031 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (37997191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37997191 .nil))))) (by decide +kernel)
private theorem row27993 : Covered 27993 27994 :=
  one (certified_pair (j:=27993) (d:=549) p12539071933 p12539073031 (by decide +kernel))
private theorem p1516687 : Nat.Prime 1516687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (113, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p118301587 : Nat.Prime 118301587 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (13, 1), (1516687, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1516687 .nil)))) (by decide +kernel)
private theorem p12539968223 : Nat.Prime 12539968223 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (53, 1), (118301587, 1)]) (.cons p2 (.cons p53 (.cons p118301587 .nil))) (by decide +kernel)
private theorem p47093 : Nat.Prime 47093 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (193, 1)]) (.cons p2 (.cons p61 (.cons p193 .nil))) (by decide +kernel)
private theorem p282559 : Nat.Prime 282559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47093, 1)]) (.cons p2 (.cons p3 (.cons p47093 .nil))) (by decide +kernel)
private theorem p12539968421 : Nat.Prime 12539968421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (317, 1), (282559, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p317 (.cons p282559 .nil))))) (by decide +kernel)
private theorem row27994 : Covered 27994 27995 :=
  one (certified_pair (j:=27994) (d:=99) p12539968223 p12539968421 (by decide +kernel))
private theorem p9857 : Nat.Prime 9857 :=
  certified_prime (a:=5) (f:=[(2, 7), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p73769789 : Nat.Prime 73769789 :=
  certified_prime (a:=2) (f:=[(2, 2), (1871, 1), (9857, 1)]) (.cons p2 (.cons p1871 (.cons p9857 .nil))) (by decide +kernel)
private theorem p12540864131 : Nat.Prime 12540864131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (73769789, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p73769789 .nil)))) (by decide +kernel)
private theorem p48987751 : Nat.Prime 48987751 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 3), (7, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p12540864257 : Nat.Prime 12540864257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (48987751, 1)]) (.cons p2 (.cons p48987751 .nil)) (by decide +kernel)
private theorem row27995 : Covered 27995 27996 :=
  one (certified_pair (j:=27995) (d:=63) p12540864131 p12540864257 (by decide +kernel))
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p32660833 : Nat.Prime 32660833 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (83, 1), (4099, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p4099 .nil)))) (by decide +kernel)
private theorem p12541759873 : Nat.Prime 12541759873 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 7), (3, 1), (32660833, 1)]) (.cons p2 (.cons p3 (.cons p32660833 .nil))) (by decide +kernel)
private theorem p68161 : Nat.Prime 68161 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p12541760323 : Nat.Prime 12541760323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (337, 1), (68161, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p337 (.cons p68161 .nil)))))) (by decide +kernel)
private theorem row27996 : Covered 27996 27997 :=
  one (certified_pair (j:=27996) (d:=225) p12541759873 p12541760323 (by decide +kernel))
private theorem p7694881 : Nat.Prime 7694881 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (17, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p12542656031 : Nat.Prime 12542656031 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (163, 1), (7694881, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p7694881 .nil)))) (by decide +kernel)
private theorem p13999 : Nat.Prime 13999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p2333 .nil))) (by decide +kernel)
private theorem p55997 : Nat.Prime 55997 :=
  certified_prime (a:=2) (f:=[(2, 2), (13999, 1)]) (.cons p2 (.cons p13999 .nil)) (by decide +kernel)
private theorem p12542656037 : Nat.Prime 12542656037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (55997, 2)]) (.cons p2 (.cons p55997 .nil)) (by decide +kernel)
private theorem row27997 : Covered 27997 27998 :=
  one (certified_pair (j:=27997) (d:=3) p12542656031 p12542656037 (by decide +kernel))
private theorem p12543551861 : Nat.Prime 12543551861 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (23, 1), (421, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p23 (.cons p421 (.cons p487 .nil))))))) (by decide +kernel)
private theorem p29789 : Nat.Prime 29789 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (677, 1)]) (.cons p2 (.cons p11 (.cons p677 .nil))) (by decide +kernel)
private theorem p570161461 : Nat.Prime 570161461 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (29, 1), (29789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 (.cons p29789 .nil)))))) (by decide +kernel)
private theorem p12543552143 : Nat.Prime 12543552143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (570161461, 1)]) (.cons p2 (.cons p11 (.cons p570161461 .nil))) (by decide +kernel)
private theorem row27998 : Covered 27998 27999 :=
  one (certified_pair (j:=27998) (d:=141) p12543551861 p12543552143 (by decide +kernel))
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p139382753 : Nat.Prime 139382753 :=
  certified_prime (a:=3) (f:=[(2, 5), (1867, 1), (2333, 1)]) (.cons p2 (.cons p1867 (.cons p2333 .nil))) (by decide +kernel)
private theorem p12544447771 : Nat.Prime 12544447771 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (139382753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139382753 .nil)))) (by decide +kernel)
private theorem p33637 : Nat.Prime 33637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2803, 1)]) (.cons p2 (.cons p3 (.cons p2803 .nil))) (by decide +kernel)
private theorem p12544448233 : Nat.Prime 12544448233 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (41, 1), (379, 1), (33637, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p379 (.cons p33637 .nil))))) (by decide +kernel)
private theorem row27999 : Covered 27999 28000 :=
  one (certified_pair (j:=27999) (d:=231) p12544447771 p12544448233 (by decide +kernel))
private theorem p77471 : Nat.Prime 77471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (61, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p127 .nil)))) (by decide +kernel)
private theorem p12545343857 : Nat.Prime 12545343857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (29, 1), (349, 1), (77471, 1)]) (.cons p2 (.cons p29 (.cons p349 (.cons p77471 .nil)))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p179219203 : Nat.Prime 179219203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (1291, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1291 (.cons p1361 .nil))))) (by decide +kernel)
private theorem p12545344211 : Nat.Prime 12545344211 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (179219203, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p179219203 .nil)))) (by decide +kernel)
private theorem row28000 : Covered 28000 28001 :=
  one (certified_pair (j:=28000) (d:=177) p12545343857 p12545344211 (by decide +kernel))
private theorem p143261 : Nat.Prime 143261 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (13, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p859567 : Nat.Prime 859567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (143261, 1)]) (.cons p2 (.cons p3 (.cons p143261 .nil))) (by decide +kernel)
private theorem p12546239933 : Nat.Prime 12546239933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (89, 1), (859567, 1)]) (.cons p2 (.cons p41 (.cons p89 (.cons p859567 .nil)))) (by decide +kernel)
private theorem p37057 : Nat.Prime 37057 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p169283 : Nat.Prime 169283 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (1597, 1)]) (.cons p2 (.cons p53 (.cons p1597 .nil))) (by decide +kernel)
private theorem p12546240263 : Nat.Prime 12546240263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37057, 1), (169283, 1)]) (.cons p2 (.cons p37057 (.cons p169283 .nil))) (by decide +kernel)
private theorem row28001 : Covered 28001 28002 :=
  one (certified_pair (j:=28001) (d:=165) p12546239933 p12546240263 (by decide +kernel))
private theorem p41969 : Nat.Prime 41969 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (61, 1)]) (.cons p2 (.cons p43 (.cons p61 .nil))) (by decide +kernel)
private theorem p12547136179 : Nat.Prime 12547136179 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 2), (17, 1), (977, 1), (41969, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p977 (.cons p41969 .nil))))) (by decide +kernel)
private theorem p261398671 : Nat.Prime 261398671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (359, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p359 (.cons p1867 .nil)))))) (by decide +kernel)
private theorem p12547136209 : Nat.Prime 12547136209 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 1), (261398671, 1)]) (.cons p2 (.cons p3 (.cons p261398671 .nil))) (by decide +kernel)
private theorem row28002 : Covered 28002 28003 :=
  one (certified_pair (j:=28002) (d:=15) p12547136179 p12547136209 (by decide +kernel))
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p550111 : Nat.Prime 550111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1667 .nil))))) (by decide +kernel)
private theorem p12548031911 : Nat.Prime 12548031911 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (2281, 1), (550111, 1)]) (.cons p2 (.cons p5 (.cons p2281 (.cons p550111 .nil)))) (by decide +kernel)
private theorem p7309 : Nat.Prime 7309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3137008183 : Nat.Prime 3137008183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (929, 1), (7309, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p929 (.cons p7309 .nil)))))) (by decide +kernel)
private theorem p12548032733 : Nat.Prime 12548032733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3137008183, 1)]) (.cons p2 (.cons p3137008183 .nil)) (by decide +kernel)
private theorem row28003 : Covered 28003 28004 :=
  one (certified_pair (j:=28003) (d:=411) p12548031911 p12548032733 (by decide +kernel))
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p12548928167 : Nat.Prime 12548928167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (127, 1), (2917, 1), (16937, 1)]) (.cons p2 (.cons p127 (.cons p2917 (.cons p16937 .nil)))) (by decide +kernel)
private theorem p172603 : Nat.Prime 172603 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p223 .nil)))) (by decide +kernel)
private theorem p44186369 : Nat.Prime 44186369 :=
  certified_prime (a:=3) (f:=[(2, 8), (172603, 1)]) (.cons p2 (.cons p172603 .nil)) (by decide +kernel)
private theorem p12548928797 : Nat.Prime 12548928797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (71, 1), (44186369, 1)]) (.cons p2 (.cons p71 (.cons p44186369 .nil))) (by decide +kernel)
private theorem row28004 : Covered 28004 28005 :=
  one (certified_pair (j:=28004) (d:=315) p12548928167 p12548928797 (by decide +kernel))
private theorem p522909349 : Nat.Prime 522909349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (359, 1), (9337, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p359 (.cons p9337 .nil))))) (by decide +kernel)
private theorem p12549824377 : Nat.Prime 12549824377 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (522909349, 1)]) (.cons p2 (.cons p3 (.cons p522909349 .nil))) (by decide +kernel)
private theorem p6947 : Nat.Prime 6947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p23 (.cons p151 .nil))) (by decide +kernel)
private theorem p60217 : Nat.Prime 60217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p193 .nil)))) (by decide +kernel)
private theorem p12549824971 : Nat.Prime 12549824971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (6947, 1), (60217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6947 (.cons p60217 .nil))))) (by decide +kernel)
private theorem row28005 : Covered 28005 28006 :=
  one (certified_pair (j:=28005) (d:=297) p12549824377 p12549824971 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p784420051 : Nat.Prime 784420051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (1867, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1867 (.cons p2801 .nil))))) (by decide +kernel)
private theorem p12550720817 : Nat.Prime 12550720817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (784420051, 1)]) (.cons p2 (.cons p784420051 .nil)) (by decide +kernel)
private theorem p20051 : Nat.Prime 20051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (401, 1)]) (.cons p2 (.cons p5 (.cons p401 .nil))) (by decide +kernel)
private theorem p160409 : Nat.Prime 160409 :=
  certified_prime (a:=3) (f:=[(2, 3), (20051, 1)]) (.cons p2 (.cons p20051 .nil)) (by decide +kernel)
private theorem p12550720979 : Nat.Prime 12550720979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (71, 1), (160409, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p71 (.cons p160409 .nil))))) (by decide +kernel)
private theorem row28006 : Covered 28006 28007 :=
  one (certified_pair (j:=28006) (d:=81) p12550720817 p12550720979 (by decide +kernel))
private theorem p267511 : Nat.Prime 267511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p241 .nil))))) (by decide +kernel)
private theorem p272861221 : Nat.Prime 272861221 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (267511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p267511 .nil))))) (by decide +kernel)
private theorem p12551616167 : Nat.Prime 12551616167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (272861221, 1)]) (.cons p2 (.cons p23 (.cons p272861221 .nil))) (by decide +kernel)
private theorem p221447 : Nat.Prime 221447 :=
  certified_prime (a:=5) (f:=[(2, 1), (263, 1), (421, 1)]) (.cons p2 (.cons p263 (.cons p421 .nil))) (by decide +kernel)
private theorem p5757623 : Nat.Prime 5757623 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (221447, 1)]) (.cons p2 (.cons p13 (.cons p221447 .nil))) (by decide +kernel)
private theorem p12551618141 : Nat.Prime 12551618141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (109, 1), (5757623, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p5757623 .nil)))) (by decide +kernel)
private theorem row28007 : Covered 28007 28008 :=
  one (certified_pair (j:=28007) (d:=987) p12551616167 p12551618141 (by decide +kernel))
private theorem p1851403 : Nat.Prime 1851403 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p2593 .nil))))) (by decide +kernel)
private theorem p12552512341 : Nat.Prime 12552512341 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (113, 1), (1851403, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p1851403 .nil))))) (by decide +kernel)
private theorem p8537 : Nat.Prime 8537 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p97 .nil))) (by decide +kernel)
private theorem p12552514543 : Nat.Prime 12552514543 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (73, 1), (373, 1), (8537, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p373 (.cons p8537 .nil))))) (by decide +kernel)
private theorem row28008 : Covered 28008 28009 :=
  one (certified_pair (j:=28008) (d:=1101) p12552512341 p12552514543 (by decide +kernel))
private theorem p86209 : Nat.Prime 86209 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p449 .nil))) (by decide +kernel)
private theorem p6276704873 : Nat.Prime 6276704873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (479, 1), (86209, 1)]) (.cons p2 (.cons p19 (.cons p479 (.cons p86209 .nil)))) (by decide +kernel)
private theorem p12553409747 : Nat.Prime 12553409747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6276704873, 1)]) (.cons p2 (.cons p6276704873 .nil)) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12553409777 : Nat.Prime 12553409777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (457, 1), (673, 1), (2551, 1)]) (.cons p2 (.cons p457 (.cons p673 (.cons p2551 .nil)))) (by decide +kernel)
private theorem row28009 : Covered 28009 28010 :=
  one (certified_pair (j:=28009) (d:=15) p12553409747 p12553409777 (by decide +kernel))
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p12554305721 : Nat.Prime 12554305721 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (37, 1), (107, 1), (7207, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p107 (.cons p7207 .nil)))))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p12554306507 : Nat.Prime 12554306507 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1), (1423, 1), (1951, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p1423 (.cons p1951 .nil)))))) (by decide +kernel)
private theorem row28010 : Covered 28010 28011 :=
  one (certified_pair (j:=28010) (d:=393) p12554305721 p12554306507 (by decide +kernel))
private theorem p12555201427 : Nat.Prime 12555201427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (409, 1), (1063, 1), (4813, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p1063 (.cons p4813 .nil))))) (by decide +kernel)
private theorem p11372467 : Nat.Prime 11372467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (9337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p9337 .nil))))) (by decide +kernel)
private theorem p12555203569 : Nat.Prime 12555203569 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (23, 1), (11372467, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p11372467 .nil)))) (by decide +kernel)
private theorem row28011 : Covered 28011 28012 :=
  one (certified_pair (j:=28011) (d:=1071) p12555201427 p12555203569 (by decide +kernel))
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p277691 : Nat.Prime 277691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (3967, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3967 .nil)))) (by decide +kernel)
private theorem p555383 : Nat.Prime 555383 :=
  certified_prime (a:=5) (f:=[(2, 1), (277691, 1)]) (.cons p2 (.cons p277691 .nil)) (by decide +kernel)
private theorem p3139024717 : Nat.Prime 3139024717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (157, 1), (555383, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p555383 .nil)))) (by decide +kernel)
private theorem p12556098869 : Nat.Prime 12556098869 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3139024717, 1)]) (.cons p2 (.cons p3139024717 .nil)) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p12556098959 : Nat.Prime 12556098959 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (13, 1), (23, 1), (191, 1), (211, 1), (521, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p191 (.cons p211 (.cons p521 .nil)))))) (by decide +kernel)
private theorem row28012 : Covered 28012 28013 :=
  one (certified_pair (j:=28012) (d:=45) p12556098869 p12556098959 (by decide +kernel))
private theorem p89692817 : Nat.Prime 89692817 :=
  certified_prime (a:=5) (f:=[(2, 4), (17, 1), (419, 1), (787, 1)]) (.cons p2 (.cons p17 (.cons p419 (.cons p787 .nil)))) (by decide +kernel)
private theorem p12556994381 : Nat.Prime 12556994381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (89692817, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89692817 .nil)))) (by decide +kernel)
private theorem p8861 : Nat.Prime 8861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p443 .nil))) (by decide +kernel)
private theorem p5334323 : Nat.Prime 5334323 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (8861, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p8861 .nil)))) (by decide +kernel)
private theorem p12556996343 : Nat.Prime 12556996343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (107, 1), (5334323, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p5334323 .nil)))) (by decide +kernel)
private theorem row28013 : Covered 28013 28014 :=
  one (certified_pair (j:=28013) (d:=981) p12556994381 p12556996343 (by decide +kernel))
private theorem p557831 : Nat.Prime 557831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p613 .nil))))) (by decide +kernel)
private theorem p12557891473 : Nat.Prime 12557891473 :=
  certified_prime_with_fuel (fuel:=34) (a:=20) (f:=[(2, 4), (3, 1), (7, 1), (67, 1), (557831, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p557831 .nil))))) (by decide +kernel)
private theorem p15991 : Nat.Prime 15991 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p12557892211 : Nat.Prime 12557892211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (15991, 1), (26177, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15991 (.cons p26177 .nil))))) (by decide +kernel)
private theorem row28014 : Covered 28014 28015 :=
  one (certified_pair (j:=28014) (d:=369) p12557891473 p12557892211 (by decide +kernel))
private theorem p156984853 : Nat.Prime 156984853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (109, 1), (257, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p257 (.cons p467 .nil))))) (by decide +kernel)
private theorem p627939413 : Nat.Prime 627939413 :=
  certified_prime (a:=2) (f:=[(2, 2), (156984853, 1)]) (.cons p2 (.cons p156984853 .nil)) (by decide +kernel)
private theorem p12558788261 : Nat.Prime 12558788261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (627939413, 1)]) (.cons p2 (.cons p5 (.cons p627939413 .nil))) (by decide +kernel)
private theorem p3090253 : Nat.Prime 3090253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (41, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p571 .nil))))) (by decide +kernel)
private theorem p49444049 : Nat.Prime 49444049 :=
  certified_prime (a:=3) (f:=[(2, 4), (3090253, 1)]) (.cons p2 (.cons p3090253 .nil)) (by decide +kernel)
private theorem p12558788447 : Nat.Prime 12558788447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (127, 1), (49444049, 1)]) (.cons p2 (.cons p127 (.cons p49444049 .nil))) (by decide +kernel)
private theorem row28015 : Covered 28015 28016 :=
  one (certified_pair (j:=28015) (d:=93) p12558788261 p12558788447 (by decide +kernel))
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p146042843 : Nat.Prime 146042843 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2011, 1), (3301, 1)]) (.cons p2 (.cons p11 (.cons p2011 (.cons p3301 .nil)))) (by decide +kernel)
private theorem p12559684499 : Nat.Prime 12559684499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (146042843, 1)]) (.cons p2 (.cons p43 (.cons p146042843 .nil))) (by decide +kernel)
private theorem p28867 : Nat.Prime 28867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p283 .nil)))) (by decide +kernel)
private theorem p12559685297 : Nat.Prime 12559685297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (71, 1), (383, 1), (28867, 1)]) (.cons p2 (.cons p71 (.cons p383 (.cons p28867 .nil)))) (by decide +kernel)
private theorem row28016 : Covered 28016 28017 :=
  one (certified_pair (j:=28016) (d:=399) p12559684499 p12559685297 (by decide +kernel))
private theorem p12560580751 : Nat.Prime 12560580751 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (73, 1), (383, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p383 (.cons p599 .nil)))))) (by decide +kernel)
private theorem p1336801 : Nat.Prime 1336801 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 2), (557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p557 .nil)))) (by decide +kernel)
private theorem p12560582197 : Nat.Prime 12560582197 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 4), (29, 1), (1336801, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1336801 .nil)))) (by decide +kernel)
private theorem row28017 : Covered 28017 28018 :=
  one (certified_pair (j:=28017) (d:=723) p12560580751 p12560582197 (by decide +kernel))
private theorem p12561477827 : Nat.Prime 12561477827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (233, 1), (647, 1), (683, 1)]) (.cons p2 (.cons p61 (.cons p233 (.cons p647 (.cons p683 .nil))))) (by decide +kernel)
private theorem p12561478337 : Nat.Prime 12561478337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (11, 1), (23, 1), (751, 1), (1033, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p751 (.cons p1033 .nil))))) (by decide +kernel)
private theorem row28018 : Covered 28018 28019 :=
  one (certified_pair (j:=28018) (d:=255) p12561477827 p12561478337 (by decide +kernel))
private theorem p12562374371 : Nat.Prime 12562374371 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (23, 1), (229, 1), (2621, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p23 (.cons p229 (.cons p2621 .nil))))))) (by decide +kernel)
private theorem p15671 : Nat.Prime 15671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1567, 1)]) (.cons p2 (.cons p5 (.cons p1567 .nil))) (by decide +kernel)
private theorem p12562375073 : Nat.Prime 12562375073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (13, 1), (41, 1), (47, 1), (15671, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p47 (.cons p15671 .nil))))) (by decide +kernel)
private theorem row28019 : Covered 28019 28020 :=
  one (certified_pair (j:=28019) (d:=351) p12562374371 p12562375073 (by decide +kernel))
private theorem p21193 : Nat.Prime 21193 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p211931 : Nat.Prime 211931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (21193, 1)]) (.cons p2 (.cons p5 (.cons p21193 .nil))) (by decide +kernel)
private theorem p8053379 : Nat.Prime 8053379 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (211931, 1)]) (.cons p2 (.cons p19 (.cons p211931 .nil))) (by decide +kernel)
private theorem p12563271241 : Nat.Prime 12563271241 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (8053379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p8053379 .nil))))) (by decide +kernel)
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p12563271547 : Nat.Prime 12563271547 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (127, 1), (601, 1), (3919, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p601 (.cons p3919 .nil)))))) (by decide +kernel)
private theorem row28020 : Covered 28020 28021 :=
  one (certified_pair (j:=28020) (d:=153) p12563271241 p12563271547 (by decide +kernel))
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p22549 : Nat.Prime 22549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p1879 .nil))) (by decide +kernel)
private theorem p12564167507 : Nat.Prime 12564167507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (31, 1), (43, 1), (22549, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 (.cons p43 (.cons p22549 .nil)))))) (by decide +kernel)
private theorem p15877 : Nat.Prime 15877 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8243 : Nat.Prime 8243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p317 .nil))) (by decide +kernel)
private theorem p49459 : Nat.Prime 49459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8243, 1)]) (.cons p2 (.cons p3 (.cons p8243 .nil))) (by decide +kernel)
private theorem p12564168689 : Nat.Prime 12564168689 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (15877, 1), (49459, 1)]) (.cons p2 (.cons p15877 (.cons p49459 .nil))) (by decide +kernel)
private theorem row28021 : Covered 28021 28022 :=
  one (certified_pair (j:=28021) (d:=591) p12564167507 p12564168689 (by decide +kernel))
private theorem p8831 : Nat.Prime 8831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p883 .nil))) (by decide +kernel)
private theorem p12565064717 : Nat.Prime 12565064717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (227, 1), (1567, 1), (8831, 1)]) (.cons p2 (.cons p227 (.cons p1567 (.cons p8831 .nil)))) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p12565064951 : Nat.Prime 12565064951 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 2), (37, 1), (2389, 1), (2843, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p2389 (.cons p2843 .nil))))) (by decide +kernel)
private theorem row28022 : Covered 28022 28023 :=
  one (certified_pair (j:=28022) (d:=117) p12565064717 p12565064951 (by decide +kernel))
private theorem p12565961563 : Nat.Prime 12565961563 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (19, 1), (181, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p181 (.cons p719 .nil))))))) (by decide +kernel)
private theorem p103577 : Nat.Prime 103577 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (107, 1)]) (.cons p2 (.cons p11 (.cons p107 .nil))) (by decide +kernel)
private theorem p12565961641 : Nat.Prime 12565961641 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (337, 1), (103577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 (.cons p103577 .nil))))) (by decide +kernel)
private theorem row28023 : Covered 28023 28024 :=
  one (certified_pair (j:=28023) (d:=39) p12565961563 p12565961641 (by decide +kernel))
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p1440823 : Nat.Prime 1440823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (5857, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p5857 .nil)))) (by decide +kernel)
private theorem p12566858207 : Nat.Prime 12566858207 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (89, 1), (1440823, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p1440823 .nil)))) (by decide +kernel)
private theorem p7351 : Nat.Prime 7351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p19274323 : Nat.Prime 19274323 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (19, 1), (23, 1), (7351, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p7351 .nil))))) (by decide +kernel)
private theorem p12566858597 : Nat.Prime 12566858597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (163, 1), (19274323, 1)]) (.cons p2 (.cons p163 (.cons p19274323 .nil))) (by decide +kernel)
private theorem row28024 : Covered 28024 28025 :=
  one (certified_pair (j:=28024) (d:=195) p12566858207 p12566858597 (by decide +kernel))
private theorem p12567755159 : Nat.Prime 12567755159 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (397, 1), (1171, 1), (1931, 1)]) (.cons p2 (.cons p7 (.cons p397 (.cons p1171 (.cons p1931 .nil))))) (by decide +kernel)
private theorem p98993 : Nat.Prime 98993 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (269, 1)]) (.cons p2 (.cons p23 (.cons p269 .nil))) (by decide +kernel)
private theorem p12567755309 : Nat.Prime 12567755309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (1867, 1), (98993, 1)]) (.cons p2 (.cons p17 (.cons p1867 (.cons p98993 .nil)))) (by decide +kernel)
private theorem row28025 : Covered 28025 28026 :=
  one (certified_pair (j:=28025) (d:=75) p12567755159 p12567755309 (by decide +kernel))
private theorem p43177 : Nat.Prime 43177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 .nil)))) (by decide +kernel)
private theorem p12568651993 : Nat.Prime 12568651993 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 3), (3, 2), (13, 1), (311, 1), (43177, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p311 (.cons p43177 .nil))))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p548227 : Nat.Prime 548227 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p229 .nil))))) (by decide +kernel)
private theorem p12568652203 : Nat.Prime 12568652203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (3821, 1), (548227, 1)]) (.cons p2 (.cons p3 (.cons p3821 (.cons p548227 .nil)))) (by decide +kernel)
private theorem row28026 : Covered 28026 28027 :=
  one (certified_pair (j:=28026) (d:=105) p12568651993 p12568652203 (by decide +kernel))
private theorem p314238721 : Nat.Prime 314238721 :=
  certified_prime (a:=14) (f:=[(2, 8), (3, 1), (5, 1), (19, 1), (59, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p59 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p12569548841 : Nat.Prime 12569548841 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (314238721, 1)]) (.cons p2 (.cons p5 (.cons p314238721 .nil))) (by decide +kernel)
private theorem p12569549147 : Nat.Prime 12569549147 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (197, 1), (409, 1), (1013, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p197 (.cons p409 (.cons p1013 .nil)))))) (by decide +kernel)
private theorem row28027 : Covered 28027 28028 :=
  one (certified_pair (j:=28027) (d:=153) p12569548841 p12569549147 (by decide +kernel))
private theorem p8009 : Nat.Prime 8009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1257044587 : Nat.Prime 1257044587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (101, 1), (8009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p101 (.cons p8009 .nil)))))) (by decide +kernel)
private theorem p12570445871 : Nat.Prime 12570445871 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1257044587, 1)]) (.cons p2 (.cons p5 (.cons p1257044587 .nil))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p361469 : Nat.Prime 361469 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (3929, 1)]) (.cons p2 (.cons p23 (.cons p3929 .nil))) (by decide +kernel)
private theorem p448944499 : Nat.Prime 448944499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (23, 1), (361469, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p361469 .nil)))) (by decide +kernel)
private theorem p12570445973 : Nat.Prime 12570445973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (448944499, 1)]) (.cons p2 (.cons p7 (.cons p448944499 .nil))) (by decide +kernel)
private theorem row28028 : Covered 28028 28029 :=
  one (certified_pair (j:=28028) (d:=51) p12570445871 p12570445973 (by decide +kernel))
private theorem p12571342561 : Nat.Prime 12571342561 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 6), (5, 1), (7, 1), (89, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p76129 : Nat.Prime 76129 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1370323 : Nat.Prime 1370323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (76129, 1)]) (.cons p2 (.cons p3 (.cons p76129 .nil))) (by decide +kernel)
private theorem p12571343203 : Nat.Prime 12571343203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (139, 1), (1370323, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 (.cons p1370323 .nil))))) (by decide +kernel)
private theorem row28029 : Covered 28029 28030 :=
  one (certified_pair (j:=28029) (d:=321) p12571342561 p12571343203 (by decide +kernel))
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p16889 : Nat.Prime 16889 :=
  certified_prime (a:=3) (f:=[(2, 3), (2111, 1)]) (.cons p2 (.cons p2111 .nil)) (by decide +kernel)
private theorem p12572239157 : Nat.Prime 12572239157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (149, 1), (1249, 1), (16889, 1)]) (.cons p2 (.cons p149 (.cons p1249 (.cons p16889 .nil)))) (by decide +kernel)
private theorem p13815649 : Nat.Prime 13815649 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (7, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p89 .nil))))) (by decide +kernel)
private theorem p12572240591 : Nat.Prime 12572240591 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (13815649, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p13815649 .nil))))) (by decide +kernel)
private theorem row28030 : Covered 28030 28031 :=
  one (certified_pair (j:=28030) (d:=717) p12572239157 p12572240591 (by decide +kernel))
private theorem p6379 : Nat.Prime 6379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p45227111 : Nat.Prime 45227111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (709, 1), (6379, 1)]) (.cons p2 (.cons p5 (.cons p709 (.cons p6379 .nil)))) (by decide +kernel)
private theorem p12573136859 : Nat.Prime 12573136859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (139, 1), (45227111, 1)]) (.cons p2 (.cons p139 (.cons p45227111 .nil))) (by decide +kernel)
private theorem p1571642117 : Nat.Prime 1571642117 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (79, 1), (347, 1), (1303, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p347 (.cons p1303 .nil))))) (by decide +kernel)
private theorem p12573136937 : Nat.Prime 12573136937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1571642117, 1)]) (.cons p2 (.cons p1571642117 .nil)) (by decide +kernel)
private theorem row28031 : Covered 28031 28032 :=
  one (certified_pair (j:=28031) (d:=39) p12573136859 p12573136937 (by decide +kernel))
private theorem p115783 : Nat.Prime 115783 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (23, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p839 .nil)))) (by decide +kernel)
private theorem p83826893 : Nat.Prime 83826893 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (115783, 1)]) (.cons p2 (.cons p181 (.cons p115783 .nil))) (by decide +kernel)
private theorem p12574033951 : Nat.Prime 12574033951 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (83826893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83826893 .nil)))) (by decide +kernel)
private theorem p12574033957 : Nat.Prime 12574033957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (11, 2), (1699, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1699 .nil)))) (by decide +kernel)
private theorem row28032 : Covered 28032 28033 :=
  one (certified_pair (j:=28032) (d:=3) p12574033951 p12574033957 (by decide +kernel))
private theorem p49531 : Nat.Prime 49531 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p127 .nil))))) (by decide +kernel)
private theorem p6287465141 : Nat.Prime 6287465141 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (577, 1), (49531, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p577 (.cons p49531 .nil))))) (by decide +kernel)
private theorem p12574930283 : Nat.Prime 12574930283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6287465141, 1)]) (.cons p2 (.cons p6287465141 .nil)) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p26881 : Nat.Prime 26881 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p12574931801 : Nat.Prime 12574931801 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (2339, 1), (26881, 1)]) (.cons p2 (.cons p5 (.cons p2339 (.cons p26881 .nil)))) (by decide +kernel)
private theorem row28033 : Covered 28033 28034 :=
  one (certified_pair (j:=28033) (d:=759) p12574930283 p12574931801 (by decide +kernel))
private theorem p37879 : Nat.Prime 37879 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (59, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p107 .nil)))) (by decide +kernel)
private theorem p251516561 : Nat.Prime 251516561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (83, 1), (37879, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p37879 .nil)))) (by decide +kernel)
private theorem p12575828051 : Nat.Prime 12575828051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (251516561, 1)]) (.cons p2 (.cons p5 (.cons p251516561 .nil))) (by decide +kernel)
private theorem p12809 : Nat.Prime 12809 :=
  certified_prime (a:=3) (f:=[(2, 3), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p230563 : Nat.Prime 230563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (12809, 1)]) (.cons p2 (.cons p3 (.cons p12809 .nil))) (by decide +kernel)
private theorem p12575828273 : Nat.Prime 12575828273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (487, 1), (230563, 1)]) (.cons p2 (.cons p7 (.cons p487 (.cons p230563 .nil)))) (by decide +kernel)
private theorem row28034 : Covered 28034 28035 :=
  one (certified_pair (j:=28034) (d:=111) p12575828051 p12575828273 (by decide +kernel))
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p33808399 : Nat.Prime 33808399 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (13, 1), (149, 1), (2909, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p149 (.cons p2909 .nil))))) (by decide +kernel)
private theorem p12576724429 : Nat.Prime 12576724429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (33808399, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p33808399 .nil)))) (by decide +kernel)
private theorem p50543 : Nat.Prime 50543 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (683, 1)]) (.cons p2 (.cons p37 (.cons p683 .nil))) (by decide +kernel)
private theorem p1213033 : Nat.Prime 1213033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (50543, 1)]) (.cons p2 (.cons p3 (.cons p50543 .nil))) (by decide +kernel)
private theorem p232902337 : Nat.Prime 232902337 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (1213033, 1)]) (.cons p2 (.cons p3 (.cons p1213033 .nil))) (by decide +kernel)
private theorem p12576726199 : Nat.Prime 12576726199 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (232902337, 1)]) (.cons p2 (.cons p3 (.cons p232902337 .nil))) (by decide +kernel)
private theorem row28035 : Covered 28035 28036 :=
  one (certified_pair (j:=28035) (d:=885) p12576724429 p12576726199 (by decide +kernel))
private theorem p24977 : Nat.Prime 24977 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (223, 1)]) (.cons p2 (.cons p7 (.cons p223 .nil))) (by decide +kernel)
private theorem p3896413 : Nat.Prime 3896413 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (24977, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p24977 .nil)))) (by decide +kernel)
private theorem p23378479 : Nat.Prime 23378479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (3896413, 1)]) (.cons p2 (.cons p3 (.cons p3896413 .nil))) (by decide +kernel)
private theorem p12577621703 : Nat.Prime 12577621703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (269, 1), (23378479, 1)]) (.cons p2 (.cons p269 (.cons p23378479 .nil))) (by decide +kernel)
private theorem p12577623293 : Nat.Prime 12577623293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (1049, 1), (7951, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p1049 (.cons p7951 .nil))))) (by decide +kernel)
private theorem row28036 : Covered 28036 28037 :=
  one (certified_pair (j:=28036) (d:=795) p12577621703 p12577623293 (by decide +kernel))
private theorem p39307871 : Nat.Prime 39307871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (349, 1), (1609, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p349 (.cons p1609 .nil))))) (by decide +kernel)
private theorem p12578518721 : Nat.Prime 12578518721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (39307871, 1)]) (.cons p2 (.cons p5 (.cons p39307871 .nil))) (by decide +kernel)
private theorem p138799 : Nat.Prime 138799 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (11, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p701 .nil)))) (by decide +kernel)
private theorem p98269693 : Nat.Prime 98269693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (138799, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p138799 .nil)))) (by decide +kernel)
private theorem p6289260353 : Nat.Prime 6289260353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (98269693, 1)]) (.cons p2 (.cons p98269693 .nil)) (by decide +kernel)
private theorem p12578520707 : Nat.Prime 12578520707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6289260353, 1)]) (.cons p2 (.cons p6289260353 .nil)) (by decide +kernel)
private theorem row28037 : Covered 28037 28038 :=
  one (certified_pair (j:=28037) (d:=993) p12578518721 p12578520707 (by decide +kernel))
private theorem p1416601 : Nat.Prime 1416601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p787 .nil)))) (by decide +kernel)
private theorem p12579416881 : Nat.Prime 12579416881 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (37, 1), (1416601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p1416601 .nil))))) (by decide +kernel)
private theorem p39989 : Nat.Prime 39989 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (769, 1)]) (.cons p2 (.cons p13 (.cons p769 .nil))) (by decide +kernel)
private theorem p79979 : Nat.Prime 79979 :=
  certified_prime (a:=2) (f:=[(2, 1), (39989, 1)]) (.cons p2 (.cons p39989 .nil)) (by decide +kernel)
private theorem p2096569507 : Nat.Prime 2096569507 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (257, 1), (79979, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p257 (.cons p79979 .nil))))) (by decide +kernel)
private theorem p12579417043 : Nat.Prime 12579417043 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (2096569507, 1)]) (.cons p2 (.cons p3 (.cons p2096569507 .nil))) (by decide +kernel)
private theorem row28038 : Covered 28038 28039 :=
  one (certified_pair (j:=28038) (d:=81) p12579416881 p12579417043 (by decide +kernel))
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p121067 : Nat.Prime 121067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (5503, 1)]) (.cons p2 (.cons p11 (.cons p5503 .nil))) (by decide +kernel)
private theorem p6290157053 : Nat.Prime 6290157053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (419, 1), (121067, 1)]) (.cons p2 (.cons p31 (.cons p419 (.cons p121067 .nil)))) (by decide +kernel)
private theorem p12580314107 : Nat.Prime 12580314107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6290157053, 1)]) (.cons p2 (.cons p6290157053 .nil)) (by decide +kernel)
private theorem p188939 : Nat.Prime 188939 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (5557, 1)]) (.cons p2 (.cons p17 (.cons p5557 .nil))) (by decide +kernel)
private theorem p12580314377 : Nat.Prime 12580314377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (41, 1), (188939, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p41 (.cons p188939 .nil))))) (by decide +kernel)
private theorem row28039 : Covered 28039 28040 :=
  one (certified_pair (j:=28039) (d:=135) p12580314107 p12580314377 (by decide +kernel))
private theorem p54983 : Nat.Prime 54983 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (743, 1)]) (.cons p2 (.cons p37 (.cons p743 .nil))) (by decide +kernel)
private theorem p9347111 : Nat.Prime 9347111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (54983, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p54983 .nil)))) (by decide +kernel)
private theorem p12581211407 : Nat.Prime 12581211407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (673, 1), (9347111, 1)]) (.cons p2 (.cons p673 (.cons p9347111 .nil))) (by decide +kernel)
private theorem p5669 : Nat.Prime 5669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p109 .nil))) (by decide +kernel)
private theorem p22193 : Nat.Prime 22193 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (73, 1)]) (.cons p2 (.cons p19 (.cons p73 .nil))) (by decide +kernel)
private theorem p12581211701 : Nat.Prime 12581211701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (5669, 1), (22193, 1)]) (.cons p2 (.cons p5 (.cons p5669 (.cons p22193 .nil)))) (by decide +kernel)
private theorem row28040 : Covered 28040 28041 :=
  one (certified_pair (j:=28040) (d:=147) p12581211407 p12581211701 (by decide +kernel))
private theorem p1643431 : Nat.Prime 1643431 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p1889 .nil))))) (by decide +kernel)
private theorem p95318999 : Nat.Prime 95318999 :=
  certified_prime (a:=37) (f:=[(2, 1), (29, 1), (1643431, 1)]) (.cons p2 (.cons p29 (.cons p1643431 .nil))) (by decide +kernel)
private theorem p12582107869 : Nat.Prime 12582107869 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (95318999, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p95318999 .nil)))) (by decide +kernel)
private theorem p349503053 : Nat.Prime 349503053 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (919, 1), (3067, 1)]) (.cons p2 (.cons p31 (.cons p919 (.cons p3067 .nil)))) (by decide +kernel)
private theorem p699006107 : Nat.Prime 699006107 :=
  certified_prime (a:=2) (f:=[(2, 1), (349503053, 1)]) (.cons p2 (.cons p349503053 .nil)) (by decide +kernel)
private theorem p12582109927 : Nat.Prime 12582109927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (699006107, 1)]) (.cons p2 (.cons p3 (.cons p699006107 .nil))) (by decide +kernel)
private theorem row28041 : Covered 28041 28042 :=
  one (certified_pair (j:=28041) (d:=1029) p12582107869 p12582109927 (by decide +kernel))
private theorem p59119 : Nat.Prime 59119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p167 .nil)))) (by decide +kernel)
private theorem p12583006199 : Nat.Prime 12583006199 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (661, 1), (59119, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p661 (.cons p59119 .nil))))) (by decide +kernel)
private theorem p80489 : Nat.Prime 80489 :=
  certified_prime (a:=3) (f:=[(2, 3), (10061, 1)]) (.cons p2 (.cons p10061 .nil)) (by decide +kernel)
private theorem p12583006349 : Nat.Prime 12583006349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (17, 1), (19, 1), (80489, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19 (.cons p80489 .nil))))) (by decide +kernel)
private theorem row28042 : Covered 28042 28043 :=
  one (certified_pair (j:=28042) (d:=75) p12583006199 p12583006349 (by decide +kernel))
private theorem p91813 : Nat.Prime 91813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p918131 : Nat.Prime 918131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (91813, 1)]) (.cons p2 (.cons p5 (.cons p91813 .nil))) (by decide +kernel)
private theorem p12583903487 : Nat.Prime 12583903487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (89, 1), (918131, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p89 (.cons p918131 .nil))))) (by decide +kernel)
private theorem p218107 : Nat.Prime 218107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p577 .nil)))) (by decide +kernel)
private theorem p5234569 : Nat.Prime 5234569 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (218107, 1)]) (.cons p2 (.cons p3 (.cons p218107 .nil))) (by decide +kernel)
private theorem p12583903877 : Nat.Prime 12583903877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (601, 1), (5234569, 1)]) (.cons p2 (.cons p601 (.cons p5234569 .nil))) (by decide +kernel)
private theorem row28043 : Covered 28043 28044 :=
  one (certified_pair (j:=28043) (d:=195) p12583903487 p12583903877 (by decide +kernel))
private theorem p572609 : Nat.Prime 572609 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (389, 1)]) (.cons p2 (.cons p23 (.cons p389 .nil))) (by decide +kernel)
private theorem p12584800603 : Nat.Prime 12584800603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (37, 1), (572609, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p572609 .nil))))) (by decide +kernel)
private theorem p1942099 : Nat.Prime 1942099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (173, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p104873347 : Nat.Prime 104873347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (1942099, 1)]) (.cons p2 (.cons p3 (.cons p1942099 .nil))) (by decide +kernel)
private theorem p12584801641 : Nat.Prime 12584801641 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (104873347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p104873347 .nil)))) (by decide +kernel)
private theorem row28044 : Covered 28044 28045 :=
  one (certified_pair (j:=28044) (d:=519) p12584800603 p12584801641 (by decide +kernel))
private theorem p39023 : Nat.Prime 39023 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (179, 1)]) (.cons p2 (.cons p109 (.cons p179 .nil))) (by decide +kernel)
private theorem p12585697961 : Nat.Prime 12585697961 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (5, 1), (11, 1), (733, 1), (39023, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p733 (.cons p39023 .nil))))) (by decide +kernel)
private theorem p8887 : Nat.Prime 8887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p1481 .nil))) (by decide +kernel)
private theorem p13650433 : Nat.Prime 13650433 :=
  certified_prime (a:=7) (f:=[(2, 9), (3, 1), (8887, 1)]) (.cons p2 (.cons p3 (.cons p8887 .nil))) (by decide +kernel)
private theorem p12585699227 : Nat.Prime 12585699227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (461, 1), (13650433, 1)]) (.cons p2 (.cons p461 (.cons p13650433 .nil))) (by decide +kernel)
private theorem row28045 : Covered 28045 28046 :=
  one (certified_pair (j:=28045) (d:=633) p12585697961 p12585699227 (by decide +kernel))
private theorem p8761 : Nat.Prime 8761 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p718331 : Nat.Prime 718331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (2477, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p2477 .nil)))) (by decide +kernel)
private theorem p12586595783 : Nat.Prime 12586595783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (8761, 1), (718331, 1)]) (.cons p2 (.cons p8761 (.cons p718331 .nil))) (by decide +kernel)
private theorem p242049931 : Nat.Prime 242049931 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (23, 1), (37, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 (.cons p37 (.cons p499 .nil))))))) (by decide +kernel)
private theorem p12586596413 : Nat.Prime 12586596413 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (242049931, 1)]) (.cons p2 (.cons p13 (.cons p242049931 .nil))) (by decide +kernel)
private theorem row28046 : Covered 28046 28047 :=
  one (certified_pair (j:=28046) (d:=315) p12586595783 p12586596413 (by decide +kernel))
private theorem p34537 : Nat.Prime 34537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1439, 1)]) (.cons p2 (.cons p3 (.cons p1439 .nil))) (by decide +kernel)
private theorem p12587493169 : Nat.Prime 12587493169 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 2), (2531, 1), (34537, 1)]) (.cons p2 (.cons p3 (.cons p2531 (.cons p34537 .nil)))) (by decide +kernel)
private theorem p410551 : Nat.Prime 410551 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p28738571 : Nat.Prime 28738571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (410551, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p410551 .nil)))) (by decide +kernel)
private theorem p12587494099 : Nat.Prime 12587494099 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (28738571, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p28738571 .nil)))) (by decide +kernel)
private theorem row28047 : Covered 28047 28048 :=
  one (certified_pair (j:=28047) (d:=465) p12587493169 p12587494099 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p28871 : Nat.Prime 28871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2887, 1)]) (.cons p2 (.cons p5 (.cons p2887 .nil))) (by decide +kernel)
private theorem p12588391163 : Nat.Prime 12588391163 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (311, 1), (701, 1), (28871, 1)]) (.cons p2 (.cons p311 (.cons p701 (.cons p28871 .nil)))) (by decide +kernel)
private theorem p7877 : Nat.Prime 7877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p179 .nil))) (by decide +kernel)
private theorem p39953 : Nat.Prime 39953 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (227, 1)]) (.cons p2 (.cons p11 (.cons p227 .nil))) (by decide +kernel)
private theorem p12588391241 : Nat.Prime 12588391241 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (7877, 1), (39953, 1)]) (.cons p2 (.cons p5 (.cons p7877 (.cons p39953 .nil)))) (by decide +kernel)
private theorem row28048 : Covered 28048 28049 :=
  one (certified_pair (j:=28048) (d:=39) p12588391163 p12588391241 (by decide +kernel))
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p24007 : Nat.Prime 24007 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (4001, 1)]) (.cons p2 (.cons p3 (.cons p4001 .nil))) (by decide +kernel)
private theorem p720211 : Nat.Prime 720211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (24007, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24007 .nil)))) (by decide +kernel)
private theorem p136840091 : Nat.Prime 136840091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (720211, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p720211 .nil)))) (by decide +kernel)
private theorem p12589288373 : Nat.Prime 12589288373 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (136840091, 1)]) (.cons p2 (.cons p23 (.cons p136840091 .nil))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12589289231 : Nat.Prime 12589289231 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (19, 1), (631, 1), (2143, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p631 (.cons p2143 .nil)))))) (by decide +kernel)
private theorem row28049 : Covered 28049 28050 :=
  one (certified_pair (j:=28049) (d:=429) p12589288373 p12589289231 (by decide +kernel))
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p12590186377 : Nat.Prime 12590186377 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (43, 1), (3137, 1), (3889, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p3137 (.cons p3889 .nil))))) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p19984423 : Nat.Prime 19984423 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (29, 1), (43, 1), (2671, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 (.cons p2671 .nil))))) (by decide +kernel)
private theorem p12590186491 : Nat.Prime 12590186491 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (19984423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19984423 .nil))))) (by decide +kernel)
private theorem row28050 : Covered 28050 28051 :=
  one (certified_pair (j:=28050) (d:=57) p12590186377 p12590186491 (by decide +kernel))
private theorem p55439 : Nat.Prime 55439 :=
  certified_prime (a:=13) (f:=[(2, 1), (53, 1), (523, 1)]) (.cons p2 (.cons p53 (.cons p523 .nil))) (by decide +kernel)
private theorem p9463 : Nat.Prime 9463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p56779 : Nat.Prime 56779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9463, 1)]) (.cons p2 (.cons p3 (.cons p9463 .nil))) (by decide +kernel)
private theorem p6295541963 : Nat.Prime 6295541963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (55439, 1), (56779, 1)]) (.cons p2 (.cons p55439 (.cons p56779 .nil))) (by decide +kernel)
private theorem p12591083927 : Nat.Prime 12591083927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6295541963, 1)]) (.cons p2 (.cons p6295541963 .nil)) (by decide +kernel)
private theorem p2498231 : Nat.Prime 2498231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (89, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 (.cons p401 .nil))))) (by decide +kernel)
private theorem p449681581 : Nat.Prime 449681581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (2498231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2498231 .nil)))) (by decide +kernel)
private theorem p12591084269 : Nat.Prime 12591084269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (449681581, 1)]) (.cons p2 (.cons p7 (.cons p449681581 .nil))) (by decide +kernel)
private theorem row28051 : Covered 28051 28052 :=
  one (certified_pair (j:=28051) (d:=171) p12591083927 p12591084269 (by decide +kernel))
private theorem p12591981161 : Nat.Prime 12591981161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (11, 2), (409, 1), (6361, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p409 (.cons p6361 .nil))))) (by decide +kernel)
private theorem p32869 : Nat.Prime 32869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p6295991213 : Nat.Prime 6295991213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (6841, 1), (32869, 1)]) (.cons p2 (.cons p7 (.cons p6841 (.cons p32869 .nil)))) (by decide +kernel)
private theorem p12591982427 : Nat.Prime 12591982427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6295991213, 1)]) (.cons p2 (.cons p6295991213 .nil)) (by decide +kernel)
private theorem row28052 : Covered 28052 28053 :=
  one (certified_pair (j:=28052) (d:=633) p12591981161 p12591982427 (by decide +kernel))
private theorem p688813 : Nat.Prime 688813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (61, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p941 .nil)))) (by decide +kernel)
private theorem p12592879267 : Nat.Prime 12592879267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (277, 1), (688813, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p277 (.cons p688813 .nil))))) (by decide +kernel)
private theorem p12592879777 : Nat.Prime 12592879777 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 2), (23, 1), (883, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p883 (.cons p2153 .nil))))) (by decide +kernel)
private theorem row28053 : Covered 28053 28054 :=
  one (certified_pair (j:=28053) (d:=255) p12592879267 p12592879777 (by decide +kernel))
private theorem p12593776673 : Nat.Prime 12593776673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (67, 1), (2143, 1), (2741, 1)]) (.cons p2 (.cons p67 (.cons p2143 (.cons p2741 .nil)))) (by decide +kernel)
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p531383 : Nat.Prime 531383 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (5653, 1)]) (.cons p2 (.cons p47 (.cons p5653 .nil))) (by decide +kernel)
private theorem p15941491 : Nat.Prime 15941491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (531383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p531383 .nil)))) (by decide +kernel)
private theorem p12593777891 : Nat.Prime 12593777891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (15941491, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p15941491 .nil)))) (by decide +kernel)
private theorem row28054 : Covered 28054 28055 :=
  one (certified_pair (j:=28054) (d:=609) p12593776673 p12593777891 (by decide +kernel))
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p12594673979 : Nat.Prime 12594673979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (211, 1), (241, 1), (3347, 1)]) (.cons p2 (.cons p37 (.cons p211 (.cons p241 (.cons p3347 .nil))))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8069 : Nat.Prime 8069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1)]) (.cons p2 (.cons p2017 .nil)) (by decide +kernel)
private theorem p12594676169 : Nat.Prime 12594676169 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (23, 1), (499, 1), (8069, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p499 (.cons p8069 .nil))))) (by decide +kernel)
private theorem row28055 : Covered 28055 28056 :=
  one (certified_pair (j:=28055) (d:=1095) p12594673979 p12594676169 (by decide +kernel))
private theorem p15443 : Nat.Prime 15443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1103, 1)]) (.cons p2 (.cons p7 (.cons p1103 .nil))) (by decide +kernel)
private theorem p1111897 : Nat.Prime 1111897 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (15443, 1)]) (.cons p2 (.cons p3 (.cons p15443 .nil))) (by decide +kernel)
private theorem p4447589 : Nat.Prime 4447589 :=
  certified_prime (a:=2) (f:=[(2, 2), (1111897, 1)]) (.cons p2 (.cons p1111897 .nil)) (by decide +kernel)
private theorem p12595572049 : Nat.Prime 12595572049 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 1), (59, 1), (4447589, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p4447589 .nil)))) (by decide +kernel)
private theorem p12595573747 : Nat.Prime 12595573747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (19, 2), (67, 1), (4133, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p67 (.cons p4133 .nil)))))) (by decide +kernel)
private theorem row28056 : Covered 28056 28057 :=
  one (certified_pair (j:=28056) (d:=849) p12595572049 p12595573747 (by decide +kernel))
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p769579 : Nat.Prime 769579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p2729 .nil)))) (by decide +kernel)
private theorem p9234949 : Nat.Prime 9234949 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (769579, 1)]) (.cons p2 (.cons p3 (.cons p769579 .nil))) (by decide +kernel)
private theorem p203168879 : Nat.Prime 203168879 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (9234949, 1)]) (.cons p2 (.cons p11 (.cons p9234949 .nil))) (by decide +kernel)
private theorem p12596470499 : Nat.Prime 12596470499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (203168879, 1)]) (.cons p2 (.cons p31 (.cons p203168879 .nil))) (by decide +kernel)
private theorem p53173 : Nat.Prime 53173 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 2), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p12596471009 : Nat.Prime 12596471009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (673, 1), (53173, 1)]) (.cons p2 (.cons p11 (.cons p673 (.cons p53173 .nil)))) (by decide +kernel)
private theorem row28057 : Covered 28057 28058 :=
  one (certified_pair (j:=28057) (d:=255) p12596470499 p12596471009 (by decide +kernel))
private theorem p106757359 : Nat.Prime 106757359 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (37, 2), (41, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 (.cons p317 .nil))))) (by decide +kernel)
private theorem p12597368363 : Nat.Prime 12597368363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (59, 1), (106757359, 1)]) (.cons p2 (.cons p59 (.cons p106757359 .nil))) (by decide +kernel)
private theorem p438017 : Nat.Prime 438017 :=
  certified_prime (a:=3) (f:=[(2, 8), (29, 1), (59, 1)]) (.cons p2 (.cons p29 (.cons p59 .nil))) (by decide +kernel)
private theorem p12597368921 : Nat.Prime 12597368921 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (719, 1), (438017, 1)]) (.cons p2 (.cons p5 (.cons p719 (.cons p438017 .nil)))) (by decide +kernel)
private theorem row28058 : Covered 28058 28059 :=
  one (certified_pair (j:=28058) (d:=279) p12597368363 p12597368921 (by decide +kernel))
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p12598266193 : Nat.Prime 12598266193 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (23, 2), (103, 1), (4817, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p103 (.cons p4817 .nil))))) (by decide +kernel)
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p419942231 : Nat.Prime 419942231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (37, 1), (307, 1), (3697, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p307 (.cons p3697 .nil))))) (by decide +kernel)
private theorem p12598266931 : Nat.Prime 12598266931 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (419942231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p419942231 .nil)))) (by decide +kernel)
private theorem row28059 : Covered 28059 28060 :=
  one (certified_pair (j:=28059) (d:=369) p12598266193 p12598266931 (by decide +kernel))
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p59723 : Nat.Prime 59723 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (2297, 1)]) (.cons p2 (.cons p13 (.cons p2297 .nil))) (by decide +kernel)
private theorem p1259916409 : Nat.Prime 1259916409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (293, 1), (59723, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p59723 .nil)))) (by decide +kernel)
private theorem p12599164091 : Nat.Prime 12599164091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1259916409, 1)]) (.cons p2 (.cons p5 (.cons p1259916409 .nil))) (by decide +kernel)
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p216421 : Nat.Prime 216421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3607 .nil)))) (by decide +kernel)
private theorem p12599164937 : Nat.Prime 12599164937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19, 1), (383, 1), (216421, 1)]) (.cons p2 (.cons p19 (.cons p383 (.cons p216421 .nil)))) (by decide +kernel)
private theorem row28060 : Covered 28060 28061 :=
  one (certified_pair (j:=28060) (d:=423) p12599164091 p12599164937 (by decide +kernel))
private theorem p39791 : Nat.Prime 39791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p173 .nil)))) (by decide +kernel)
private theorem p4297429 : Nat.Prime 4297429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (39791, 1)]) (.cons p2 (.cons p3 (.cons p39791 .nil))) (by decide +kernel)
private theorem p12600061829 : Nat.Prime 12600061829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (733, 1), (4297429, 1)]) (.cons p2 (.cons p733 (.cons p4297429 .nil))) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p12600063167 : Nat.Prime 12600063167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (619, 1), (2939, 1), (3463, 1)]) (.cons p2 (.cons p619 (.cons p2939 (.cons p3463 .nil)))) (by decide +kernel)
private theorem row28061 : Covered 28061 28062 :=
  one (certified_pair (j:=28061) (d:=669) p12600061829 p12600063167 (by decide +kernel))
private theorem p473009 : Nat.Prime 473009 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p47 .nil)))) (by decide +kernel)
private theorem p210015997 : Nat.Prime 210015997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (473009, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p473009 .nil)))) (by decide +kernel)
private theorem p12600959821 : Nat.Prime 12600959821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (210015997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p210015997 .nil)))) (by decide +kernel)
private theorem p17519 : Nat.Prime 17519 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (461, 1)]) (.cons p2 (.cons p19 (.cons p461 .nil))) (by decide +kernel)
private theorem p12600961207 : Nat.Prime 12600961207 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (313, 1), (383, 1), (17519, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p383 (.cons p17519 .nil))))) (by decide +kernel)
private theorem row28062 : Covered 28062 28063 :=
  one (certified_pair (j:=28062) (d:=693) p12600959821 p12600961207 (by decide +kernel))
private theorem p490421 : Nat.Prime 490421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p113 .nil))))) (by decide +kernel)
private theorem p86314097 : Nat.Prime 86314097 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (490421, 1)]) (.cons p2 (.cons p11 (.cons p490421 .nil))) (by decide +kernel)
private theorem p12601858163 : Nat.Prime 12601858163 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (73, 1), (86314097, 1)]) (.cons p2 (.cons p73 (.cons p86314097 .nil))) (by decide +kernel)
private theorem p157523237 : Nat.Prime 157523237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (89, 1), (101, 1), (337, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p101 (.cons p337 .nil))))) (by decide +kernel)
private theorem p12601858961 : Nat.Prime 12601858961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (157523237, 1)]) (.cons p2 (.cons p5 (.cons p157523237 .nil))) (by decide +kernel)
private theorem row28063 : Covered 28063 28064 :=
  one (certified_pair (j:=28063) (d:=399) p12601858163 p12601858961 (by decide +kernel))
private theorem p35401 : Nat.Prime 35401 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p630137801 : Nat.Prime 630137801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (89, 1), (35401, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p35401 .nil)))) (by decide +kernel)
private theorem p12602756021 : Nat.Prime 12602756021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (630137801, 1)]) (.cons p2 (.cons p5 (.cons p630137801 .nil))) (by decide +kernel)
private theorem p11383 : Nat.Prime 11383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p24518983 : Nat.Prime 24518983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (359, 1), (11383, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p11383 .nil)))) (by decide +kernel)
private theorem p12602757263 : Nat.Prime 12602757263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (257, 1), (24518983, 1)]) (.cons p2 (.cons p257 (.cons p24518983 .nil))) (by decide +kernel)
private theorem row28064 : Covered 28064 28065 :=
  one (certified_pair (j:=28064) (d:=621) p12602756021 p12602757263 (by decide +kernel))
private theorem p46273 : Nat.Prime 46273 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p161585317 : Nat.Prime 161585317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (97, 1), (46273, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p46273 .nil)))) (by decide +kernel)
private theorem p12603654727 : Nat.Prime 12603654727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (161585317, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p161585317 .nil)))) (by decide +kernel)
private theorem p210060913 : Nat.Prime 210060913 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1871, 1), (2339, 1)]) (.cons p2 (.cons p3 (.cons p1871 (.cons p2339 .nil)))) (by decide +kernel)
private theorem p12603654781 : Nat.Prime 12603654781 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (210060913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p210060913 .nil)))) (by decide +kernel)
private theorem row28065 : Covered 28065 28066 :=
  one (certified_pair (j:=28065) (d:=27) p12603654727 p12603654781 (by decide +kernel))
private theorem p21221 : Nat.Prime 21221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1061, 1)]) (.cons p2 (.cons p5 (.cons p1061 .nil))) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p296983 : Nat.Prime 296983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2357 .nil)))) (by decide +kernel)
private theorem p12604552487 : Nat.Prime 12604552487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (21221, 1), (296983, 1)]) (.cons p2 (.cons p21221 (.cons p296983 .nil))) (by decide +kernel)
private theorem p12604553309 : Nat.Prime 12604553309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (491, 1), (809, 1), (7933, 1)]) (.cons p2 (.cons p491 (.cons p809 (.cons p7933 .nil)))) (by decide +kernel)
private theorem row28066 : Covered 28066 28067 :=
  one (certified_pair (j:=28066) (d:=411) p12604552487 p12604553309 (by decide +kernel))
private theorem p6302725283 : Nat.Prime 6302725283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17, 2), (23, 1), (89, 1), (761, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p89 (.cons p761 .nil)))))) (by decide +kernel)
private theorem p12605450567 : Nat.Prime 12605450567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6302725283, 1)]) (.cons p2 (.cons p6302725283 .nil)) (by decide +kernel)
private theorem p414653 : Nat.Prime 414653 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (59, 1), (251, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p251 .nil)))) (by decide +kernel)
private theorem p33172241 : Nat.Prime 33172241 :=
  certified_prime (a:=15) (f:=[(2, 4), (5, 1), (414653, 1)]) (.cons p2 (.cons p5 (.cons p414653 .nil))) (by decide +kernel)
private theorem p12605451581 : Nat.Prime 12605451581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (33172241, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p33172241 .nil)))) (by decide +kernel)
private theorem row28067 : Covered 28067 28068 :=
  one (certified_pair (j:=28067) (d:=507) p12605450567 p12605451581 (by decide +kernel))
private theorem p12041 : Nat.Prime 12041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12606349033 : Nat.Prime 12606349033 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (37, 1), (131, 1), (12041, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p131 (.cons p12041 .nil))))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p2200061 : Nat.Prime 2200061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (2683, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p2683 .nil)))) (by decide +kernel)
private theorem p12606349531 : Nat.Prime 12606349531 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (191, 1), (2200061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p2200061 .nil))))) (by decide +kernel)
private theorem row28068 : Covered 28068 28069 :=
  one (certified_pair (j:=28068) (d:=249) p12606349033 p12606349531 (by decide +kernel))
private theorem p6167929 : Nat.Prime 6167929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (53, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p373 .nil))))) (by decide +kernel)
private theorem p12607246877 : Nat.Prime 12607246877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (73, 1), (6167929, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p6167929 .nil)))) (by decide +kernel)
private theorem p35215777 : Nat.Prime 35215777 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (40759, 1)]) (.cons p2 (.cons p3 (.cons p40759 .nil))) (by decide +kernel)
private theorem p12607248167 : Nat.Prime 12607248167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (179, 1), (35215777, 1)]) (.cons p2 (.cons p179 (.cons p35215777 .nil))) (by decide +kernel)
private theorem row28069 : Covered 28069 28070 :=
  one (certified_pair (j:=28069) (d:=645) p12607246877 p12607248167 (by decide +kernel))
private theorem p3133237 : Nat.Prime 3133237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (15359, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p15359 .nil)))) (by decide +kernel)
private theorem p12608145689 : Nat.Prime 12608145689 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (503, 1), (3133237, 1)]) (.cons p2 (.cons p503 (.cons p3133237 .nil))) (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p248701 : Nat.Prime 248701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p829 .nil)))) (by decide +kernel)
private theorem p6304072949 : Nat.Prime 6304072949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (6337, 1), (248701, 1)]) (.cons p2 (.cons p6337 (.cons p248701 .nil))) (by decide +kernel)
private theorem p12608145899 : Nat.Prime 12608145899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6304072949, 1)]) (.cons p2 (.cons p6304072949 .nil)) (by decide +kernel)
private theorem row28070 : Covered 28070 28071 :=
  one (certified_pair (j:=28070) (d:=105) p12608145689 p12608145899 (by decide +kernel))
private theorem p25999 : Nat.Prime 25999 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p619 .nil)))) (by decide +kernel)
private theorem p259991 : Nat.Prime 259991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (25999, 1)]) (.cons p2 (.cons p5 (.cons p25999 .nil))) (by decide +kernel)
private theorem p12609043519 : Nat.Prime 12609043519 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (137, 1), (259991, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p137 (.cons p259991 .nil))))) (by decide +kernel)
private theorem p13709 : Nat.Prime 13709 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (149, 1)]) (.cons p2 (.cons p23 (.cons p149 .nil))) (by decide +kernel)
private theorem p12609044677 : Nat.Prime 12609044677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (881, 1), (13709, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p881 (.cons p13709 .nil))))) (by decide +kernel)
private theorem row28071 : Covered 28071 28072 :=
  one (certified_pair (j:=28071) (d:=579) p12609043519 p12609044677 (by decide +kernel))
private theorem p12609942041 : Nat.Prime 12609942041 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 3), (5, 1), (19, 1), (1867, 1), (8887, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1867 (.cons p8887 .nil))))) (by decide +kernel)
private theorem p973891 : Nat.Prime 973891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3607 .nil)))) (by decide +kernel)
private theorem p5843347 : Nat.Prime 5843347 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (973891, 1)]) (.cons p2 (.cons p3 (.cons p973891 .nil))) (by decide +kernel)
private theorem p12609942827 : Nat.Prime 12609942827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (83, 1), (5843347, 1)]) (.cons p2 (.cons p13 (.cons p83 (.cons p5843347 .nil)))) (by decide +kernel)
private theorem row28072 : Covered 28072 28073 :=
  one (certified_pair (j:=28072) (d:=393) p12609942041 p12609942827 (by decide +kernel))
private theorem p12610840763 : Nat.Prime 12610840763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (41, 1), (503, 1), (811, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p41 (.cons p503 (.cons p811 .nil)))))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1865509 : Nat.Prime 1865509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (83, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p1873 .nil)))) (by decide +kernel)
private theorem p12610840841 : Nat.Prime 12610840841 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 3), (5, 1), (13, 2), (1865509, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1865509 .nil)))) (by decide +kernel)
private theorem row28073 : Covered 28073 28074 :=
  one (certified_pair (j:=28073) (d:=39) p12610840763 p12610840841 (by decide +kernel))
private theorem p38287 : Nat.Prime 38287 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (709, 1)]) (.cons p2 (.cons p3 (.cons p709 .nil))) (by decide +kernel)
private theorem p23355071 : Nat.Prime 23355071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (61, 1), (38287, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p38287 .nil)))) (by decide +kernel)
private theorem p46710143 : Nat.Prime 46710143 :=
  certified_prime (a:=5) (f:=[(2, 1), (23355071, 1)]) (.cons p2 (.cons p23355071 .nil)) (by decide +kernel)
private theorem p12611738611 : Nat.Prime 12611738611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (46710143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p46710143 .nil)))) (by decide +kernel)
private theorem p12611739793 : Nat.Prime 12611739793 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 4), (3, 1), (97, 1), (601, 1), (4507, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p601 (.cons p4507 .nil))))) (by decide +kernel)
private theorem row28074 : Covered 28074 28075 :=
  one (certified_pair (j:=28074) (d:=591) p12611738611 p12611739793 (by decide +kernel))
private theorem p28069 : Nat.Prime 28069 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (2339, 1)]) (.cons p2 (.cons p3 (.cons p2339 .nil))) (by decide +kernel)
private theorem p12612636737 : Nat.Prime 12612636737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (7, 1), (17, 1), (59, 1), (28069, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p59 (.cons p28069 .nil))))) (by decide +kernel)
private theorem p1060777 : Nat.Prime 1060777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (1637, 1)]) (.cons p2 (.cons p3 (.cons p1637 .nil))) (by decide +kernel)
private theorem p12612638531 : Nat.Prime 12612638531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (41, 1), (1060777, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p41 (.cons p1060777 .nil))))) (by decide +kernel)
private theorem row28075 : Covered 28075 28076 :=
  one (certified_pair (j:=28075) (d:=897) p12612636737 p12612638531 (by decide +kernel))
private theorem p12613536083 : Nat.Prime 12613536083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (359, 1), (521, 1), (4817, 1)]) (.cons p2 (.cons p7 (.cons p359 (.cons p521 (.cons p4817 .nil))))) (by decide +kernel)
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p12613536113 : Nat.Prime 12613536113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (211, 1), (691, 1), (5407, 1)]) (.cons p2 (.cons p211 (.cons p691 (.cons p5407 .nil)))) (by decide +kernel)
private theorem row28076 : Covered 28076 28077 :=
  one (certified_pair (j:=28076) (d:=15) p12613536083 p12613536113 (by decide +kernel))
private theorem p4560533 : Nat.Prime 4560533 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (2609, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p2609 .nil)))) (by decide +kernel)
private theorem p12614434279 : Nat.Prime 12614434279 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (461, 1), (4560533, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p4560533 .nil)))) (by decide +kernel)
private theorem p37542961 : Nat.Prime 37542961 :=
  certified_prime (a:=37) (f:=[(2, 4), (3, 3), (5, 1), (7, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p191 .nil)))))) (by decide +kernel)
private theorem p1051202909 : Nat.Prime 1051202909 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37542961, 1)]) (.cons p2 (.cons p7 (.cons p37542961 .nil))) (by decide +kernel)
private theorem p12614434909 : Nat.Prime 12614434909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1051202909, 1)]) (.cons p2 (.cons p3 (.cons p1051202909 .nil))) (by decide +kernel)
private theorem row28077 : Covered 28077 28078 :=
  one (certified_pair (j:=28077) (d:=315) p12614434279 p12614434909 (by decide +kernel))
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p12615332291 : Nat.Prime 12615332291 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (1483, 1), (4549, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p1483 (.cons p4549 .nil)))))) (by decide +kernel)
private theorem p369821 : Nat.Prime 369821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (41, 2)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p12615333953 : Nat.Prime 12615333953 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (13, 1), (41, 1), (369821, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p369821 .nil)))) (by decide +kernel)
private theorem row28078 : Covered 28078 28079 :=
  one (certified_pair (j:=28078) (d:=831) p12615332291 p12615333953 (by decide +kernel))
private theorem p12616230677 : Nat.Prime 12616230677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (523, 1), (701, 1), (1229, 1)]) (.cons p2 (.cons p7 (.cons p523 (.cons p701 (.cons p1229 .nil))))) (by decide +kernel)
private theorem p590537 : Nat.Prime 590537 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (761, 1)]) (.cons p2 (.cons p97 (.cons p761 .nil))) (by decide +kernel)
private theorem p57872627 : Nat.Prime 57872627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (590537, 1)]) (.cons p2 (.cons p7 (.cons p590537 .nil))) (by decide +kernel)
private theorem p12616232687 : Nat.Prime 12616232687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (109, 1), (57872627, 1)]) (.cons p2 (.cons p109 (.cons p57872627 .nil))) (by decide +kernel)
private theorem row28079 : Covered 28079 28080 :=
  one (certified_pair (j:=28079) (d:=1005) p12616230677 p12616232687 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p39569 : Nat.Prime 39569 :=
  certified_prime (a:=3) (f:=[(2, 4), (2473, 1)]) (.cons p2 (.cons p2473 .nil)) (by decide +kernel)
private theorem p40439519 : Nat.Prime 40439519 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (73, 1), (39569, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p39569 .nil)))) (by decide +kernel)
private theorem p12617129929 : Nat.Prime 12617129929 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (13, 1), (40439519, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p40439519 .nil)))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p12617130619 : Nat.Prime 12617130619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (17, 1), (3413, 1), (4027, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3413 (.cons p4027 .nil))))) (by decide +kernel)
private theorem row28080 : Covered 28080 28081 :=
  one (certified_pair (j:=28080) (d:=345) p12617129929 p12617130619 (by decide +kernel))
private theorem p15889 : Nat.Prime 15889 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p217552189 : Nat.Prime 217552189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (163, 1), (15889, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 (.cons p15889 .nil))))) (by decide +kernel)
private theorem p12618026963 : Nat.Prime 12618026963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (217552189, 1)]) (.cons p2 (.cons p29 (.cons p217552189 .nil))) (by decide +kernel)
private theorem p24859 : Nat.Prime 24859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p71693357 : Nat.Prime 71693357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (103, 1), (24859, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p24859 .nil)))) (by decide +kernel)
private theorem p12618030833 : Nat.Prime 12618030833 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11, 1), (71693357, 1)]) (.cons p2 (.cons p11 (.cons p71693357 .nil))) (by decide +kernel)
private theorem row28081 : Covered 28081 28082 :=
  one (certified_pair (j:=28081) (d:=1935) p12618026963 p12618030833 (by decide +kernel))
private theorem p12911 : Nat.Prime 12911 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (1291, 1)]) (.cons p2 (.cons p5 (.cons p1291 .nil))) (by decide +kernel)
private theorem p10181 : Nat.Prime 10181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p509 .nil))) (by decide +kernel)
private theorem p488689 : Nat.Prime 488689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (10181, 1)]) (.cons p2 (.cons p3 (.cons p10181 .nil))) (by decide +kernel)
private theorem p12618927359 : Nat.Prime 12618927359 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (12911, 1), (488689, 1)]) (.cons p2 (.cons p12911 (.cons p488689 .nil))) (by decide +kernel)
private theorem p9043 : Nat.Prime 9043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 .nil)))) (by decide +kernel)
private theorem p12618927749 : Nat.Prime 12618927749 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (19, 1), (43, 1), (61, 1), (9043, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p43 (.cons p61 (.cons p9043 .nil)))))) (by decide +kernel)
private theorem row28082 : Covered 28082 28083 :=
  one (certified_pair (j:=28082) (d:=195) p12618927359 p12618927749 (by decide +kernel))
private theorem p546881 : Nat.Prime 546881 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (1709, 1)]) (.cons p2 (.cons p5 (.cons p1709 .nil))) (by decide +kernel)
private theorem p2103304327 : Nat.Prime 2103304327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (641, 1), (546881, 1)]) (.cons p2 (.cons p3 (.cons p641 (.cons p546881 .nil)))) (by decide +kernel)
private theorem p12619825963 : Nat.Prime 12619825963 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2103304327, 1)]) (.cons p2 (.cons p3 (.cons p2103304327 .nil))) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p12619826521 : Nat.Prime 12619826521 :=
  certified_prime_with_fuel (fuel:=34) (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (1129, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1129 (.cons p1901 .nil)))))) (by decide +kernel)
private theorem row28083 : Covered 28083 28084 :=
  one (certified_pair (j:=28083) (d:=279) p12619825963 p12619826521 (by decide +kernel))
private theorem p12620724791 : Nat.Prime 12620724791 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (37, 1), (79, 1), (113, 1), (3821, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p79 (.cons p113 (.cons p3821 .nil)))))) (by decide +kernel)
private theorem p72613 : Nat.Prime 72613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2017, 1)]) (.cons p2 (.cons p3 (.cons p2017 .nil))) (by decide +kernel)
private theorem p2614069 : Nat.Prime 2614069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (72613, 1)]) (.cons p2 (.cons p3 (.cons p72613 .nil))) (by decide +kernel)
private theorem p12620725133 : Nat.Prime 12620725133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (71, 1), (2614069, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p2614069 .nil)))) (by decide +kernel)
private theorem row28084 : Covered 28084 28085 :=
  one (certified_pair (j:=28084) (d:=171) p12620724791 p12620725133 (by decide +kernel))
private theorem p85281241 : Nat.Prime 85281241 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (23, 1), (53, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p12621623669 : Nat.Prime 12621623669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (85281241, 1)]) (.cons p2 (.cons p37 (.cons p85281241 .nil))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p6310811879 : Nat.Prime 6310811879 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (157, 1), (733, 1), (3917, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p733 (.cons p3917 .nil))))) (by decide +kernel)
private theorem p12621623759 : Nat.Prime 12621623759 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (6310811879, 1)]) (.cons p2 (.cons p6310811879 .nil)) (by decide +kernel)
private theorem row28085 : Covered 28085 28086 :=
  one (certified_pair (j:=28085) (d:=45) p12621623669 p12621623759 (by decide +kernel))
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p12622521529 : Nat.Prime 12622521529 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 2), (181, 1), (241, 1), (4019, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p241 (.cons p4019 .nil))))) (by decide +kernel)
private theorem p305423 : Nat.Prime 305423 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (691, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p691 .nil)))) (by decide +kernel)
private theorem p7330153 : Nat.Prime 7330153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (305423, 1)]) (.cons p2 (.cons p3 (.cons p305423 .nil))) (by decide +kernel)
private theorem p12622523467 : Nat.Prime 12622523467 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (7330153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p7330153 .nil))))) (by decide +kernel)
private theorem row28086 : Covered 28086 28087 :=
  one (certified_pair (j:=28086) (d:=969) p12622521529 p12622523467 (by decide +kernel))
private theorem p235003 : Nat.Prime 235003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p739 .nil)))) (by decide +kernel)
private theorem p12623421149 : Nat.Prime 12623421149 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (1033, 1), (235003, 1)]) (.cons p2 (.cons p13 (.cons p1033 (.cons p235003 .nil)))) (by decide +kernel)
private theorem p70529 : Nat.Prime 70529 :=
  certified_prime (a:=3) (f:=[(2, 7), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p89491 : Nat.Prime 89491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p157 .nil))))) (by decide +kernel)
private theorem p12623421479 : Nat.Prime 12623421479 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (70529, 1), (89491, 1)]) (.cons p2 (.cons p70529 (.cons p89491 .nil))) (by decide +kernel)
private theorem row28087 : Covered 28087 28088 :=
  one (certified_pair (j:=28087) (d:=165) p12623421149 p12623421479 (by decide +kernel))
private theorem p77317 : Nat.Prime 77317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p379 .nil)))) (by decide +kernel)
private theorem p631215989 : Nat.Prime 631215989 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (157, 1), (77317, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p77317 .nil)))) (by decide +kernel)
private theorem p12624319781 : Nat.Prime 12624319781 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (631215989, 1)]) (.cons p2 (.cons p5 (.cons p631215989 .nil))) (by decide +kernel)
private theorem p116959 : Nat.Prime 116959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p193 .nil)))) (by decide +kernel)
private theorem p12624320543 : Nat.Prime 12624320543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (1861, 1), (116959, 1)]) (.cons p2 (.cons p29 (.cons p1861 (.cons p116959 .nil)))) (by decide +kernel)
private theorem row28088 : Covered 28088 28089 :=
  one (certified_pair (j:=28088) (d:=381) p12624319781 p12624320543 (by decide +kernel))
private theorem p210420313 : Nat.Prime 210420313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (151, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p151 (.cons p1873 .nil))))) (by decide +kernel)
private theorem p2104203131 : Nat.Prime 2104203131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (210420313, 1)]) (.cons p2 (.cons p5 (.cons p210420313 .nil))) (by decide +kernel)
private theorem p12625218787 : Nat.Prime 12625218787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2104203131, 1)]) (.cons p2 (.cons p3 (.cons p2104203131 .nil))) (by decide +kernel)
private theorem p43837567 : Nat.Prime 43837567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2341, 1), (3121, 1)]) (.cons p2 (.cons p3 (.cons p2341 (.cons p3121 .nil)))) (by decide +kernel)
private theorem p12625219297 : Nat.Prime 12625219297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 2), (43837567, 1)]) (.cons p2 (.cons p3 (.cons p43837567 .nil))) (by decide +kernel)
private theorem row28089 : Covered 28089 28090 :=
  one (certified_pair (j:=28089) (d:=255) p12625218787 p12625219297 (by decide +kernel))
private theorem p63977 : Nat.Prime 63977 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (727, 1)]) (.cons p2 (.cons p11 (.cons p727 .nil))) (by decide +kernel)
private theorem p12626116859 : Nat.Prime 12626116859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (101, 1), (977, 1), (63977, 1)]) (.cons p2 (.cons p101 (.cons p977 (.cons p63977 .nil)))) (by decide +kernel)
private theorem p5616601 : Nat.Prime 5616601 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (5, 2), (11, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p12626119049 : Nat.Prime 12626119049 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (281, 1), (5616601, 1)]) (.cons p2 (.cons p281 (.cons p5616601 .nil))) (by decide +kernel)
private theorem row28090 : Covered 28090 28091 :=
  one (certified_pair (j:=28090) (d:=1095) p12626116859 p12626119049 (by decide +kernel))
private theorem p16699 : Nat.Prime 16699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p54011 : Nat.Prime 54011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (491, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p491 .nil)))) (by decide +kernel)
private theorem p12627015647 : Nat.Prime 12627015647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (16699, 1), (54011, 1)]) (.cons p2 (.cons p7 (.cons p16699 (.cons p54011 .nil)))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p8601511 : Nat.Prime 8601511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (163, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p1759 .nil))))) (by decide +kernel)
private theorem p12627018149 : Nat.Prime 12627018149 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (367, 1), (8601511, 1)]) (.cons p2 (.cons p367 (.cons p8601511 .nil))) (by decide +kernel)
private theorem row28091 : Covered 28091 28092 :=
  one (certified_pair (j:=28091) (d:=1251) p12627015647 p12627018149 (by decide +kernel))
private theorem p2490713 : Nat.Prime 2490713 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (79, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p563 .nil)))) (by decide +kernel)
private theorem p12627914911 : Nat.Prime 12627914911 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 2), (2490713, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2490713 .nil))))) (by decide +kernel)
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p18379 : Nat.Prime 18379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p12627916837 : Nat.Prime 12627916837 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (1847, 1), (18379, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1847 (.cons p18379 .nil))))) (by decide +kernel)
private theorem row28092 : Covered 28092 28093 :=
  one (certified_pair (j:=28092) (d:=963) p12627914911 p12627916837 (by decide +kernel))
private theorem p90907 : Nat.Prime 90907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (109, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p139 .nil)))) (by decide +kernel)
private theorem p909071 : Nat.Prime 909071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (90907, 1)]) (.cons p2 (.cons p5 (.cons p90907 .nil))) (by decide +kernel)
private theorem p12628814333 : Nat.Prime 12628814333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (151, 1), (909071, 1)]) (.cons p2 (.cons p23 (.cons p151 (.cons p909071 .nil)))) (by decide +kernel)
private theorem p8200529 : Nat.Prime 8200529 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (17, 1), (59, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p59 (.cons p73 .nil))))) (by decide +kernel)
private theorem p16401059 : Nat.Prime 16401059 :=
  certified_prime (a:=2) (f:=[(2, 1), (8200529, 1)]) (.cons p2 (.cons p8200529 .nil)) (by decide +kernel)
private theorem p12628815431 : Nat.Prime 12628815431 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (16401059, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p16401059 .nil))))) (by decide +kernel)
private theorem row28093 : Covered 28093 28094 :=
  one (certified_pair (j:=28093) (d:=549) p12628814333 p12628815431 (by decide +kernel))
private theorem p42923 : Nat.Prime 42923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1951, 1)]) (.cons p2 (.cons p11 (.cons p1951 .nil))) (by decide +kernel)
private theorem p257539 : Nat.Prime 257539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (42923, 1)]) (.cons p2 (.cons p3 (.cons p42923 .nil))) (by decide +kernel)
private theorem p10301561 : Nat.Prime 10301561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (257539, 1)]) (.cons p2 (.cons p5 (.cons p257539 .nil))) (by decide +kernel)
private theorem p12629713787 : Nat.Prime 12629713787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (613, 1), (10301561, 1)]) (.cons p2 (.cons p613 (.cons p10301561 .nil))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p65447 : Nat.Prime 65447 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (761, 1)]) (.cons p2 (.cons p43 (.cons p761 .nil))) (by decide +kernel)
private theorem p916259 : Nat.Prime 916259 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (65447, 1)]) (.cons p2 (.cons p7 (.cons p65447 .nil))) (by decide +kernel)
private theorem p12629714057 : Nat.Prime 12629714057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1723, 1), (916259, 1)]) (.cons p2 (.cons p1723 (.cons p916259 .nil))) (by decide +kernel)
private theorem row28094 : Covered 28094 28095 :=
  one (certified_pair (j:=28094) (d:=135) p12629713787 p12629714057 (by decide +kernel))
private theorem p10853 : Nat.Prime 10853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2713, 1)]) (.cons p2 (.cons p2713 .nil)) (by decide +kernel)
private theorem p12630612871 : Nat.Prime 12630612871 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (67, 1), (193, 1), (10853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p193 (.cons p10853 .nil)))))) (by decide +kernel)
private theorem p4160281 : Nat.Prime 4160281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (37, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p937 .nil))))) (by decide +kernel)
private theorem p12630613117 : Nat.Prime 12630613117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1), (4160281, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p4160281 .nil))))) (by decide +kernel)
private theorem row28095 : Covered 28095 28096 :=
  one (certified_pair (j:=28095) (d:=123) p12630612871 p12630613117 (by decide +kernel))
private theorem p367751 : Nat.Prime 367751 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 3), (1471, 1)]) (.cons p2 (.cons p5 (.cons p1471 .nil))) (by decide +kernel)
private theorem p22800563 : Nat.Prime 22800563 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (367751, 1)]) (.cons p2 (.cons p31 (.cons p367751 .nil))) (by decide +kernel)
private theorem p12631511903 : Nat.Prime 12631511903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (277, 1), (22800563, 1)]) (.cons p2 (.cons p277 (.cons p22800563 .nil))) (by decide +kernel)
private theorem p15973 : Nat.Prime 15973 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 3)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p12631512293 : Nat.Prime 12631512293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (463, 1), (15973, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p463 (.cons p15973 .nil))))) (by decide +kernel)
private theorem row28096 : Covered 28096 28097 :=
  one (certified_pair (j:=28096) (d:=195) p12631511903 p12631512293 (by decide +kernel))
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p23993 : Nat.Prime 23993 :=
  certified_prime (a:=3) (f:=[(2, 3), (2999, 1)]) (.cons p2 (.cons p2999 .nil)) (by decide +kernel)
private theorem p32726453 : Nat.Prime 32726453 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (23993, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p23993 .nil)))) (by decide +kernel)
private theorem p12632410859 : Nat.Prime 12632410859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (193, 1), (32726453, 1)]) (.cons p2 (.cons p193 (.cons p32726453 .nil))) (by decide +kernel)
private theorem p11525923 : Nat.Prime 11525923 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (461, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p463 .nil)))) (by decide +kernel)
private theorem p12632411609 : Nat.Prime 12632411609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (137, 1), (11525923, 1)]) (.cons p2 (.cons p137 (.cons p11525923 .nil))) (by decide +kernel)
private theorem row28097 : Covered 28097 28098 :=
  one (certified_pair (j:=28097) (d:=375) p12632410859 p12632411609 (by decide +kernel))
private theorem p12637 : Nat.Prime 12637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2105551667 : Nat.Prime 2105551667 :=
  certified_prime (a:=2) (f:=[(2, 1), (227, 1), (367, 1), (12637, 1)]) (.cons p2 (.cons p227 (.cons p367 (.cons p12637 .nil)))) (by decide +kernel)
private theorem p12633310003 : Nat.Prime 12633310003 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2105551667, 1)]) (.cons p2 (.cons p3 (.cons p2105551667 .nil))) (by decide +kernel)
private theorem p35447 : Nat.Prime 35447 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (479, 1)]) (.cons p2 (.cons p37 (.cons p479 .nil))) (by decide +kernel)
private theorem p12633310801 : Nat.Prime 12633310801 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 4), (5, 2), (11, 1), (35447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p35447 .nil))))) (by decide +kernel)
private theorem row28098 : Covered 28098 28099 :=
  one (certified_pair (j:=28098) (d:=399) p12633310003 p12633310801 (by decide +kernel))
private theorem p169373 : Nat.Prime 169373 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (23, 1), (263, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p263 .nil)))) (by decide +kernel)
private theorem p12634209563 : Nat.Prime 12634209563 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (151, 1), (169373, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p151 (.cons p169373 .nil))))) (by decide +kernel)
private theorem p24296557 : Nat.Prime 24296557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (47, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 (.cons p1873 .nil))))) (by decide +kernel)
private theorem p12634209641 : Nat.Prime 12634209641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (24296557, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p24296557 .nil)))) (by decide +kernel)
private theorem row28099 : Covered 28099 28100 :=
  one (certified_pair (j:=28099) (d:=39) p12634209563 p12634209641 (by decide +kernel))
private theorem p12635107841 : Nat.Prime 12635107841 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 9), (5, 1), (107, 1), (193, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p193 (.cons p239 .nil))))) (by decide +kernel)
private theorem p1307441 : Nat.Prime 1307441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (59, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p277 .nil)))) (by decide +kernel)
private theorem p6317554913 : Nat.Prime 6317554913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (151, 1), (1307441, 1)]) (.cons p2 (.cons p151 (.cons p1307441 .nil))) (by decide +kernel)
private theorem p12635109827 : Nat.Prime 12635109827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6317554913, 1)]) (.cons p2 (.cons p6317554913 .nil)) (by decide +kernel)
private theorem row28100 : Covered 28100 28101 :=
  one (certified_pair (j:=28100) (d:=993) p12635107841 p12635109827 (by decide +kernel))
private theorem p12636008029 : Nat.Prime 12636008029 :=
  certified_prime_with_fuel (fuel:=34) (a:=18) (f:=[(2, 2), (3, 2), (7, 1), (97, 1), (599, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p599 (.cons p863 .nil)))))) (by decide +kernel)
private theorem p6299 : Nat.Prime 6299 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p47 (.cons p67 .nil))) (by decide +kernel)
private theorem p12636008167 : Nat.Prime 12636008167 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (71, 1), (277, 1), (6299, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 (.cons p277 (.cons p6299 .nil)))))) (by decide +kernel)
private theorem row28101 : Covered 28101 28102 :=
  one (certified_pair (j:=28101) (d:=69) p12636008029 p12636008167 (by decide +kernel))
private theorem p14081 : Nat.Prime 14081 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p28163 : Nat.Prime 28163 :=
  certified_prime (a:=2) (f:=[(2, 1), (14081, 1)]) (.cons p2 (.cons p14081 .nil)) (by decide +kernel)
private theorem p12636907079 : Nat.Prime 12636907079 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (157, 1), (1429, 1), (28163, 1)]) (.cons p2 (.cons p157 (.cons p1429 (.cons p28163 .nil)))) (by decide +kernel)
private theorem p333041 : Nat.Prime 333041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p181 .nil)))) (by decide +kernel)
private theorem p3159226927 : Nat.Prime 3159226927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1), (31, 1), (333041, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p333041 .nil))))) (by decide +kernel)
private theorem p12636907709 : Nat.Prime 12636907709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3159226927, 1)]) (.cons p2 (.cons p3159226927 .nil)) (by decide +kernel)
private theorem row28102 : Covered 28102 28103 :=
  one (certified_pair (j:=28102) (d:=315) p12636907079 p12636907709 (by decide +kernel))
private theorem p11731 : Nat.Prime 11731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p180540091 : Nat.Prime 180540091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (19, 1), (11731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p11731 .nil))))) (by decide +kernel)
private theorem p12637806371 : Nat.Prime 12637806371 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (180540091, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p180540091 .nil)))) (by decide +kernel)
private theorem p527983 : Nat.Prime 527983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p967 .nil))))) (by decide +kernel)
private theorem p2111933 : Nat.Prime 2111933 :=
  certified_prime (a:=2) (f:=[(2, 2), (527983, 1)]) (.cons p2 (.cons p527983 .nil)) (by decide +kernel)
private theorem p12637807073 : Nat.Prime 12637807073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (17, 1), (2111933, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p2111933 .nil)))) (by decide +kernel)
private theorem row28103 : Covered 28103 28104 :=
  one (certified_pair (j:=28103) (d:=351) p12637806371 p12637807073 (by decide +kernel))
private theorem p7978981 : Nat.Prime 7978981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p1873 .nil))))) (by decide +kernel)
private theorem p1053225493 : Nat.Prime 1053225493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (7978981, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7978981 .nil)))) (by decide +kernel)
private theorem p12638705917 : Nat.Prime 12638705917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1053225493, 1)]) (.cons p2 (.cons p3 (.cons p1053225493 .nil))) (by decide +kernel)
private theorem p9371 : Nat.Prime 9371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p12538399 : Nat.Prime 12538399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (223, 1), (9371, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p9371 .nil)))) (by decide +kernel)
private theorem p351075173 : Nat.Prime 351075173 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (12538399, 1)]) (.cons p2 (.cons p7 (.cons p12538399 .nil))) (by decide +kernel)
private theorem p702150347 : Nat.Prime 702150347 :=
  certified_prime (a:=2) (f:=[(2, 1), (351075173, 1)]) (.cons p2 (.cons p351075173 .nil)) (by decide +kernel)
private theorem p12638706247 : Nat.Prime 12638706247 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (702150347, 1)]) (.cons p2 (.cons p3 (.cons p702150347 .nil))) (by decide +kernel)
private theorem row28104 : Covered 28104 28105 :=
  one (certified_pair (j:=28104) (d:=165) p12638705917 p12638706247 (by decide +kernel))
private theorem p12639605441 : Nat.Prime 12639605441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (11, 1), (73, 1), (7027, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p73 (.cons p7027 .nil)))))) (by decide +kernel)
private theorem p8171 : Nat.Prime 8171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p70313 : Nat.Prime 70313 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p12639605507 : Nat.Prime 12639605507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (8171, 1), (70313, 1)]) (.cons p2 (.cons p11 (.cons p8171 (.cons p70313 .nil)))) (by decide +kernel)
private theorem row28105 : Covered 28105 28106 :=
  one (certified_pair (j:=28105) (d:=33) p12639605441 p12639605507 (by decide +kernel))
private theorem p56209 : Nat.Prime 56209 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p12640504757 : Nat.Prime 12640504757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (269, 1), (56209, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p269 (.cons p56209 .nil))))) (by decide +kernel)
private theorem p368227 : Nat.Prime 368227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (2273, 1)]) (.cons p2 (.cons p3 (.cons p2273 .nil))) (by decide +kernel)
private theorem p1472909 : Nat.Prime 1472909 :=
  certified_prime (a:=2) (f:=[(2, 2), (368227, 1)]) (.cons p2 (.cons p368227 .nil)) (by decide +kernel)
private theorem p12640505039 : Nat.Prime 12640505039 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (7, 1), (613, 1), (1472909, 1)]) (.cons p2 (.cons p7 (.cons p613 (.cons p1472909 .nil)))) (by decide +kernel)
private theorem row28106 : Covered 28106 28107 :=
  one (certified_pair (j:=28106) (d:=141) p12640504757 p12640505039 (by decide +kernel))
private theorem p14621 : Nat.Prime 14621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12641404327 : Nat.Prime 12641404327 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (4969, 1), (14621, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p4969 (.cons p14621 .nil))))) (by decide +kernel)
private theorem p19153643 : Nat.Prime 19153643 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (41, 1), (59, 1), (107, 1)]) (.cons p2 (.cons p37 (.cons p41 (.cons p59 (.cons p107 .nil))))) (by decide +kernel)
private theorem p12641404381 : Nat.Prime 12641404381 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (19153643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19153643 .nil))))) (by decide +kernel)
private theorem row28107 : Covered 28107 28108 :=
  one (certified_pair (j:=28107) (d:=27) p12641404327 p12641404381 (by decide +kernel))
private theorem p19717 : Nat.Prime 19717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p12642303797 : Nat.Prime 12642303797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (157, 1), (1021, 1), (19717, 1)]) (.cons p2 (.cons p157 (.cons p1021 (.cons p19717 .nil)))) (by decide +kernel)
private theorem p37309 : Nat.Prime 37309 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (3109, 1)]) (.cons p2 (.cons p3 (.cons p3109 .nil))) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10589 : Nat.Prime 10589 :=
  certified_prime (a:=2) (f:=[(2, 2), (2647, 1)]) (.cons p2 (.cons p2647 .nil)) (by decide +kernel)
private theorem p84713 : Nat.Prime 84713 :=
  certified_prime (a:=3) (f:=[(2, 3), (10589, 1)]) (.cons p2 (.cons p10589 .nil)) (by decide +kernel)
private theorem p169427 : Nat.Prime 169427 :=
  certified_prime (a:=2) (f:=[(2, 1), (84713, 1)]) (.cons p2 (.cons p84713 .nil)) (by decide +kernel)
private theorem p12642303887 : Nat.Prime 12642303887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37309, 1), (169427, 1)]) (.cons p2 (.cons p37309 (.cons p169427 .nil))) (by decide +kernel)
private theorem row28108 : Covered 28108 28109 :=
  one (certified_pair (j:=28108) (d:=45) p12642303797 p12642303887 (by decide +kernel))
private theorem p93371 : Nat.Prime 93371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (9337, 1)]) (.cons p2 (.cons p5 (.cons p9337 .nil))) (by decide +kernel)
private theorem p560227 : Nat.Prime 560227 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (93371, 1)]) (.cons p2 (.cons p3 (.cons p93371 .nil))) (by decide +kernel)
private theorem p486277037 : Nat.Prime 486277037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (560227, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p560227 .nil)))) (by decide +kernel)
private theorem p12643202963 : Nat.Prime 12643202963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (486277037, 1)]) (.cons p2 (.cons p13 (.cons p486277037 .nil))) (by decide +kernel)
private theorem p14367277 : Nat.Prime 14367277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (71, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p71 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p12643203761 : Nat.Prime 12643203761 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (14367277, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p14367277 .nil)))) (by decide +kernel)
private theorem row28109 : Covered 28109 28110 :=
  one (certified_pair (j:=28109) (d:=399) p12643202963 p12643203761 (by decide +kernel))
private theorem p305413 : Nat.Prime 305413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p821 .nil)))) (by decide +kernel)
private theorem p3664957 : Nat.Prime 3664957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (305413, 1)]) (.cons p2 (.cons p3 (.cons p305413 .nil))) (by decide +kernel)
private theorem p12644101651 : Nat.Prime 12644101651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (23, 1), (3664957, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p3664957 .nil))))) (by decide +kernel)
private theorem p22613 : Nat.Prime 22613 :=
  certified_prime (a:=2) (f:=[(2, 2), (5653, 1)]) (.cons p2 (.cons p5653 .nil)) (by decide +kernel)
private theorem p12644104177 : Nat.Prime 12644104177 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 2), (11, 1), (353, 1), (22613, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p353 (.cons p22613 .nil))))) (by decide +kernel)
private theorem row28110 : Covered 28110 28111 :=
  one (certified_pair (j:=28110) (d:=1263) p12644101651 p12644104177 (by decide +kernel))
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p98789081 : Nat.Prime 98789081 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (29, 1), (6551, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p6551 .nil))))) (by decide +kernel)
private theorem p12645002369 : Nat.Prime 12645002369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (98789081, 1)]) (.cons p2 (.cons p98789081 .nil)) (by decide +kernel)
private theorem p2119511 : Nat.Prime 2119511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (181, 1), (1171, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p12645002627 : Nat.Prime 12645002627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (157, 1), (2119511, 1)]) (.cons p2 (.cons p19 (.cons p157 (.cons p2119511 .nil)))) (by decide +kernel)
private theorem row28111 : Covered 28111 28112 :=
  one (certified_pair (j:=28111) (d:=129) p12645002369 p12645002627 (by decide +kernel))
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p12645901577 : Nat.Prime 12645901577 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (7, 2), (11, 1), (643, 1), (4561, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p643 (.cons p4561 .nil))))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p12645902651 : Nat.Prime 12645902651 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (41, 1), (1997, 1), (3089, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1997 (.cons p3089 .nil))))) (by decide +kernel)
private theorem row28112 : Covered 28112 28113 :=
  one (certified_pair (j:=28112) (d:=537) p12645901577 p12645902651 (by decide +kernel))
private theorem p63649 : Nat.Prime 63649 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1053900143 : Nat.Prime 1053900143 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (487, 1), (63649, 1)]) (.cons p2 (.cons p17 (.cons p487 (.cons p63649 .nil)))) (by decide +kernel)
private theorem p2107800287 : Nat.Prime 2107800287 :=
  certified_prime (a:=5) (f:=[(2, 1), (1053900143, 1)]) (.cons p2 (.cons p1053900143 .nil)) (by decide +kernel)
private theorem p12646801723 : Nat.Prime 12646801723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2107800287, 1)]) (.cons p2 (.cons p3 (.cons p2107800287 .nil))) (by decide +kernel)
private theorem p12646801801 : Nat.Prime 12646801801 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 2), (5, 2), (97, 1), (113, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p113 (.cons p641 .nil)))))) (by decide +kernel)
private theorem row28113 : Covered 28113 28114 :=
  one (certified_pair (j:=28113) (d:=39) p12646801723 p12646801801 (by decide +kernel))
private theorem p21341 : Nat.Prime 21341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p332834237 : Nat.Prime 332834237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (557, 1), (21341, 1)]) (.cons p2 (.cons p7 (.cons p557 (.cons p21341 .nil)))) (by decide +kernel)
private theorem p12647701007 : Nat.Prime 12647701007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (332834237, 1)]) (.cons p2 (.cons p19 (.cons p332834237 .nil))) (by decide +kernel)
private theorem p6756251 : Nat.Prime 6756251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 5), (23, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3161925469 : Nat.Prime 3161925469 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (13, 1), (6756251, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6756251 .nil)))) (by decide +kernel)
private theorem p12647701877 : Nat.Prime 12647701877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3161925469, 1)]) (.cons p2 (.cons p3161925469 .nil)) (by decide +kernel)
private theorem row28114 : Covered 28114 28115 :=
  one (certified_pair (j:=28114) (d:=435) p12647701007 p12647701877 (by decide +kernel))
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p903471509 : Nat.Prime 903471509 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1823, 1), (6521, 1)]) (.cons p2 (.cons p19 (.cons p1823 (.cons p6521 .nil)))) (by decide +kernel)
private theorem p12648601127 : Nat.Prime 12648601127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (903471509, 1)]) (.cons p2 (.cons p7 (.cons p903471509 .nil))) (by decide +kernel)
private theorem p15919 : Nat.Prime 15919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 .nil)))) (by decide +kernel)
private theorem p24324233 : Nat.Prime 24324233 :=
  certified_prime (a:=3) (f:=[(2, 3), (191, 1), (15919, 1)]) (.cons p2 (.cons p191 (.cons p15919 .nil))) (by decide +kernel)
private theorem p632430059 : Nat.Prime 632430059 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (24324233, 1)]) (.cons p2 (.cons p13 (.cons p24324233 .nil))) (by decide +kernel)
private theorem p12648601181 : Nat.Prime 12648601181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (632430059, 1)]) (.cons p2 (.cons p5 (.cons p632430059 .nil))) (by decide +kernel)
private theorem row28115 : Covered 28115 28116 :=
  one (certified_pair (j:=28115) (d:=27) p12648601127 p12648601181 (by decide +kernel))
private theorem p31943183 : Nat.Prime 31943183 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (41, 1), (16937, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p16937 .nil)))) (by decide +kernel)
private theorem p12649500469 : Nat.Prime 12649500469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (31943183, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31943183 .nil)))) (by decide +kernel)
private theorem p27379873 : Nat.Prime 27379873 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (13, 1), (71, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 (.cons p103 .nil))))) (by decide +kernel)
private theorem p12649501327 : Nat.Prime 12649501327 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (27379873, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p27379873 .nil))))) (by decide +kernel)
private theorem row28116 : Covered 28116 28117 :=
  one (certified_pair (j:=28116) (d:=429) p12649500469 p12649501327 (by decide +kernel))
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p12650400401 : Nat.Prime 12650400401 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (5, 2), (11, 1), (17, 1), (53, 1), (3191, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p53 (.cons p3191 .nil)))))) (by decide +kernel)
private theorem p29761 : Nat.Prime 29761 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p178567 : Nat.Prime 178567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (29761, 1)]) (.cons p2 (.cons p3 (.cons p29761 .nil))) (by decide +kernel)
private theorem p31784927 : Nat.Prime 31784927 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (178567, 1)]) (.cons p2 (.cons p89 (.cons p178567 .nil))) (by decide +kernel)
private theorem p12650400947 : Nat.Prime 12650400947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (199, 1), (31784927, 1)]) (.cons p2 (.cons p199 (.cons p31784927 .nil))) (by decide +kernel)
private theorem row28117 : Covered 28117 28118 :=
  one (certified_pair (j:=28117) (d:=273) p12650400401 p12650400947 (by decide +kernel))
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p12651299501 : Nat.Prime 12651299501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (23, 2), (6833, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p6833 .nil))))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p46681 : Nat.Prime 46681 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p389 .nil)))) (by decide +kernel)
private theorem p3547757 : Nat.Prime 3547757 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (46681, 1)]) (.cons p2 (.cons p19 (.cons p46681 .nil))) (by decide +kernel)
private theorem p12651301463 : Nat.Prime 12651301463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1783, 1), (3547757, 1)]) (.cons p2 (.cons p1783 (.cons p3547757 .nil))) (by decide +kernel)
private theorem row28118 : Covered 28118 28119 :=
  one (certified_pair (j:=28118) (d:=981) p12651299501 p12651301463 (by decide +kernel))
private theorem p81439 : Nat.Prime 81439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p12652200163 : Nat.Prime 12652200163 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (137, 1), (81439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 (.cons p81439 .nil))))) (by decide +kernel)
private theorem p26358751 : Nat.Prime 26358751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 4), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 .nil))))) (by decide +kernel)
private theorem p12652200481 : Nat.Prime 12652200481 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (26358751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p26358751 .nil)))) (by decide +kernel)
private theorem row28119 : Covered 28119 28120 :=
  one (certified_pair (j:=28119) (d:=159) p12652200163 p12652200481 (by decide +kernel))
private theorem p102107 : Nat.Prime 102107 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2687, 1)]) (.cons p2 (.cons p19 (.cons p2687 .nil))) (by decide +kernel)
private theorem p12653099441 : Nat.Prime 12653099441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (1549, 1), (102107, 1)]) (.cons p2 (.cons p5 (.cons p1549 (.cons p102107 .nil)))) (by decide +kernel)
private theorem p71892619 : Nat.Prime 71892619 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (23, 1), (3917, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 (.cons p3917 .nil)))))) (by decide +kernel)
private theorem p6326550473 : Nat.Prime 6326550473 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (71892619, 1)]) (.cons p2 (.cons p11 (.cons p71892619 .nil))) (by decide +kernel)
private theorem p12653100947 : Nat.Prime 12653100947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6326550473, 1)]) (.cons p2 (.cons p6326550473 .nil)) (by decide +kernel)
private theorem row28120 : Covered 28120 28121 :=
  one (certified_pair (j:=28120) (d:=753) p12653099441 p12653100947 (by decide +kernel))
private theorem p1015081 : Nat.Prime 1015081 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p769 .nil))))) (by decide +kernel)
private theorem p12653999747 : Nat.Prime 12653999747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (271, 1), (1015081, 1)]) (.cons p2 (.cons p23 (.cons p271 (.cons p1015081 .nil)))) (by decide +kernel)
private theorem p10177 : Nat.Prime 10177 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p197718757 : Nat.Prime 197718757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1619, 1), (10177, 1)]) (.cons p2 (.cons p3 (.cons p1619 (.cons p10177 .nil)))) (by decide +kernel)
private theorem p12654000449 : Nat.Prime 12654000449 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (197718757, 1)]) (.cons p2 (.cons p197718757 .nil)) (by decide +kernel)
private theorem row28121 : Covered 28121 28122 :=
  one (certified_pair (j:=28121) (d:=351) p12653999747 p12654000449 (by decide +kernel))
private theorem p47353 : Nat.Prime 47353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p1973 .nil))) (by decide +kernel)
private theorem p12654899839 : Nat.Prime 12654899839 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (101, 1), (47353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p47353 .nil))))) (by decide +kernel)
private theorem p77491 : Nat.Prime 77491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 .nil))))) (by decide +kernel)
private theorem p12654900229 : Nat.Prime 12654900229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (439, 1), (77491, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p439 (.cons p77491 .nil))))) (by decide +kernel)
private theorem row28122 : Covered 28122 28123 :=
  one (certified_pair (j:=28122) (d:=195) p12654899839 p12654900229 (by decide +kernel))
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p2740537 : Nat.Prime 2740537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (2239, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2239 .nil)))) (by decide +kernel)
private theorem p12655799867 : Nat.Prime 12655799867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2309, 1), (2740537, 1)]) (.cons p2 (.cons p2309 (.cons p2740537 .nil))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p12655800137 : Nat.Prime 12655800137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (1877, 1), (6337, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1877 (.cons p6337 .nil))))) (by decide +kernel)
private theorem row28123 : Covered 28123 28124 :=
  one (certified_pair (j:=28123) (d:=135) p12655799867 p12655800137 (by decide +kernel))
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p12656699711 : Nat.Prime 12656699711 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (19, 2), (1609, 1), (2179, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1609 (.cons p2179 .nil))))) (by decide +kernel)
private theorem p150503 : Nat.Prime 150503 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (6841, 1)]) (.cons p2 (.cons p11 (.cons p6841 .nil))) (by decide +kernel)
private theorem p3164175073 : Nat.Prime 3164175073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (73, 1), (150503, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p150503 .nil)))) (by decide +kernel)
private theorem p12656700293 : Nat.Prime 12656700293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3164175073, 1)]) (.cons p2 (.cons p3164175073 .nil)) (by decide +kernel)
private theorem row28124 : Covered 28124 28125 :=
  one (certified_pair (j:=28124) (d:=291) p12656699711 p12656700293 (by decide +kernel))
private theorem p6959 : Nat.Prime 6959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p12657599839 : Nat.Prime 12657599839 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 3), (13, 1), (2591, 1), (6959, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2591 (.cons p6959 .nil))))) (by decide +kernel)
private theorem p12657600229 : Nat.Prime 12657600229 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (13, 1), (43, 1), (97, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p43 (.cons p97 (.cons p397 .nil))))))) (by decide +kernel)
private theorem row28125 : Covered 28125 28126 :=
  one (certified_pair (j:=28125) (d:=195) p12657599839 p12657600229 (by decide +kernel))
private theorem p19207 : Nat.Prime 19207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p76829 : Nat.Prime 76829 :=
  certified_prime (a:=2) (f:=[(2, 2), (19207, 1)]) (.cons p2 (.cons p19207 .nil)) (by decide +kernel)
private theorem p12658499699 : Nat.Prime 12658499699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (6337, 1), (76829, 1)]) (.cons p2 (.cons p13 (.cons p6337 (.cons p76829 .nil)))) (by decide +kernel)
private theorem p3731869 : Nat.Prime 3731869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (59, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p251 .nil))))) (by decide +kernel)
private theorem p14927477 : Nat.Prime 14927477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3731869, 1)]) (.cons p2 (.cons p3731869 .nil)) (by decide +kernel)
private theorem p12658500497 : Nat.Prime 12658500497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (53, 1), (14927477, 1)]) (.cons p2 (.cons p53 (.cons p14927477 .nil))) (by decide +kernel)
private theorem row28126 : Covered 28126 28127 :=
  one (certified_pair (j:=28126) (d:=399) p12658499699 p12658500497 (by decide +kernel))
private theorem p14153 : Nat.Prime 14153 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p28307 : Nat.Prime 28307 :=
  certified_prime (a:=2) (f:=[(2, 1), (14153, 1)]) (.cons p2 (.cons p14153 .nil)) (by decide +kernel)
private theorem p12659399927 : Nat.Prime 12659399927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (311, 1), (719, 1), (28307, 1)]) (.cons p2 (.cons p311 (.cons p719 (.cons p28307 .nil)))) (by decide +kernel)
private theorem p18121 : Nat.Prime 18121 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p181211 : Nat.Prime 181211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (18121, 1)]) (.cons p2 (.cons p5 (.cons p18121 .nil))) (by decide +kernel)
private theorem p12659400461 : Nat.Prime 12659400461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (499, 1), (181211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p499 (.cons p181211 .nil))))) (by decide +kernel)
private theorem row28127 : Covered 28127 28128 :=
  one (certified_pair (j:=28127) (d:=267) p12659399927 p12659400461 (by decide +kernel))
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p34739 : Nat.Prime 34739 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (1579, 1)]) (.cons p2 (.cons p11 (.cons p1579 .nil))) (by decide +kernel)
private theorem p694781 : Nat.Prime 694781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (34739, 1)]) (.cons p2 (.cons p5 (.cons p34739 .nil))) (by decide +kernel)
private theorem p12660299383 : Nat.Prime 12660299383 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (3037, 1), (694781, 1)]) (.cons p2 (.cons p3 (.cons p3037 (.cons p694781 .nil)))) (by decide +kernel)
private theorem p12660301261 : Nat.Prime 12660301261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (179, 1), (613, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 (.cons p613 (.cons p641 .nil)))))) (by decide +kernel)
private theorem row28128 : Covered 28128 28129 :=
  one (certified_pair (j:=28128) (d:=939) p12660299383 p12660301261 (by decide +kernel))
private theorem p8578049 : Nat.Prime 8578049 :=
  certified_prime (a:=3) (f:=[(2, 10), (8377, 1)]) (.cons p2 (.cons p8377 .nil)) (by decide +kernel)
private theorem p154404883 : Nat.Prime 154404883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (8578049, 1)]) (.cons p2 (.cons p3 (.cons p8578049 .nil))) (by decide +kernel)
private theorem p12661200407 : Nat.Prime 12661200407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (154404883, 1)]) (.cons p2 (.cons p41 (.cons p154404883 .nil))) (by decide +kernel)
private theorem p17683241 : Nat.Prime 17683241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (653, 1), (677, 1)]) (.cons p2 (.cons p5 (.cons p653 (.cons p677 .nil)))) (by decide +kernel)
private theorem p12661200557 : Nat.Prime 12661200557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (179, 1), (17683241, 1)]) (.cons p2 (.cons p179 (.cons p17683241 .nil))) (by decide +kernel)
private theorem row28129 : Covered 28129 28130 :=
  one (certified_pair (j:=28129) (d:=75) p12661200407 p12661200557 (by decide +kernel))
private theorem p56237 : Nat.Prime 56237 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (827, 1)]) (.cons p2 (.cons p17 (.cons p827 .nil))) (by decide +kernel)
private theorem p9785239 : Nat.Prime 9785239 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (29, 1), (56237, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p56237 .nil)))) (by decide +kernel)
private theorem p12662099267 : Nat.Prime 12662099267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (647, 1), (9785239, 1)]) (.cons p2 (.cons p647 (.cons p9785239 .nil))) (by decide +kernel)
private theorem p18353 : Nat.Prime 18353 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (37, 1)]) (.cons p2 (.cons p31 (.cons p37 .nil))) (by decide +kernel)
private theorem p39569069 : Nat.Prime 39569069 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (18353, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p18353 .nil)))) (by decide +kernel)
private theorem p12662102081 : Nat.Prime 12662102081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (39569069, 1)]) (.cons p2 (.cons p5 (.cons p39569069 .nil))) (by decide +kernel)
private theorem row28130 : Covered 28130 28131 :=
  one (certified_pair (j:=28130) (d:=1407) p12662099267 p12662102081 (by decide +kernel))
private theorem p4378631 : Nat.Prime 4378631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (173, 1), (2531, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p2531 .nil)))) (by decide +kernel)
private theorem p12663000853 : Nat.Prime 12663000853 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (241, 1), (4378631, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p4378631 .nil)))) (by decide +kernel)
private theorem p7109 : Nat.Prime 7109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1777, 1)]) (.cons p2 (.cons p1777 .nil)) (by decide +kernel)
private theorem p56873 : Nat.Prime 56873 :=
  certified_prime (a:=3) (f:=[(2, 3), (7109, 1)]) (.cons p2 (.cons p7109 .nil)) (by decide +kernel)
private theorem p12663000943 : Nat.Prime 12663000943 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (863, 1), (56873, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p863 (.cons p56873 .nil))))) (by decide +kernel)
private theorem row28131 : Covered 28131 28132 :=
  one (certified_pair (j:=28131) (d:=45) p12663000853 p12663000943 (by decide +kernel))
private theorem p4877 : Nat.Prime 4877 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p1298329 : Nat.Prime 1298329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p12663901067 : Nat.Prime 12663901067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4877, 1), (1298329, 1)]) (.cons p2 (.cons p4877 (.cons p1298329 .nil))) (by decide +kernel)
private theorem p35099 : Nat.Prime 35099 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (109, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p109 .nil)))) (by decide +kernel)
private theorem p70199 : Nat.Prime 70199 :=
  certified_prime (a:=17) (f:=[(2, 1), (35099, 1)]) (.cons p2 (.cons p35099 .nil)) (by decide +kernel)
private theorem p7721891 : Nat.Prime 7721891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (70199, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p70199 .nil)))) (by decide +kernel)
private theorem p12663901241 : Nat.Prime 12663901241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (7721891, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p7721891 .nil)))) (by decide +kernel)
private theorem row28132 : Covered 28132 28133 :=
  one (certified_pair (j:=28132) (d:=87) p12663901067 p12663901241 (by decide +kernel))
private theorem p88471 : Nat.Prime 88471 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p983 .nil)))) (by decide +kernel)
private theorem p12664800593 : Nat.Prime 12664800593 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (23, 1), (389, 1), (88471, 1)]) (.cons p2 (.cons p23 (.cons p389 (.cons p88471 .nil)))) (by decide +kernel)
private theorem p1064269 : Nat.Prime 1064269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (17, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p47 .nil))))) (by decide +kernel)
private theorem p10642691 : Nat.Prime 10642691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1064269, 1)]) (.cons p2 (.cons p5 (.cons p1064269 .nil))) (by decide +kernel)
private theorem p12664802291 : Nat.Prime 12664802291 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (10642691, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p10642691 .nil))))) (by decide +kernel)
private theorem row28133 : Covered 28133 28134 :=
  one (certified_pair (j:=28133) (d:=849) p12664800593 p12664802291 (by decide +kernel))
private theorem p939871 : Nat.Prime 939871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (59, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12665701597 : Nat.Prime 12665701597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1123, 1), (939871, 1)]) (.cons p2 (.cons p3 (.cons p1123 (.cons p939871 .nil)))) (by decide +kernel)
private theorem p19267 : Nat.Prime 19267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p12665701927 : Nat.Prime 12665701927 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (59, 1), (619, 1), (19267, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p619 (.cons p19267 .nil))))) (by decide +kernel)
private theorem row28134 : Covered 28134 28135 :=
  one (certified_pair (j:=28134) (d:=165) p12665701597 p12665701927 (by decide +kernel))
private theorem p113557 : Nat.Prime 113557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (9463, 1)]) (.cons p2 (.cons p3 (.cons p9463 .nil))) (by decide +kernel)
private theorem p12666602009 : Nat.Prime 12666602009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (73, 1), (191, 1), (113557, 1)]) (.cons p2 (.cons p73 (.cons p191 (.cons p113557 .nil)))) (by decide +kernel)
private theorem p251701 : Nat.Prime 251701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p839 .nil)))) (by decide +kernel)
private theorem p11578247 : Nat.Prime 11578247 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (251701, 1)]) (.cons p2 (.cons p23 (.cons p251701 .nil))) (by decide +kernel)
private theorem p12666602219 : Nat.Prime 12666602219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (547, 1), (11578247, 1)]) (.cons p2 (.cons p547 (.cons p11578247 .nil))) (by decide +kernel)
private theorem row28135 : Covered 28135 28136 :=
  one (certified_pair (j:=28135) (d:=105) p12666602009 p12666602219 (by decide +kernel))
private theorem p12667502123 : Nat.Prime 12667502123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (29, 1), (53, 1), (19717, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p29 (.cons p53 (.cons p19717 .nil)))))) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p12667502873 : Nat.Prime 12667502873 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (971, 1), (1277, 2)]) (.cons p2 (.cons p971 (.cons p1277 .nil))) (by decide +kernel)
private theorem row28136 : Covered 28136 28137 :=
  one (certified_pair (j:=28136) (d:=375) p12667502123 p12667502873 (by decide +kernel))
private theorem p703800131 : Nat.Prime 703800131 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (11, 2), (29, 1), (31, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p31 (.cons p647 .nil)))))) (by decide +kernel)
private theorem p12668402359 : Nat.Prime 12668402359 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (703800131, 1)]) (.cons p2 (.cons p3 (.cons p703800131 .nil))) (by decide +kernel)
private theorem p99679 : Nat.Prime 99679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p449 .nil)))) (by decide +kernel)
private theorem p12668403469 : Nat.Prime 12668403469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (89, 1), (99679, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p89 (.cons p99679 .nil)))))) (by decide +kernel)
private theorem row28137 : Covered 28137 28138 :=
  one (certified_pair (j:=28137) (d:=555) p12668402359 p12668403469 (by decide +kernel))
private theorem p3732853 : Nat.Prime 3732853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (277, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p1123 .nil)))) (by decide +kernel)
private theorem p12669303083 : Nat.Prime 12669303083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1697, 1), (3732853, 1)]) (.cons p2 (.cons p1697 (.cons p3732853 .nil))) (by decide +kernel)
private theorem p54779 : Nat.Prime 54779 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (449, 1)]) (.cons p2 (.cons p61 (.cons p449 .nil))) (by decide +kernel)
private theorem p766907 : Nat.Prime 766907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (54779, 1)]) (.cons p2 (.cons p7 (.cons p54779 .nil))) (by decide +kernel)
private theorem p12669303641 : Nat.Prime 12669303641 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (59, 1), (766907, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p766907 .nil))))) (by decide +kernel)
private theorem row28138 : Covered 28138 28139 :=
  one (certified_pair (j:=28138) (d:=279) p12669303083 p12669303641 (by decide +kernel))
private theorem p6163 : Nat.Prime 6163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p41117 : Nat.Prime 41117 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (541, 1)]) (.cons p2 (.cons p19 (.cons p541 .nil))) (by decide +kernel)
private theorem p12670203551 : Nat.Prime 12670203551 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 2), (6163, 1), (41117, 1)]) (.cons p2 (.cons p5 (.cons p6163 (.cons p41117 .nil)))) (by decide +kernel)
private theorem p24071 : Nat.Prime 24071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (29, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p83 .nil)))) (by decide +kernel)
private theorem p3167551033 : Nat.Prime 3167551033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (5483, 1), (24071, 1)]) (.cons p2 (.cons p3 (.cons p5483 (.cons p24071 .nil)))) (by decide +kernel)
private theorem p12670204133 : Nat.Prime 12670204133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3167551033, 1)]) (.cons p2 (.cons p3167551033 .nil)) (by decide +kernel)
private theorem row28139 : Covered 28139 28140 :=
  one (certified_pair (j:=28139) (d:=291) p12670203551 p12670204133 (by decide +kernel))
private theorem p18757 : Nat.Prime 18757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (521, 1)]) (.cons p2 (.cons p3 (.cons p521 .nil))) (by decide +kernel)
private theorem p140790043 : Nat.Prime 140790043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (139, 1), (18757, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p18757 .nil)))) (by decide +kernel)
private theorem p12671103871 : Nat.Prime 12671103871 :=
  certified_prime_with_fuel (fuel:=34) (a:=33) (f:=[(2, 1), (3, 2), (5, 1), (140790043, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p140790043 .nil)))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p4777943 : Nat.Prime 4777943 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (151, 1), (1217, 1)]) (.cons p2 (.cons p13 (.cons p151 (.cons p1217 .nil)))) (by decide +kernel)
private theorem p12671104837 : Nat.Prime 12671104837 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (4777943, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p4777943 .nil))))) (by decide +kernel)
private theorem row28140 : Covered 28140 28141 :=
  one (certified_pair (j:=28140) (d:=483) p12671103871 p12671104837 (by decide +kernel))
private theorem p343601 : Nat.Prime 343601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (859, 1)]) (.cons p2 (.cons p5 (.cons p859 .nil))) (by decide +kernel)
private theorem p1584000611 : Nat.Prime 1584000611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (461, 1), (343601, 1)]) (.cons p2 (.cons p5 (.cons p461 (.cons p343601 .nil)))) (by decide +kernel)
private theorem p12672004889 : Nat.Prime 12672004889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1584000611, 1)]) (.cons p2 (.cons p1584000611 .nil)) (by decide +kernel)
private theorem p6737 : Nat.Prime 6737 :=
  certified_prime (a:=3) (f:=[(2, 4), (421, 1)]) (.cons p2 (.cons p421 .nil)) (by decide +kernel)
private theorem p2923859 : Nat.Prime 2923859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (6737, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p6737 .nil)))) (by decide +kernel)
private theorem p12672004907 : Nat.Prime 12672004907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (197, 1), (2923859, 1)]) (.cons p2 (.cons p11 (.cons p197 (.cons p2923859 .nil)))) (by decide +kernel)
private theorem row28141 : Covered 28141 28142 :=
  one (certified_pair (j:=28141) (d:=9) p12672004889 p12672004907 (by decide +kernel))
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p24019 : Nat.Prime 24019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p4003 .nil))) (by decide +kernel)
private theorem p12672904781 : Nat.Prime 12672904781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (31, 1), (37, 1), (24019, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 (.cons p37 (.cons p24019 .nil)))))) (by decide +kernel)
private theorem p63589 : Nat.Prime 63589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p757 .nil)))) (by decide +kernel)
private theorem p12672906167 : Nat.Prime 12672906167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (251, 1), (397, 1), (63589, 1)]) (.cons p2 (.cons p251 (.cons p397 (.cons p63589 .nil)))) (by decide +kernel)
private theorem row28142 : Covered 28142 28143 :=
  one (certified_pair (j:=28142) (d:=693) p12672904781 p12672906167 (by decide +kernel))
private theorem p43108183 : Nat.Prime 43108183 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (13, 2), (37, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p383 .nil))))) (by decide +kernel)
private theorem p12673805803 : Nat.Prime 12673805803 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (43108183, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43108183 .nil)))) (by decide +kernel)
private theorem p5558687 : Nat.Prime 5558687 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (61, 1), (283, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p61 (.cons p283 .nil))))) (by decide +kernel)
private theorem p12673806361 : Nat.Prime 12673806361 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (5558687, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p5558687 .nil))))) (by decide +kernel)
private theorem row28143 : Covered 28143 28144 :=
  one (certified_pair (j:=28143) (d:=279) p12673805803 p12673806361 (by decide +kernel))
private theorem p600697 : Nat.Prime 600697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 6), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p12674706701 : Nat.Prime 12674706701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (211, 1), (600697, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p600697 .nil)))) (by decide +kernel)
private theorem p283411 : Nat.Prime 283411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p67 .nil))))) (by decide +kernel)
private theorem p12674706743 : Nat.Prime 12674706743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 1), (379, 1), (283411, 1)]) (.cons p2 (.cons p59 (.cons p379 (.cons p283411 .nil)))) (by decide +kernel)
private theorem row28144 : Covered 28144 28145 :=
  one (certified_pair (j:=28144) (d:=21) p12674706701 p12674706743 (by decide +kernel))
private theorem p75450041 : Nat.Prime 75450041 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (47, 1), (67, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p67 (.cons p599 .nil))))) (by decide +kernel)
private theorem p452700247 : Nat.Prime 452700247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (75450041, 1)]) (.cons p2 (.cons p3 (.cons p75450041 .nil))) (by decide +kernel)
private theorem p12675606917 : Nat.Prime 12675606917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (452700247, 1)]) (.cons p2 (.cons p7 (.cons p452700247 .nil))) (by decide +kernel)
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p2067799 : Nat.Prime 2067799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (4721, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p4721 .nil)))) (by decide +kernel)
private theorem p12675607871 : Nat.Prime 12675607871 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (613, 1), (2067799, 1)]) (.cons p2 (.cons p5 (.cons p613 (.cons p2067799 .nil)))) (by decide +kernel)
private theorem row28145 : Covered 28145 28146 :=
  one (certified_pair (j:=28145) (d:=477) p12675606917 p12675607871 (by decide +kernel))
private theorem p19531 : Nat.Prime 19531 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p429683 : Nat.Prime 429683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19531, 1)]) (.cons p2 (.cons p11 (.cons p19531 .nil))) (by decide +kernel)
private theorem p12676507867 : Nat.Prime 12676507867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (149, 1), (429683, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p149 (.cons p429683 .nil))))) (by decide +kernel)
private theorem p25153 : Nat.Prime 25153 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p12676508329 : Nat.Prime 12676508329 :=
  certified_prime_with_fuel (fuel:=34) (a:=37) (f:=[(2, 3), (3, 1), (11, 1), (23, 1), (83, 1), (25153, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p83 (.cons p25153 .nil)))))) (by decide +kernel)
private theorem row28146 : Covered 28146 28147 :=
  one (certified_pair (j:=28146) (d:=231) p12676507867 p12676508329 (by decide +kernel))
private theorem p12677408771 : Nat.Prime 12677408771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (31, 1), (797, 1), (3947, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 (.cons p797 (.cons p3947 .nil)))))) (by decide +kernel)
private theorem p149837 : Nat.Prime 149837 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (797, 1)]) (.cons p2 (.cons p47 (.cons p797 .nil))) (by decide +kernel)
private theorem p12677408897 : Nat.Prime 12677408897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (661, 1), (149837, 1)]) (.cons p2 (.cons p661 (.cons p149837 .nil))) (by decide +kernel)
private theorem row28147 : Covered 28147 28148 :=
  one (certified_pair (j:=28147) (d:=63) p12677408771 p12677408897 (by decide +kernel))
private theorem p14221 : Nat.Prime 14221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p3981881 : Nat.Prime 3981881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (14221, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p14221 .nil)))) (by decide +kernel)
private theorem p6339154553 : Nat.Prime 6339154553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (199, 1), (3981881, 1)]) (.cons p2 (.cons p199 (.cons p3981881 .nil))) (by decide +kernel)
private theorem p12678309107 : Nat.Prime 12678309107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6339154553, 1)]) (.cons p2 (.cons p6339154553 .nil)) (by decide +kernel)
private theorem p5700679 : Nat.Prime 5700679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (55889, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p55889 .nil)))) (by decide +kernel)
private theorem p12678310097 : Nat.Prime 12678310097 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (139, 1), (5700679, 1)]) (.cons p2 (.cons p139 (.cons p5700679 .nil))) (by decide +kernel)
private theorem row28148 : Covered 28148 28149 :=
  one (certified_pair (j:=28148) (d:=495) p12678309107 p12678310097 (by decide +kernel))
private theorem p234800179 : Nat.Prime 234800179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5569, 1), (7027, 1)]) (.cons p2 (.cons p3 (.cons p5569 (.cons p7027 .nil)))) (by decide +kernel)
private theorem p12679209667 : Nat.Prime 12679209667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (234800179, 1)]) (.cons p2 (.cons p3 (.cons p234800179 .nil))) (by decide +kernel)
private theorem p27817 : Nat.Prime 27817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 .nil)))) (by decide +kernel)
private theorem p12679211137 : Nat.Prime 12679211137 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 7), (3, 1), (1187, 1), (27817, 1)]) (.cons p2 (.cons p3 (.cons p1187 (.cons p27817 .nil)))) (by decide +kernel)
private theorem row28149 : Covered 28149 28150 :=
  one (certified_pair (j:=28149) (d:=735) p12679209667 p12679211137 (by decide +kernel))
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p592861 : Nat.Prime 592861 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (41, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p241 .nil))))) (by decide +kernel)
private theorem p12680111069 : Nat.Prime 12680111069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5347, 1), (592861, 1)]) (.cons p2 (.cons p5347 (.cons p592861 .nil))) (by decide +kernel)
private theorem p884371 : Nat.Prime 884371 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p719 .nil))))) (by decide +kernel)
private theorem p12680111399 : Nat.Prime 12680111399 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (67, 1), (107, 1), (884371, 1)]) (.cons p2 (.cons p67 (.cons p107 (.cons p884371 .nil)))) (by decide +kernel)
private theorem row28150 : Covered 28150 28151 :=
  one (certified_pair (j:=28150) (d:=165) p12680111069 p12680111399 (by decide +kernel))
private theorem p67967 : Nat.Prime 67967 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1999, 1)]) (.cons p2 (.cons p17 (.cons p1999 .nil))) (by decide +kernel)
private theorem p18758893 : Nat.Prime 18758893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (67967, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67967 .nil)))) (by decide +kernel)
private theorem p12681011669 : Nat.Prime 12681011669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 2), (18758893, 1)]) (.cons p2 (.cons p13 (.cons p18758893 .nil))) (by decide +kernel)
private theorem p49033 : Nat.Prime 49033 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p12681012527 : Nat.Prime 12681012527 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 3), (13, 1), (29, 1), (49033, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p49033 .nil))))) (by decide +kernel)
private theorem row28151 : Covered 28151 28152 :=
  one (certified_pair (j:=28151) (d:=429) p12681011669 p12681012527 (by decide +kernel))
private theorem p30097 : Nat.Prime 30097 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p12681912697 : Nat.Prime 12681912697 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (97, 1), (181, 1), (30097, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p181 (.cons p30097 .nil))))) (by decide +kernel)
private theorem p7573 : Nat.Prime 7573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p631 .nil))) (by decide +kernel)
private theorem p75731 : Nat.Prime 75731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7573, 1)]) (.cons p2 (.cons p5 (.cons p7573 .nil))) (by decide +kernel)
private theorem p422730443 : Nat.Prime 422730443 :=
  certified_prime (a:=2) (f:=[(2, 1), (2791, 1), (75731, 1)]) (.cons p2 (.cons p2791 (.cons p75731 .nil))) (by decide +kernel)
private theorem p12681913291 : Nat.Prime 12681913291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (422730443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p422730443 .nil)))) (by decide +kernel)
private theorem row28152 : Covered 28152 28153 :=
  one (certified_pair (j:=28152) (d:=297) p12681912697 p12681913291 (by decide +kernel))
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p947327 : Nat.Prime 947327 :=
  certified_prime (a:=5) (f:=[(2, 1), (263, 1), (1801, 1)]) (.cons p2 (.cons p263 (.cons p1801 .nil))) (by decide +kernel)
private theorem p12682813877 : Nat.Prime 12682813877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3347, 1), (947327, 1)]) (.cons p2 (.cons p3347 (.cons p947327 .nil))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p18637 : Nat.Prime 18637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p12682813967 : Nat.Prime 12682813967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (43, 1), (193, 1), (18637, 1)]) (.cons p2 (.cons p41 (.cons p43 (.cons p193 (.cons p18637 .nil))))) (by decide +kernel)
private theorem row28153 : Covered 28153 28154 :=
  one (certified_pair (j:=28153) (d:=45) p12682813877 p12682813967 (by decide +kernel))
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p53292919 : Nat.Prime 53292919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (383, 1), (3313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 (.cons p3313 .nil))))) (by decide +kernel)
private theorem p12683714723 : Nat.Prime 12683714723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (53292919, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p53292919 .nil)))) (by decide +kernel)
private theorem p60101 : Nat.Prime 60101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p12683715041 : Nat.Prime 12683715041 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 1), (1319, 1), (60101, 1)]) (.cons p2 (.cons p5 (.cons p1319 (.cons p60101 .nil)))) (by decide +kernel)
private theorem row28154 : Covered 28154 28155 :=
  one (certified_pair (j:=28154) (d:=159) p12683714723 p12683715041 (by decide +kernel))
private theorem p87671 : Nat.Prime 87671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p797 .nil)))) (by decide +kernel)
private theorem p526027 : Nat.Prime 526027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (87671, 1)]) (.cons p2 (.cons p3 (.cons p87671 .nil))) (by decide +kernel)
private theorem p12684615079 : Nat.Prime 12684615079 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (4019, 1), (526027, 1)]) (.cons p2 (.cons p3 (.cons p4019 (.cons p526027 .nil)))) (by decide +kernel)
private theorem p605413 : Nat.Prime 605413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (67, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p251 .nil)))) (by decide +kernel)
private theorem p3632479 : Nat.Prime 3632479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (605413, 1)]) (.cons p2 (.cons p3 (.cons p605413 .nil))) (by decide +kernel)
private theorem p12684616669 : Nat.Prime 12684616669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (97, 1), (3632479, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p3632479 .nil)))) (by decide +kernel)
private theorem row28155 : Covered 28155 28156 :=
  one (certified_pair (j:=28155) (d:=795) p12684615079 p12684616669 (by decide +kernel))
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p310129 : Nat.Prime 310129 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p71 .nil))))) (by decide +kernel)
private theorem p6342758309 : Nat.Prime 6342758309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5113, 1), (310129, 1)]) (.cons p2 (.cons p5113 (.cons p310129 .nil))) (by decide +kernel)
private theorem p12685516619 : Nat.Prime 12685516619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6342758309, 1)]) (.cons p2 (.cons p6342758309 .nil)) (by decide +kernel)
private theorem p57413 : Nat.Prime 57413 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (463, 1)]) (.cons p2 (.cons p31 (.cons p463 .nil))) (by decide +kernel)
private theorem p12685517177 : Nat.Prime 12685517177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (71, 1), (389, 1), (57413, 1)]) (.cons p2 (.cons p71 (.cons p389 (.cons p57413 .nil)))) (by decide +kernel)
private theorem row28156 : Covered 28156 28157 :=
  one (certified_pair (j:=28156) (d:=279) p12685516619 p12685517177 (by decide +kernel))
private theorem p11971 : Nat.Prime 11971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p622493 : Nat.Prime 622493 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (11971, 1)]) (.cons p2 (.cons p13 (.cons p11971 .nil))) (by decide +kernel)
private theorem p1244987 : Nat.Prime 1244987 :=
  certified_prime (a:=2) (f:=[(2, 1), (622493, 1)]) (.cons p2 (.cons p622493 .nil)) (by decide +kernel)
private theorem p12686417531 : Nat.Prime 12686417531 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1019, 1), (1244987, 1)]) (.cons p2 (.cons p5 (.cons p1019 (.cons p1244987 .nil)))) (by decide +kernel)
private theorem p25981 : Nat.Prime 25981 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p433 .nil)))) (by decide +kernel)
private theorem p12686418377 : Nat.Prime 12686418377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (67, 1), (911, 1), (25981, 1)]) (.cons p2 (.cons p67 (.cons p911 (.cons p25981 .nil)))) (by decide +kernel)
private theorem row28157 : Covered 28157 28158 :=
  one (certified_pair (j:=28157) (d:=423) p12686417531 p12686418377 (by decide +kernel))
private theorem p58661 : Nat.Prime 58661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p419 .nil)))) (by decide +kernel)
private theorem p12687318403 : Nat.Prime 12687318403 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (113, 1), (58661, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p113 (.cons p58661 .nil)))))) (by decide +kernel)
private theorem p12687319681 : Nat.Prime 12687319681 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 7), (3, 1), (5, 1), (7, 1), (241, 1), (3917, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p241 (.cons p3917 .nil)))))) (by decide +kernel)
private theorem row28158 : Covered 28158 28159 :=
  one (certified_pair (j:=28158) (d:=639) p12687318403 p12687319681 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8719 : Nat.Prime 8719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p1453 .nil))) (by decide +kernel)
private theorem p12688220123 : Nat.Prime 12688220123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (167, 1), (4357, 1), (8719, 1)]) (.cons p2 (.cons p167 (.cons p4357 (.cons p8719 .nil)))) (by decide +kernel)
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p14389 : Nat.Prime 14389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p12688220201 : Nat.Prime 12688220201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (4409, 1), (14389, 1)]) (.cons p2 (.cons p5 (.cons p4409 (.cons p14389 .nil)))) (by decide +kernel)
private theorem row28159 : Covered 28159 28160 :=
  one (certified_pair (j:=28159) (d:=39) p12688220123 p12688220201 (by decide +kernel))

theorem block27648 : Covered 27648 28160 :=
  (join (join (join (join (join (join (join (join (join row27648 row27649) (join row27650 row27651)) (join (join row27652 row27653) (join row27654 row27655))) (join (join (join row27656 row27657) (join row27658 row27659)) (join (join row27660 row27661) (join row27662 row27663)))) (join (join (join (join row27664 row27665) (join row27666 row27667)) (join (join row27668 row27669) (join row27670 row27671))) (join (join (join row27672 row27673) (join row27674 row27675)) (join (join row27676 row27677) (join row27678 row27679))))) (join (join (join (join (join row27680 row27681) (join row27682 row27683)) (join (join row27684 row27685) (join row27686 row27687))) (join (join (join row27688 row27689) (join row27690 row27691)) (join (join row27692 row27693) (join row27694 row27695)))) (join (join (join (join row27696 row27697) (join row27698 row27699)) (join (join row27700 row27701) (join row27702 row27703))) (join (join (join row27704 row27705) (join row27706 row27707)) (join (join row27708 row27709) (join row27710 row27711)))))) (join (join (join (join (join (join row27712 row27713) (join row27714 row27715)) (join (join row27716 row27717) (join row27718 row27719))) (join (join (join row27720 row27721) (join row27722 row27723)) (join (join row27724 row27725) (join row27726 row27727)))) (join (join (join (join row27728 row27729) (join row27730 row27731)) (join (join row27732 row27733) (join row27734 row27735))) (join (join (join row27736 row27737) (join row27738 row27739)) (join (join row27740 row27741) (join row27742 row27743))))) (join (join (join (join (join row27744 row27745) (join row27746 row27747)) (join (join row27748 row27749) (join row27750 row27751))) (join (join (join row27752 row27753) (join row27754 row27755)) (join (join row27756 row27757) (join row27758 row27759)))) (join (join (join (join row27760 row27761) (join row27762 row27763)) (join (join row27764 row27765) (join row27766 row27767))) (join (join (join row27768 row27769) (join row27770 row27771)) (join (join row27772 row27773) (join row27774 row27775))))))) (join (join (join (join (join (join (join row27776 row27777) (join row27778 row27779)) (join (join row27780 row27781) (join row27782 row27783))) (join (join (join row27784 row27785) (join row27786 row27787)) (join (join row27788 row27789) (join row27790 row27791)))) (join (join (join (join row27792 row27793) (join row27794 row27795)) (join (join row27796 row27797) (join row27798 row27799))) (join (join (join row27800 row27801) (join row27802 row27803)) (join (join row27804 row27805) (join row27806 row27807))))) (join (join (join (join (join row27808 row27809) (join row27810 row27811)) (join (join row27812 row27813) (join row27814 row27815))) (join (join (join row27816 row27817) (join row27818 row27819)) (join (join row27820 row27821) (join row27822 row27823)))) (join (join (join (join row27824 row27825) (join row27826 row27827)) (join (join row27828 row27829) (join row27830 row27831))) (join (join (join row27832 row27833) (join row27834 row27835)) (join (join row27836 row27837) (join row27838 row27839)))))) (join (join (join (join (join (join row27840 row27841) (join row27842 row27843)) (join (join row27844 row27845) (join row27846 row27847))) (join (join (join row27848 row27849) (join row27850 row27851)) (join (join row27852 row27853) (join row27854 row27855)))) (join (join (join (join row27856 row27857) (join row27858 row27859)) (join (join row27860 row27861) (join row27862 row27863))) (join (join (join row27864 row27865) (join row27866 row27867)) (join (join row27868 row27869) (join row27870 row27871))))) (join (join (join (join (join row27872 row27873) (join row27874 row27875)) (join (join row27876 row27877) (join row27878 row27879))) (join (join (join row27880 row27881) (join row27882 row27883)) (join (join row27884 row27885) (join row27886 row27887)))) (join (join (join (join row27888 row27889) (join row27890 row27891)) (join (join row27892 row27893) (join row27894 row27895))) (join (join (join row27896 row27897) (join row27898 row27899)) (join (join row27900 row27901) (join row27902 row27903)))))))) (join (join (join (join (join (join (join (join row27904 row27905) (join row27906 row27907)) (join (join row27908 row27909) (join row27910 row27911))) (join (join (join row27912 row27913) (join row27914 row27915)) (join (join row27916 row27917) (join row27918 row27919)))) (join (join (join (join row27920 row27921) (join row27922 row27923)) (join (join row27924 row27925) (join row27926 row27927))) (join (join (join row27928 row27929) (join row27930 row27931)) (join (join row27932 row27933) (join row27934 row27935))))) (join (join (join (join (join row27936 row27937) (join row27938 row27939)) (join (join row27940 row27941) (join row27942 row27943))) (join (join (join row27944 row27945) (join row27946 row27947)) (join (join row27948 row27949) (join row27950 row27951)))) (join (join (join (join row27952 row27953) (join row27954 row27955)) (join (join row27956 row27957) (join row27958 row27959))) (join (join (join row27960 row27961) (join row27962 row27963)) (join (join row27964 row27965) (join row27966 row27967)))))) (join (join (join (join (join (join row27968 row27969) (join row27970 row27971)) (join (join row27972 row27973) (join row27974 row27975))) (join (join (join row27976 row27977) (join row27978 row27979)) (join (join row27980 row27981) (join row27982 row27983)))) (join (join (join (join row27984 row27985) (join row27986 row27987)) (join (join row27988 row27989) (join row27990 row27991))) (join (join (join row27992 row27993) (join row27994 row27995)) (join (join row27996 row27997) (join row27998 row27999))))) (join (join (join (join (join row28000 row28001) (join row28002 row28003)) (join (join row28004 row28005) (join row28006 row28007))) (join (join (join row28008 row28009) (join row28010 row28011)) (join (join row28012 row28013) (join row28014 row28015)))) (join (join (join (join row28016 row28017) (join row28018 row28019)) (join (join row28020 row28021) (join row28022 row28023))) (join (join (join row28024 row28025) (join row28026 row28027)) (join (join row28028 row28029) (join row28030 row28031))))))) (join (join (join (join (join (join (join row28032 row28033) (join row28034 row28035)) (join (join row28036 row28037) (join row28038 row28039))) (join (join (join row28040 row28041) (join row28042 row28043)) (join (join row28044 row28045) (join row28046 row28047)))) (join (join (join (join row28048 row28049) (join row28050 row28051)) (join (join row28052 row28053) (join row28054 row28055))) (join (join (join row28056 row28057) (join row28058 row28059)) (join (join row28060 row28061) (join row28062 row28063))))) (join (join (join (join (join row28064 row28065) (join row28066 row28067)) (join (join row28068 row28069) (join row28070 row28071))) (join (join (join row28072 row28073) (join row28074 row28075)) (join (join row28076 row28077) (join row28078 row28079)))) (join (join (join (join row28080 row28081) (join row28082 row28083)) (join (join row28084 row28085) (join row28086 row28087))) (join (join (join row28088 row28089) (join row28090 row28091)) (join (join row28092 row28093) (join row28094 row28095)))))) (join (join (join (join (join (join row28096 row28097) (join row28098 row28099)) (join (join row28100 row28101) (join row28102 row28103))) (join (join (join row28104 row28105) (join row28106 row28107)) (join (join row28108 row28109) (join row28110 row28111)))) (join (join (join (join row28112 row28113) (join row28114 row28115)) (join (join row28116 row28117) (join row28118 row28119))) (join (join (join row28120 row28121) (join row28122 row28123)) (join (join row28124 row28125) (join row28126 row28127))))) (join (join (join (join (join row28128 row28129) (join row28130 row28131)) (join (join row28132 row28133) (join row28134 row28135))) (join (join (join row28136 row28137) (join row28138 row28139)) (join (join row28140 row28141) (join row28142 row28143)))) (join (join (join (join row28144 row28145) (join row28146 row28147)) (join (join row28148 row28149) (join row28150 row28151))) (join (join (join row28152 row28153) (join row28154 row28155)) (join (join row28156 row28157) (join row28158 row28159)))))))))

end Erdos470PrimePairs.Finite
