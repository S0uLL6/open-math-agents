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
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p11681 : Nat.Prime 11681 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p10910638051 : Nat.Prime 10910638051 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (479, 1), (11681, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p479 (.cons p11681 .nil)))))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p17333 : Nat.Prime 17333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (619, 1)]) (.cons p2 (.cons p7 (.cons p619 .nil))) (by decide +kernel)
private theorem p10910638177 : Nat.Prime 10910638177 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (79, 1), (83, 1), (17333, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p83 (.cons p17333 .nil))))) (by decide +kernel)
private theorem row26112 : Covered 26112 26113 :=
  one (certified_pair (j:=26112) (d:=63) p10910638051 p10910638177 (by decide +kernel))
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p10911473303 : Nat.Prime 10911473303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (103, 1), (107, 1), (163, 1), (3037, 1)]) (.cons p2 (.cons p103 (.cons p107 (.cons p163 (.cons p3037 .nil))))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1743047 : Nat.Prime 1743047 :=
  certified_prime (a:=5) (f:=[(2, 1), (331, 1), (2633, 1)]) (.cons p2 (.cons p331 (.cons p2633 .nil))) (by decide +kernel)
private theorem p10911474221 : Nat.Prime 10911474221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (313, 1), (1743047, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p1743047 .nil)))) (by decide +kernel)
private theorem row26113 : Covered 26113 26114 :=
  one (certified_pair (j:=26113) (d:=459) p10911473303 p10911474221 (by decide +kernel))
private theorem p240571 : Nat.Prime 240571 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 7), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1443427 : Nat.Prime 1443427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (240571, 1)]) (.cons p2 (.cons p3 (.cons p240571 .nil))) (by decide +kernel)
private theorem p25981687 : Nat.Prime 25981687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1443427, 1)]) (.cons p2 (.cons p3 (.cons p1443427 .nil))) (by decide +kernel)
private theorem p155890123 : Nat.Prime 155890123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (25981687, 1)]) (.cons p2 (.cons p3 (.cons p25981687 .nil))) (by decide +kernel)
private theorem p10912308611 : Nat.Prime 10912308611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (155890123, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p155890123 .nil)))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p10912310273 : Nat.Prime 10912310273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 10), (2417, 1), (4409, 1)]) (.cons p2 (.cons p2417 (.cons p4409 .nil))) (by decide +kernel)
private theorem row26114 : Covered 26114 26115 :=
  one (certified_pair (j:=26114) (d:=831) p10912308611 p10912310273 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p8011 : Nat.Prime 8011 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p10913144971 : Nat.Prime 10913144971 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (499, 1), (8011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p499 (.cons p8011 .nil))))))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p50523821 : Nat.Prime 50523821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1451, 1), (1741, 1)]) (.cons p2 (.cons p5 (.cons p1451 (.cons p1741 .nil)))) (by decide +kernel)
private theorem p10913145337 : Nat.Prime 10913145337 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 3), (50523821, 1)]) (.cons p2 (.cons p3 (.cons p50523821 .nil))) (by decide +kernel)
private theorem row26115 : Covered 26115 26116 :=
  one (certified_pair (j:=26115) (d:=183) p10913144971 p10913145337 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p918067 : Nat.Prime 918067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (2887, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p2887 .nil)))) (by decide +kernel)
private theorem p5456990249 : Nat.Prime 5456990249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (743, 1), (918067, 1)]) (.cons p2 (.cons p743 (.cons p918067 .nil))) (by decide +kernel)
private theorem p10913980499 : Nat.Prime 10913980499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5456990249, 1)]) (.cons p2 (.cons p5456990249 .nil)) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p27077 : Nat.Prime 27077 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (967, 1)]) (.cons p2 (.cons p7 (.cons p967 .nil))) (by decide +kernel)
private theorem p14513273 : Nat.Prime 14513273 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (27077, 1)]) (.cons p2 (.cons p67 (.cons p27077 .nil))) (by decide +kernel)
private theorem p10913981297 : Nat.Prime 10913981297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (47, 1), (14513273, 1)]) (.cons p2 (.cons p47 (.cons p14513273 .nil))) (by decide +kernel)
private theorem row26116 : Covered 26116 26117 :=
  one (certified_pair (j:=26116) (d:=399) p10913980499 p10913981297 (by decide +kernel))
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p328127 : Nat.Prime 328127 :=
  certified_prime (a:=5) (f:=[(2, 1), (359, 1), (457, 1)]) (.cons p2 (.cons p359 (.cons p457 .nil))) (by decide +kernel)
private theorem p389814877 : Nat.Prime 389814877 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (11, 1), (328127, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p328127 .nil)))) (by decide +kernel)
private theorem p10914816557 : Nat.Prime 10914816557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (389814877, 1)]) (.cons p2 (.cons p7 (.cons p389814877 .nil))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p8662553 : Nat.Prime 8662553 :=
  certified_prime (a:=3) (f:=[(2, 3), (373, 1), (2903, 1)]) (.cons p2 (.cons p373 (.cons p2903 .nil))) (by decide +kernel)
private theorem p1091481679 : Nat.Prime 1091481679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (8662553, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8662553 .nil)))) (by decide +kernel)
private theorem p10914816791 : Nat.Prime 10914816791 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (1091481679, 1)]) (.cons p2 (.cons p5 (.cons p1091481679 .nil))) (by decide +kernel)
private theorem row26117 : Covered 26117 26118 :=
  one (certified_pair (j:=26117) (d:=117) p10914816557 p10914816791 (by decide +kernel))
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p1292099 : Nat.Prime 1292099 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (5087, 1)]) (.cons p2 (.cons p127 (.cons p5087 .nil))) (by decide +kernel)
private theorem p10915652353 : Nat.Prime 10915652353 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 8), (3, 1), (11, 1), (1292099, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1292099 .nil)))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p79427 : Nat.Prime 79427 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (263, 1)]) (.cons p2 (.cons p151 (.cons p263 .nil))) (by decide +kernel)
private theorem p10915652611 : Nat.Prime 10915652611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (509, 1), (79427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p509 (.cons p79427 .nil))))) (by decide +kernel)
private theorem row26118 : Covered 26118 26119 :=
  one (certified_pair (j:=26118) (d:=129) p10915652353 p10915652611 (by decide +kernel))
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p281063 : Nat.Prime 281063 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (1579, 1)]) (.cons p2 (.cons p89 (.cons p1579 .nil))) (by decide +kernel)
private theorem p10916486921 : Nat.Prime 10916486921 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (971, 1), (281063, 1)]) (.cons p2 (.cons p5 (.cons p971 (.cons p281063 .nil)))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p8191 : Nat.Prime 8191 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p15497 : Nat.Prime 15497 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (149, 1)]) (.cons p2 (.cons p13 (.cons p149 .nil))) (by decide +kernel)
private theorem p10916489723 : Nat.Prime 10916489723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (8191, 1), (15497, 1)]) (.cons p2 (.cons p43 (.cons p8191 (.cons p15497 .nil)))) (by decide +kernel)
private theorem row26119 : Covered 26119 26120 :=
  one (certified_pair (j:=26119) (d:=1401) p10916486921 p10916489723 (by decide +kernel))
private theorem p8123 : Nat.Prime 8123 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p31 (.cons p131 .nil))) (by decide +kernel)
private theorem p974761 : Nat.Prime 974761 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (8123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8123 .nil)))) (by decide +kernel)
private theorem p10917323201 : Nat.Prime 10917323201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 2), (7, 1), (974761, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p974761 .nil)))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p5458662593 : Nat.Prime 5458662593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (41, 1), (61, 1), (67, 1), (509, 1)]) (.cons p2 (.cons p41 (.cons p61 (.cons p67 (.cons p509 .nil))))) (by decide +kernel)
private theorem p10917325187 : Nat.Prime 10917325187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5458662593, 1)]) (.cons p2 (.cons p5458662593 .nil)) (by decide +kernel)
private theorem row26120 : Covered 26120 26121 :=
  one (certified_pair (j:=26120) (d:=993) p10917323201 p10917325187 (by decide +kernel))
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p55609 : Nat.Prime 55609 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 .nil)))) (by decide +kernel)
private theorem p10918159843 : Nat.Prime 10918159843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (761, 1), (55609, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p761 (.cons p55609 .nil))))) (by decide +kernel)
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p10918160353 : Nat.Prime 10918160353 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 2), (11, 1), (23, 1), (29, 1), (5167, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p29 (.cons p5167 .nil)))))) (by decide +kernel)
private theorem row26121 : Covered 26121 26122 :=
  one (certified_pair (j:=26121) (d:=255) p10918159843 p10918160353 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p5413 : Nat.Prime 5413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p10918995341 : Nat.Prime 10918995341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (53, 1), (173, 1), (5413, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p173 (.cons p5413 .nil)))))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p143569 : Nat.Prime 143569 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (997, 1)]) (.cons p2 (.cons p3 (.cons p997 .nil))) (by decide +kernel)
private theorem p10918996727 : Nat.Prime 10918996727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (3457, 1), (143569, 1)]) (.cons p2 (.cons p11 (.cons p3457 (.cons p143569 .nil)))) (by decide +kernel)
private theorem row26122 : Covered 26122 26123 :=
  one (certified_pair (j:=26122) (d:=693) p10918995341 p10918996727 (by decide +kernel))
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p17099 : Nat.Prime 17099 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (103, 1)]) (.cons p2 (.cons p83 (.cons p103 .nil))) (by decide +kernel)
private theorem p10919831777 : Nat.Prime 10919831777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (2851, 1), (17099, 1)]) (.cons p2 (.cons p7 (.cons p2851 (.cons p17099 .nil)))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p2547791 : Nat.Prime 2547791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (2141, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p2141 .nil))))) (by decide +kernel)
private theorem p10919832227 : Nat.Prime 10919832227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2143, 1), (2547791, 1)]) (.cons p2 (.cons p2143 (.cons p2547791 .nil))) (by decide +kernel)
private theorem row26123 : Covered 26123 26124 :=
  one (certified_pair (j:=26123) (d:=225) p10919831777 p10919832227 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p5928701 : Nat.Prime 5928701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (101, 1), (587, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p587 .nil)))) (by decide +kernel)
private theorem p10920667243 : Nat.Prime 10920667243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (307, 1), (5928701, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p5928701 .nil)))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p10920668761 : Nat.Prime 10920668761 :=
  certified_prime_with_fuel (fuel:=34) (a:=41) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (19, 2), (4943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p4943 .nil)))))) (by decide +kernel)
private theorem row26124 : Covered 26124 26125 :=
  one (certified_pair (j:=26124) (d:=759) p10920667243 p10920668761 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p3709 : Nat.Prime 3709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p904997 : Nat.Prime 904997 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (3709, 1)]) (.cons p2 (.cons p61 (.cons p3709 .nil))) (by decide +kernel)
private theorem p10921503797 : Nat.Prime 10921503797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (431, 1), (904997, 1)]) (.cons p2 (.cons p7 (.cons p431 (.cons p904997 .nil)))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p1069687 : Nat.Prime 1069687 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 5), (31, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p71 .nil)))) (by decide +kernel)
private theorem p10921504271 : Nat.Prime 10921504271 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (1021, 1), (1069687, 1)]) (.cons p2 (.cons p5 (.cons p1021 (.cons p1069687 .nil)))) (by decide +kernel)
private theorem row26125 : Covered 26125 26126 :=
  one (certified_pair (j:=26125) (d:=237) p10921503797 p10921504271 (by decide +kernel))
private theorem p17761 : Nat.Prime 17761 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p7687 : Nat.Prime 7687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p307481 : Nat.Prime 307481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7687, 1)]) (.cons p2 (.cons p5 (.cons p7687 .nil))) (by decide +kernel)
private theorem p10922340083 : Nat.Prime 10922340083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17761, 1), (307481, 1)]) (.cons p2 (.cons p17761 (.cons p307481 .nil))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p22020847 : Nat.Prime 22020847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (281, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p281 (.cons p353 .nil))))) (by decide +kernel)
private theorem p10922340113 : Nat.Prime 10922340113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (31, 1), (22020847, 1)]) (.cons p2 (.cons p31 (.cons p22020847 .nil))) (by decide +kernel)
private theorem row26126 : Covered 26126 26127 :=
  one (certified_pair (j:=26126) (d:=15) p10922340083 p10922340113 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p10923176101 : Nat.Prime 10923176101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (23, 1), (1153, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1153 (.cons p1373 .nil)))))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p64223 : Nat.Prime 64223 :=
  certified_prime (a:=5) (f:=[(2, 1), (163, 1), (197, 1)]) (.cons p2 (.cons p163 (.cons p197 .nil))) (by decide +kernel)
private theorem p10923176287 : Nat.Prime 10923176287 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (859, 1), (64223, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p859 (.cons p64223 .nil))))) (by decide +kernel)
private theorem row26127 : Covered 26127 26128 :=
  one (certified_pair (j:=26127) (d:=93) p10923176101 p10923176287 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p5227 : Nat.Prime 5227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p227583581 : Nat.Prime 227583581 :=
  certified_prime (a:=12) (f:=[(2, 2), (5, 1), (7, 1), (311, 1), (5227, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p311 (.cons p5227 .nil))))) (by decide +kernel)
private theorem p2731002973 : Nat.Prime 2731002973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (227583581, 1)]) (.cons p2 (.cons p3 (.cons p227583581 .nil))) (by decide +kernel)
private theorem p10924011893 : Nat.Prime 10924011893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2731002973, 1)]) (.cons p2 (.cons p2731002973 .nil)) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p37379 : Nat.Prime 37379 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1699, 1)]) (.cons p2 (.cons p11 (.cons p1699 .nil))) (by decide +kernel)
private theorem p10924012751 : Nat.Prime 10924012751 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (167, 1), (37379, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p167 (.cons p37379 .nil))))) (by decide +kernel)
private theorem row26128 : Covered 26128 26129 :=
  one (certified_pair (j:=26128) (d:=429) p10924011893 p10924012751 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11969 : Nat.Prime 11969 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (17, 1)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p454823 : Nat.Prime 454823 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (11969, 1)]) (.cons p2 (.cons p19 (.cons p11969 .nil))) (by decide +kernel)
private theorem p10924848461 : Nat.Prime 10924848461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (1201, 1), (454823, 1)]) (.cons p2 (.cons p5 (.cons p1201 (.cons p454823 .nil)))) (by decide +kernel)
private theorem p21849697 : Nat.Prime 21849697 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 3), (11, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5462424251 : Nat.Prime 5462424251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (21849697, 1)]) (.cons p2 (.cons p5 (.cons p21849697 .nil))) (by decide +kernel)
private theorem p10924848503 : Nat.Prime 10924848503 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5462424251, 1)]) (.cons p2 (.cons p5462424251 .nil)) (by decide +kernel)
private theorem row26129 : Covered 26129 26130 :=
  one (certified_pair (j:=26129) (d:=21) p10924848461 p10924848503 (by decide +kernel))
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p65071 : Nat.Prime 65071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p4294687 : Nat.Prime 4294687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (65071, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p65071 .nil)))) (by decide +kernel)
private theorem p10925683729 : Nat.Prime 10925683729 :=
  certified_prime_with_fuel (fuel:=34) (a:=34) (f:=[(2, 4), (3, 1), (53, 1), (4294687, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p4294687 .nil)))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p10925685619 : Nat.Prime 10925685619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (419, 1), (757, 1), (5741, 1)]) (.cons p2 (.cons p3 (.cons p419 (.cons p757 (.cons p5741 .nil))))) (by decide +kernel)
private theorem row26130 : Covered 26130 26131 :=
  one (certified_pair (j:=26130) (d:=945) p10925683729 p10925685619 (by decide +kernel))
private theorem p9397 : Nat.Prime 9397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p37589 : Nat.Prime 37589 :=
  certified_prime (a:=2) (f:=[(2, 2), (9397, 1)]) (.cons p2 (.cons p9397 .nil)) (by decide +kernel)
private theorem p72671 : Nat.Prime 72671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 2), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10926520877 : Nat.Prime 10926520877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37589, 1), (72671, 1)]) (.cons p2 (.cons p37589 (.cons p72671 .nil))) (by decide +kernel)
private theorem p51540193 : Nat.Prime 51540193 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 3), (11, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p5463260459 : Nat.Prime 5463260459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (53, 1), (51540193, 1)]) (.cons p2 (.cons p53 (.cons p51540193 .nil))) (by decide +kernel)
private theorem p10926520919 : Nat.Prime 10926520919 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5463260459, 1)]) (.cons p2 (.cons p5463260459 .nil)) (by decide +kernel)
private theorem row26131 : Covered 26131 26132 :=
  one (certified_pair (j:=26131) (d:=21) p10926520877 p10926520919 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p23719 : Nat.Prime 23719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p67 .nil)))) (by decide +kernel)
private theorem p806447 : Nat.Prime 806447 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23719, 1)]) (.cons p2 (.cons p17 (.cons p23719 .nil))) (by decide +kernel)
private theorem p10927356851 : Nat.Prime 10927356851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (271, 1), (806447, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p806447 .nil)))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p79813 : Nat.Prime 79813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (739, 1)]) (.cons p2 (.cons p3 (.cons p739 .nil))) (by decide +kernel)
private theorem p10927357457 : Nat.Prime 10927357457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (43, 1), (199, 1), (79813, 1)]) (.cons p2 (.cons p43 (.cons p199 (.cons p79813 .nil)))) (by decide +kernel)
private theorem row26132 : Covered 26132 26133 :=
  one (certified_pair (j:=26132) (d:=303) p10927356851 p10927357457 (by decide +kernel))
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p10928193301 : Nat.Prime 10928193301 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (5, 2), (17, 1), (41, 1), (5807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 (.cons p5807 .nil)))))) (by decide +kernel)
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p9467 : Nat.Prime 9467 :=
  certified_prime (a:=2) (f:=[(2, 1), (4733, 1)]) (.cons p2 (.cons p4733 .nil)) (by decide +kernel)
private theorem p192391 : Nat.Prime 192391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p10928193583 : Nat.Prime 10928193583 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (9467, 1), (192391, 1)]) (.cons p2 (.cons p3 (.cons p9467 (.cons p192391 .nil)))) (by decide +kernel)
private theorem row26133 : Covered 26133 26134 :=
  one (certified_pair (j:=26133) (d:=141) p10928193301 p10928193583 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p18119 : Nat.Prime 18119 :=
  certified_prime (a:=17) (f:=[(2, 1), (9059, 1)]) (.cons p2 (.cons p9059 .nil)) (by decide +kernel)
private theorem p978427 : Nat.Prime 978427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (18119, 1)]) (.cons p2 (.cons p3 (.cons p18119 .nil))) (by decide +kernel)
private theorem p10929029591 : Nat.Prime 10929029591 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1117, 1), (978427, 1)]) (.cons p2 (.cons p5 (.cons p1117 (.cons p978427 .nil)))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p115363 : Nat.Prime 115363 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p14305013 : Nat.Prime 14305013 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (115363, 1)]) (.cons p2 (.cons p31 (.cons p115363 .nil))) (by decide +kernel)
private theorem p10929029933 : Nat.Prime 10929029933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (191, 1), (14305013, 1)]) (.cons p2 (.cons p191 (.cons p14305013 .nil))) (by decide +kernel)
private theorem row26134 : Covered 26134 26135 :=
  one (certified_pair (j:=26134) (d:=171) p10929029591 p10929029933 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p100829 : Nat.Prime 100829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p277 .nil)))) (by decide +kernel)
private theorem p5041451 : Nat.Prime 5041451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (100829, 1)]) (.cons p2 (.cons p5 (.cons p100829 .nil))) (by decide +kernel)
private theorem p10929865769 : Nat.Prime 10929865769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (271, 1), (5041451, 1)]) (.cons p2 (.cons p271 (.cons p5041451 .nil))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p2462791 : Nat.Prime 2462791 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p439 .nil)))))) (by decide +kernel)
private theorem p10929866459 : Nat.Prime 10929866459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (317, 1), (2462791, 1)]) (.cons p2 (.cons p7 (.cons p317 (.cons p2462791 .nil)))) (by decide +kernel)
private theorem row26135 : Covered 26135 26136 :=
  one (certified_pair (j:=26135) (d:=345) p10929865769 p10929866459 (by decide +kernel))
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p24029 : Nat.Prime 24029 :=
  certified_prime (a:=2) (f:=[(2, 2), (6007, 1)]) (.cons p2 (.cons p6007 .nil)) (by decide +kernel)
private theorem p1730089 : Nat.Prime 1730089 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 2), (24029, 1)]) (.cons p2 (.cons p3 (.cons p24029 .nil))) (by decide +kernel)
private theorem p10930702303 : Nat.Prime 10930702303 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 5), (13, 1), (1730089, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1730089 .nil)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p44887 : Nat.Prime 44887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7481, 1)]) (.cons p2 (.cons p3 (.cons p7481 .nil))) (by decide +kernel)
private theorem p10930702693 : Nat.Prime 10930702693 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (223, 1), (44887, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p223 (.cons p44887 .nil)))))) (by decide +kernel)
private theorem row26136 : Covered 26136 26137 :=
  one (certified_pair (j:=26136) (d:=195) p10930702303 p10930702693 (by decide +kernel))
private theorem p8273 : Nat.Prime 8273 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p198553 : Nat.Prime 198553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (8273, 1)]) (.cons p2 (.cons p3 (.cons p8273 .nil))) (by decide +kernel)
private theorem p2382637 : Nat.Prime 2382637 :=
  certified_prime (a:=19) (f:=[(2, 2), (3, 1), (198553, 1)]) (.cons p2 (.cons p3 (.cons p198553 .nil))) (by decide +kernel)
private theorem p10931538557 : Nat.Prime 10931538557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (37, 1), (2382637, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p2382637 .nil)))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p19777 : Nat.Prime 19777 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p37694963 : Nat.Prime 37694963 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1), (19777, 1)]) (.cons p2 (.cons p953 (.cons p19777 .nil))) (by decide +kernel)
private theorem p10931539271 : Nat.Prime 10931539271 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (37694963, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p37694963 .nil)))) (by decide +kernel)
private theorem row26137 : Covered 26137 26138 :=
  one (certified_pair (j:=26137) (d:=357) p10931538557 p10931539271 (by decide +kernel))
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p87977 : Nat.Prime 87977 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1571, 1)]) (.cons p2 (.cons p7 (.cons p1571 .nil))) (by decide +kernel)
private theorem p8621747 : Nat.Prime 8621747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (87977, 1)]) (.cons p2 (.cons p7 (.cons p87977 .nil))) (by decide +kernel)
private theorem p10932375197 : Nat.Prime 10932375197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (317, 1), (8621747, 1)]) (.cons p2 (.cons p317 (.cons p8621747 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p47189 : Nat.Prime 47189 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (251, 1)]) (.cons p2 (.cons p47 (.cons p251 .nil))) (by decide +kernel)
private theorem p1981939 : Nat.Prime 1981939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (47189, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47189 .nil)))) (by decide +kernel)
private theorem p5466187763 : Nat.Prime 5466187763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (197, 1), (1981939, 1)]) (.cons p2 (.cons p7 (.cons p197 (.cons p1981939 .nil)))) (by decide +kernel)
private theorem p10932375527 : Nat.Prime 10932375527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5466187763, 1)]) (.cons p2 (.cons p5466187763 .nil)) (by decide +kernel)
private theorem row26138 : Covered 26138 26139 :=
  one (certified_pair (j:=26138) (d:=165) p10932375197 p10932375527 (by decide +kernel))
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p38321 : Nat.Prime 38321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p479 .nil))) (by decide +kernel)
private theorem p10933211227 : Nat.Prime 10933211227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (6793, 1), (38321, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6793 (.cons p38321 .nil))))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p329393 : Nat.Prime 329393 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (17, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p173 .nil)))) (by decide +kernel)
private theorem p10933212457 : Nat.Prime 10933212457 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (461, 1), (329393, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p329393 .nil)))) (by decide +kernel)
private theorem row26139 : Covered 26139 26140 :=
  one (certified_pair (j:=26139) (d:=615) p10933211227 p10933212457 (by decide +kernel))
private theorem p136043 : Nat.Prime 136043 :=
  certified_prime (a:=2) (f:=[(2, 1), (251, 1), (271, 1)]) (.cons p2 (.cons p251 (.cons p271 .nil))) (by decide +kernel)
private theorem p10934047997 : Nat.Prime 10934047997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (71, 1), (283, 1), (136043, 1)]) (.cons p2 (.cons p71 (.cons p283 (.cons p136043 .nil)))) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p10934048711 : Nat.Prime 10934048711 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (37, 1), (461, 1), (4931, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p461 (.cons p4931 .nil)))))) (by decide +kernel)
private theorem row26140 : Covered 26140 26141 :=
  one (certified_pair (j:=26140) (d:=357) p10934047997 p10934048711 (by decide +kernel))
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p18679 : Nat.Prime 18679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p224149 : Nat.Prime 224149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (18679, 1)]) (.cons p2 (.cons p3 (.cons p18679 .nil))) (by decide +kernel)
private theorem p10934884817 : Nat.Prime 10934884817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (3049, 1), (224149, 1)]) (.cons p2 (.cons p3049 (.cons p224149 .nil))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p287760131 : Nat.Prime 287760131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (23, 2), (409, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p23 (.cons p409 .nil)))))) (by decide +kernel)
private theorem p10934884979 : Nat.Prime 10934884979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (287760131, 1)]) (.cons p2 (.cons p19 (.cons p287760131 .nil))) (by decide +kernel)
private theorem row26141 : Covered 26141 26142 :=
  one (certified_pair (j:=26141) (d:=81) p10934884817 p10934884979 (by decide +kernel))
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p13723 : Nat.Prime 13723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p2287 .nil))) (by decide +kernel)
private theorem p10935721471 : Nat.Prime 10935721471 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (101, 1), (263, 1), (13723, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p263 (.cons p13723 .nil)))))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10935721477 : Nat.Prime 10935721477 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (29, 2), (601, 2)]) (.cons p2 (.cons p3 (.cons p29 (.cons p601 .nil)))) (by decide +kernel)
private theorem row26142 : Covered 26142 26143 :=
  one (certified_pair (j:=26142) (d:=3) p10935721471 p10935721477 (by decide +kernel))
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p10936557953 : Nat.Prime 10936557953 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (29, 1), (31, 1), (101, 1), (941, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p101 (.cons p941 .nil))))) (by decide +kernel)
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p910621 : Nat.Prime 910621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (5059, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5059 .nil)))) (by decide +kernel)
private theorem p10936558211 : Nat.Prime 10936558211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1201, 1), (910621, 1)]) (.cons p2 (.cons p5 (.cons p1201 (.cons p910621 .nil)))) (by decide +kernel)
private theorem row26143 : Covered 26143 26144 :=
  one (certified_pair (j:=26143) (d:=129) p10936557953 p10936558211 (by decide +kernel))
private theorem p11719 : Nat.Prime 11719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p210943 : Nat.Prime 210943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11719, 1)]) (.cons p2 (.cons p3 (.cons p11719 .nil))) (by decide +kernel)
private theorem p10937394551 : Nat.Prime 10937394551 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (5, 2), (17, 1), (61, 1), (210943, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p61 (.cons p210943 .nil))))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p88867 : Nat.Prime 88867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (4937, 1)]) (.cons p2 (.cons p3 (.cons p4937 .nil))) (by decide +kernel)
private theorem p10937394893 : Nat.Prime 10937394893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (1061, 1), (88867, 1)]) (.cons p2 (.cons p29 (.cons p1061 (.cons p88867 .nil)))) (by decide +kernel)
private theorem row26144 : Covered 26144 26145 :=
  one (certified_pair (j:=26144) (d:=171) p10937394551 p10937394893 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p7699 : Nat.Prime 7699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p33827 : Nat.Prime 33827 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1301, 1)]) (.cons p2 (.cons p13 (.cons p1301 .nil))) (by decide +kernel)
private theorem p10938231067 : Nat.Prime 10938231067 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (7699, 1), (33827, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7699 (.cons p33827 .nil))))) (by decide +kernel)
private theorem p26261 : Nat.Prime 26261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p10938231721 : Nat.Prime 10938231721 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (89, 1), (26261, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p89 (.cons p26261 .nil)))))) (by decide +kernel)
private theorem row26145 : Covered 26145 26146 :=
  one (certified_pair (j:=26145) (d:=327) p10938231067 p10938231721 (by decide +kernel))
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8447 : Nat.Prime 8447 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p41 (.cons p103 .nil))) (by decide +kernel)
private theorem p10939067729 : Nat.Prime 10939067729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (29, 1), (2791, 1), (8447, 1)]) (.cons p2 (.cons p29 (.cons p2791 (.cons p8447 .nil)))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p518341 : Nat.Prime 518341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p163 .nil))))) (by decide +kernel)
private theorem p5469534233 : Nat.Prime 5469534233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1319, 1), (518341, 1)]) (.cons p2 (.cons p1319 (.cons p518341 .nil))) (by decide +kernel)
private theorem p10939068467 : Nat.Prime 10939068467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5469534233, 1)]) (.cons p2 (.cons p5469534233 .nil)) (by decide +kernel)
private theorem row26146 : Covered 26146 26147 :=
  one (certified_pair (j:=26146) (d:=369) p10939067729 p10939068467 (by decide +kernel))
private theorem p21011 : Nat.Prime 21011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p191 .nil)))) (by decide +kernel)
private theorem p168089 : Nat.Prime 168089 :=
  certified_prime (a:=3) (f:=[(2, 3), (21011, 1)]) (.cons p2 (.cons p21011 .nil)) (by decide +kernel)
private theorem p10939904477 : Nat.Prime 10939904477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (53, 1), (307, 1), (168089, 1)]) (.cons p2 (.cons p53 (.cons p307 (.cons p168089 .nil)))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p10939905191 : Nat.Prime 10939905191 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (29, 1), (4919, 1), (7669, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p4919 (.cons p7669 .nil))))) (by decide +kernel)
private theorem row26147 : Covered 26147 26148 :=
  one (certified_pair (j:=26147) (d:=357) p10939904477 p10939905191 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p10940741281 : Nat.Prime 10940741281 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 5), (3, 4), (5, 1), (7, 1), (83, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 (.cons p1453 .nil)))))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p9587 : Nat.Prime 9587 :=
  certified_prime (a:=2) (f:=[(2, 1), (4793, 1)]) (.cons p2 (.cons p4793 .nil)) (by decide +kernel)
private theorem p17291 : Nat.Prime 17291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p10940741923 : Nat.Prime 10940741923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (9587, 1), (17291, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9587 (.cons p17291 .nil))))) (by decide +kernel)
private theorem row26148 : Covered 26148 26149 :=
  one (certified_pair (j:=26148) (d:=321) p10940741281 p10940741923 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p20323 : Nat.Prime 20323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1129, 1)]) (.cons p2 (.cons p3 (.cons p1129 .nil))) (by decide +kernel)
private theorem p10941578033 : Nat.Prime 10941578033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (19, 1), (23, 1), (20323, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p23 (.cons p20323 .nil)))))) (by decide +kernel)
private theorem p1094157877 : Nat.Prime 1094157877 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (43, 1), (103, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p43 (.cons p103 (.cons p173 .nil))))))) (by decide +kernel)
private theorem p10941578771 : Nat.Prime 10941578771 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (1094157877, 1)]) (.cons p2 (.cons p5 (.cons p1094157877 .nil))) (by decide +kernel)
private theorem row26149 : Covered 26149 26150 :=
  one (certified_pair (j:=26149) (d:=369) p10941578033 p10941578771 (by decide +kernel))
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p165173 : Nat.Prime 165173 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p347 .nil)))) (by decide +kernel)
private theorem p330347 : Nat.Prime 330347 :=
  certified_prime (a:=2) (f:=[(2, 1), (165173, 1)]) (.cons p2 (.cons p165173 .nil)) (by decide +kernel)
private theorem p32374007 : Nat.Prime 32374007 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (330347, 1)]) (.cons p2 (.cons p7 (.cons p330347 .nil))) (by decide +kernel)
private theorem p10942414367 : Nat.Prime 10942414367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 2), (32374007, 1)]) (.cons p2 (.cons p13 (.cons p32374007 .nil))) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p7559 : Nat.Prime 7559 :=
  certified_prime (a:=13) (f:=[(2, 1), (3779, 1)]) (.cons p2 (.cons p3779 .nil)) (by decide +kernel)
private theorem p1421093 : Nat.Prime 1421093 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (7559, 1)]) (.cons p2 (.cons p47 (.cons p7559 .nil))) (by decide +kernel)
private theorem p10942416101 : Nat.Prime 10942416101 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (1421093, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1421093 .nil))))) (by decide +kernel)
private theorem row26150 : Covered 26150 26151 :=
  one (certified_pair (j:=26150) (d:=867) p10942414367 p10942416101 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p9805781 : Nat.Prime 9805781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (229, 1), (2141, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p2141 .nil)))) (by decide +kernel)
private theorem p10943251597 : Nat.Prime 10943251597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (9805781, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p9805781 .nil)))) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p723473 : Nat.Prime 723473 :=
  certified_prime (a:=3) (f:=[(2, 4), (103, 1), (439, 1)]) (.cons p2 (.cons p103 (.cons p439 .nil))) (by decide +kernel)
private theorem p10943252599 : Nat.Prime 10943252599 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2521, 1), (723473, 1)]) (.cons p2 (.cons p3 (.cons p2521 (.cons p723473 .nil)))) (by decide +kernel)
private theorem row26151 : Covered 26151 26152 :=
  one (certified_pair (j:=26151) (d:=501) p10943251597 p10943252599 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10944088439 : Nat.Prime 10944088439 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (37, 1), (97, 1), (1181, 1), (1291, 1)]) (.cons p2 (.cons p37 (.cons p97 (.cons p1181 (.cons p1291 .nil))))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p10563793 : Nat.Prime 10563793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (101, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p2179 .nil)))) (by decide +kernel)
private theorem p10944089549 : Nat.Prime 10944089549 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (37, 1), (10563793, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p10563793 .nil)))) (by decide +kernel)
private theorem row26152 : Covered 26152 26153 :=
  one (certified_pair (j:=26152) (d:=555) p10944088439 p10944089549 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p13291 : Nat.Prime 13291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p443 .nil)))) (by decide +kernel)
private theorem p5472462923 : Nat.Prime 5472462923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (31, 1), (229, 1), (13291, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p229 (.cons p13291 .nil))))) (by decide +kernel)
private theorem p10944925847 : Nat.Prime 10944925847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5472462923, 1)]) (.cons p2 (.cons p5472462923 .nil)) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p25572257 : Nat.Prime 25572257 :=
  certified_prime (a:=3) (f:=[(2, 5), (823, 1), (971, 1)]) (.cons p2 (.cons p823 (.cons p971 .nil))) (by decide +kernel)
private theorem p10944925997 : Nat.Prime 10944925997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (107, 1), (25572257, 1)]) (.cons p2 (.cons p107 (.cons p25572257 .nil))) (by decide +kernel)
private theorem row26153 : Covered 26153 26154 :=
  one (certified_pair (j:=26153) (d:=75) p10944925847 p10944925997 (by decide +kernel))
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p85837 : Nat.Prime 85837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p311 .nil)))) (by decide +kernel)
private theorem p10945762567 : Nat.Prime 10945762567 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (401, 1), (85837, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p401 (.cons p85837 .nil))))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p102673 : Nat.Prime 102673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p912146933 : Nat.Prime 912146933 :=
  certified_prime (a:=2) (f:=[(2, 2), (2221, 1), (102673, 1)]) (.cons p2 (.cons p2221 (.cons p102673 .nil))) (by decide +kernel)
private theorem p10945763197 : Nat.Prime 10945763197 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (912146933, 1)]) (.cons p2 (.cons p3 (.cons p912146933 .nil))) (by decide +kernel)
private theorem row26154 : Covered 26154 26155 :=
  one (certified_pair (j:=26154) (d:=315) p10945762567 p10945763197 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p489299 : Nat.Prime 489299 :=
  certified_prime (a:=2) (f:=[(2, 1), (349, 1), (701, 1)]) (.cons p2 (.cons p349 (.cons p701 .nil))) (by decide +kernel)
private theorem p6850187 : Nat.Prime 6850187 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (489299, 1)]) (.cons p2 (.cons p7 (.cons p489299 .nil))) (by decide +kernel)
private theorem p10946598827 : Nat.Prime 10946598827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (6850187, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p6850187 .nil)))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p516349 : Nat.Prime 516349 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p683 .nil)))) (by decide +kernel)
private theorem p5163491 : Nat.Prime 5163491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (516349, 1)]) (.cons p2 (.cons p5 (.cons p516349 .nil))) (by decide +kernel)
private theorem p10946600921 : Nat.Prime 10946600921 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (5, 1), (53, 1), (5163491, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p5163491 .nil)))) (by decide +kernel)
private theorem row26155 : Covered 26155 26156 :=
  one (certified_pair (j:=26155) (d:=1047) p10946598827 p10946600921 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p144341 : Nat.Prime 144341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (1031, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p288683 : Nat.Prime 288683 :=
  certified_prime (a:=2) (f:=[(2, 1), (144341, 1)]) (.cons p2 (.cons p144341 .nil)) (by decide +kernel)
private theorem p10947436727 : Nat.Prime 10947436727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (67, 1), (283, 1), (288683, 1)]) (.cons p2 (.cons p67 (.cons p283 (.cons p288683 .nil)))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p10947437069 : Nat.Prime 10947437069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (149, 1), (211, 1), (263, 1), (331, 1)]) (.cons p2 (.cons p149 (.cons p211 (.cons p263 (.cons p331 .nil))))) (by decide +kernel)
private theorem row26156 : Covered 26156 26157 :=
  one (certified_pair (j:=26156) (d:=171) p10947436727 p10947437069 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2141681 : Nat.Prime 2141681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (19, 1), (1409, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p1824712213 : Nat.Prime 1824712213 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (71, 1), (2141681, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p2141681 .nil)))) (by decide +kernel)
private theorem p10948273279 : Nat.Prime 10948273279 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (1824712213, 1)]) (.cons p2 (.cons p3 (.cons p1824712213 .nil))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p9463 : Nat.Prime 9463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p10948274629 : Nat.Prime 10948274629 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (67, 1), (1439, 1), (9463, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p1439 (.cons p9463 .nil))))) (by decide +kernel)
private theorem row26157 : Covered 26157 26158 :=
  one (certified_pair (j:=26157) (d:=675) p10948273279 p10948274629 (by decide +kernel))
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p322032643 : Nat.Prime 322032643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (227, 1), (2341, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p227 (.cons p2341 .nil))))) (by decide +kernel)
private theorem p10949109863 : Nat.Prime 10949109863 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (322032643, 1)]) (.cons p2 (.cons p17 (.cons p322032643 .nil))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p547455611 : Nat.Prime 547455611 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (13, 1), (653, 1), (6449, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p653 (.cons p6449 .nil))))) (by decide +kernel)
private theorem p10949112221 : Nat.Prime 10949112221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (547455611, 1)]) (.cons p2 (.cons p5 (.cons p547455611 .nil))) (by decide +kernel)
private theorem row26158 : Covered 26158 26159 :=
  one (certified_pair (j:=26158) (d:=1179) p10949109863 p10949112221 (by decide +kernel))
private theorem p238291 : Nat.Prime 238291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 .nil))))) (by decide +kernel)
private theorem p10949948033 : Nat.Prime 10949948033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (359, 1), (238291, 1)]) (.cons p2 (.cons p359 (.cons p238291 .nil))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3137521 : Nat.Prime 3137521 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p769 .nil))))) (by decide +kernel)
private theorem p10949948291 : Nat.Prime 10949948291 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (349, 1), (3137521, 1)]) (.cons p2 (.cons p5 (.cons p349 (.cons p3137521 .nil)))) (by decide +kernel)
private theorem row26159 : Covered 26159 26160 :=
  one (certified_pair (j:=26159) (d:=129) p10949948033 p10949948291 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p10950785281 : Nat.Prime 10950785281 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 8), (3, 5), (5, 1), (17, 1), (19, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p31477 : Nat.Prime 31477 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (43, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p61 .nil)))) (by decide +kernel)
private theorem p10950785347 : Nat.Prime 10950785347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (2521, 1), (31477, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2521 (.cons p31477 .nil))))) (by decide +kernel)
private theorem row26160 : Covered 26160 26161 :=
  one (certified_pair (j:=26160) (d:=33) p10950785281 p10950785347 (by decide +kernel))
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p139291 : Nat.Prime 139291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (4643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4643 .nil)))) (by decide +kernel)
private theorem p1671493 : Nat.Prime 1671493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139291, 1)]) (.cons p2 (.cons p3 (.cons p139291 .nil))) (by decide +kernel)
private theorem p210608119 : Nat.Prime 210608119 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (1671493, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1671493 .nil)))) (by decide +kernel)
private theorem p10951622189 : Nat.Prime 10951622189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (210608119, 1)]) (.cons p2 (.cons p13 (.cons p210608119 .nil))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p3837289 : Nat.Prime 3837289 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (7, 2), (13, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p251 .nil))))) (by decide +kernel)
private theorem p10951622807 : Nat.Prime 10951622807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1427, 1), (3837289, 1)]) (.cons p2 (.cons p1427 (.cons p3837289 .nil))) (by decide +kernel)
private theorem row26161 : Covered 26161 26162 :=
  one (certified_pair (j:=26161) (d:=309) p10951622189 p10951622807 (by decide +kernel))
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p299903 : Nat.Prime 299903 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (1327, 1)]) (.cons p2 (.cons p113 (.cons p1327 .nil))) (by decide +kernel)
private theorem p5998061 : Nat.Prime 5998061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (299903, 1)]) (.cons p2 (.cons p5 (.cons p299903 .nil))) (by decide +kernel)
private theorem p10952459387 : Nat.Prime 10952459387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (83, 1), (5998061, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p5998061 .nil)))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p273811501 : Nat.Prime 273811501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 3), (71, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p857 .nil))))) (by decide +kernel)
private theorem p10952460041 : Nat.Prime 10952460041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (273811501, 1)]) (.cons p2 (.cons p5 (.cons p273811501 .nil))) (by decide +kernel)
private theorem row26162 : Covered 26162 26163 :=
  one (certified_pair (j:=26162) (d:=327) p10952459387 p10952460041 (by decide +kernel))
private theorem p41489761 : Nat.Prime 41489761 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 1), (13, 1), (61, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p61 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p912774743 : Nat.Prime 912774743 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (41489761, 1)]) (.cons p2 (.cons p11 (.cons p41489761 .nil))) (by decide +kernel)
private theorem p10953296917 : Nat.Prime 10953296917 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (912774743, 1)]) (.cons p2 (.cons p3 (.cons p912774743 .nil))) (by decide +kernel)
private theorem p29927041 : Nat.Prime 29927041 :=
  certified_prime (a:=38) (f:=[(2, 7), (3, 1), (5, 1), (11, 1), (13, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p10953297007 : Nat.Prime 10953297007 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (29927041, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p29927041 .nil)))) (by decide +kernel)
private theorem row26163 : Covered 26163 26164 :=
  one (certified_pair (j:=26163) (d:=45) p10953296917 p10953297007 (by decide +kernel))
private theorem p48473 : Nat.Prime 48473 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p1163353 : Nat.Prime 1163353 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (48473, 1)]) (.cons p2 (.cons p3 (.cons p48473 .nil))) (by decide +kernel)
private theorem p4653413 : Nat.Prime 4653413 :=
  certified_prime (a:=2) (f:=[(2, 2), (1163353, 1)]) (.cons p2 (.cons p1163353 .nil)) (by decide +kernel)
private theorem p10954134203 : Nat.Prime 10954134203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (107, 1), (4653413, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p4653413 .nil)))) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p7741 : Nat.Prime 7741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10954134281 : Nat.Prime 10954134281 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (17, 1), (2081, 1), (7741, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2081 (.cons p7741 .nil))))) (by decide +kernel)
private theorem row26164 : Covered 26164 26165 :=
  one (certified_pair (j:=26164) (d:=39) p10954134203 p10954134281 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p949633 : Nat.Prime 949633 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (2473, 1)]) (.cons p2 (.cons p3 (.cons p2473 .nil))) (by decide +kernel)
private theorem p3798533 : Nat.Prime 3798533 :=
  certified_prime (a:=2) (f:=[(2, 2), (949633, 1)]) (.cons p2 (.cons p949633 .nil)) (by decide +kernel)
private theorem p782497799 : Nat.Prime 782497799 :=
  certified_prime (a:=13) (f:=[(2, 1), (103, 1), (3798533, 1)]) (.cons p2 (.cons p103 (.cons p3798533 .nil))) (by decide +kernel)
private theorem p10954969187 : Nat.Prime 10954969187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (782497799, 1)]) (.cons p2 (.cons p7 (.cons p782497799 .nil))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p17683 : Nat.Prime 17683 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p421 .nil)))) (by decide +kernel)
private theorem p6224417 : Nat.Prime 6224417 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (17683, 1)]) (.cons p2 (.cons p11 (.cons p17683 .nil))) (by decide +kernel)
private theorem p10954973921 : Nat.Prime 10954973921 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (6224417, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6224417 .nil)))) (by decide +kernel)
private theorem row26165 : Covered 26165 26166 :=
  one (certified_pair (j:=26165) (d:=2367) p10954969187 p10954973921 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p75217 : Nat.Prime 75217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p1567 .nil))) (by decide +kernel)
private theorem p15344269 : Nat.Prime 15344269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (75217, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p75217 .nil)))) (by decide +kernel)
private theorem p10955808067 : Nat.Prime 10955808067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (15344269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p15344269 .nil))))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p41081 : Nat.Prime 41081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p10955809729 : Nat.Prime 10955809729 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 6), (3, 2), (463, 1), (41081, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p41081 .nil)))) (by decide +kernel)
private theorem row26166 : Covered 26166 26167 :=
  one (certified_pair (j:=26166) (d:=831) p10955808067 p10955809729 (by decide +kernel))
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p10956645467 : Nat.Prime 10956645467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (151, 1), (563, 1), (4957, 1)]) (.cons p2 (.cons p13 (.cons p151 (.cons p563 (.cons p4957 .nil))))) (by decide +kernel)
private theorem p83869 : Nat.Prime 83869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (29, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p241 .nil)))) (by decide +kernel)
private theorem p11909399 : Nat.Prime 11909399 :=
  certified_prime (a:=13) (f:=[(2, 1), (71, 1), (83869, 1)]) (.cons p2 (.cons p71 (.cons p83869 .nil))) (by decide +kernel)
private theorem p10956647081 : Nat.Prime 10956647081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (11909399, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p11909399 .nil)))) (by decide +kernel)
private theorem row26167 : Covered 26167 26168 :=
  one (certified_pair (j:=26167) (d:=807) p10956645467 p10956647081 (by decide +kernel))
private theorem p10369 : Nat.Prime 10369 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p31081 : Nat.Prime 31081 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p10957482227 : Nat.Prime 10957482227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (10369, 1), (31081, 1)]) (.cons p2 (.cons p17 (.cons p10369 (.cons p31081 .nil)))) (by decide +kernel)
private theorem p8719 : Nat.Prime 8719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p1453 .nil))) (by decide +kernel)
private theorem p2772643 : Nat.Prime 2772643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (8719, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p8719 .nil)))) (by decide +kernel)
private theorem p10957485137 : Nat.Prime 10957485137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (19, 1), (2772643, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p2772643 .nil)))) (by decide +kernel)
private theorem row26168 : Covered 26168 26169 :=
  one (certified_pair (j:=26168) (d:=1455) p10957482227 p10957485137 (by decide +kernel))
private theorem p499969 : Nat.Prime 499969 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p10958320543 : Nat.Prime 10958320543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (281, 1), (499969, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p281 (.cons p499969 .nil))))) (by decide +kernel)
private theorem p70381 : Nat.Prime 70381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p10958321701 : Nat.Prime 10958321701 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (173, 1), (70381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 (.cons p70381 .nil))))) (by decide +kernel)
private theorem row26169 : Covered 26169 26170 :=
  one (certified_pair (j:=26169) (d:=579) p10958320543 p10958321701 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p16657 : Nat.Prime 16657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p66629 : Nat.Prime 66629 :=
  certified_prime (a:=2) (f:=[(2, 2), (16657, 1)]) (.cons p2 (.cons p16657 .nil)) (by decide +kernel)
private theorem p533033 : Nat.Prime 533033 :=
  certified_prime (a:=3) (f:=[(2, 3), (66629, 1)]) (.cons p2 (.cons p66629 .nil)) (by decide +kernel)
private theorem p1369894811 : Nat.Prime 1369894811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (257, 1), (533033, 1)]) (.cons p2 (.cons p5 (.cons p257 (.cons p533033 .nil)))) (by decide +kernel)
private theorem p10959158489 : Nat.Prime 10959158489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1369894811, 1)]) (.cons p2 (.cons p1369894811 .nil)) (by decide +kernel)
private theorem p9871 : Nat.Prime 9871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p572519 : Nat.Prime 572519 :=
  certified_prime (a:=17) (f:=[(2, 1), (29, 1), (9871, 1)]) (.cons p2 (.cons p29 (.cons p9871 .nil))) (by decide +kernel)
private theorem p10959158699 : Nat.Prime 10959158699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (563, 1), (572519, 1)]) (.cons p2 (.cons p17 (.cons p563 (.cons p572519 .nil)))) (by decide +kernel)
private theorem row26170 : Covered 26170 26171 :=
  one (certified_pair (j:=26170) (d:=105) p10959158489 p10959158699 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p31643 : Nat.Prime 31643 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1217, 1)]) (.cons p2 (.cons p13 (.cons p1217 .nil))) (by decide +kernel)
private theorem p10959996053 : Nat.Prime 10959996053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (131, 1), (661, 1), (31643, 1)]) (.cons p2 (.cons p131 (.cons p661 (.cons p31643 .nil)))) (by decide +kernel)
private theorem p8009 : Nat.Prime 8009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5479998071 : Nat.Prime 5479998071 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (53, 1), (1291, 1), (8009, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1291 (.cons p8009 .nil))))) (by decide +kernel)
private theorem p10959996143 : Nat.Prime 10959996143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5479998071, 1)]) (.cons p2 (.cons p5479998071 .nil)) (by decide +kernel)
private theorem row26171 : Covered 26171 26172 :=
  one (certified_pair (j:=26171) (d:=45) p10959996053 p10959996143 (by decide +kernel))
private theorem p198221 : Nat.Prime 198221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2378653 : Nat.Prime 2378653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (198221, 1)]) (.cons p2 (.cons p3 (.cons p198221 .nil))) (by decide +kernel)
private theorem p57087673 : Nat.Prime 57087673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2378653, 1)]) (.cons p2 (.cons p3 (.cons p2378653 .nil))) (by decide +kernel)
private theorem p913402769 : Nat.Prime 913402769 :=
  certified_prime (a:=3) (f:=[(2, 4), (57087673, 1)]) (.cons p2 (.cons p57087673 .nil)) (by decide +kernel)
private theorem p10960833229 : Nat.Prime 10960833229 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (913402769, 1)]) (.cons p2 (.cons p3 (.cons p913402769 .nil))) (by decide +kernel)
private theorem p1248671 : Nat.Prime 1248671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p61 (.cons p89 .nil))))) (by decide +kernel)
private theorem p10960834039 : Nat.Prime 10960834039 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1), (1248671, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p1248671 .nil)))))) (by decide +kernel)
private theorem row26172 : Covered 26172 26173 :=
  one (certified_pair (j:=26172) (d:=405) p10960833229 p10960834039 (by decide +kernel))
private theorem p10961669993 : Nat.Prime 10961669993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (239, 1), (251, 2)]) (.cons p2 (.cons p7 (.cons p13 (.cons p239 (.cons p251 .nil))))) (by decide +kernel)
private theorem p834857 : Nat.Prime 834857 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (53, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p179 .nil)))) (by decide +kernel)
private theorem p10961672411 : Nat.Prime 10961672411 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (101, 1), (834857, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p101 (.cons p834857 .nil))))) (by decide +kernel)
private theorem row26173 : Covered 26173 26174 :=
  one (certified_pair (j:=26173) (d:=1209) p10961669993 p10961672411 (by decide +kernel))
private theorem p336521 : Nat.Prime 336521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (47, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p179 .nil)))) (by decide +kernel)
private theorem p10962508097 : Nat.Prime 10962508097 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (509, 1), (336521, 1)]) (.cons p2 (.cons p509 (.cons p336521 .nil))) (by decide +kernel)
private theorem p7955377 : Nat.Prime 7955377 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (13, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p19 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p10962509507 : Nat.Prime 10962509507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (53, 1), (7955377, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p7955377 .nil)))) (by decide +kernel)
private theorem row26174 : Covered 26174 26175 :=
  one (certified_pair (j:=26174) (d:=705) p10962508097 p10962509507 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p10963346239 : Nat.Prime 10963346239 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (29, 1), (1223, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p1223 (.cons p1321 .nil)))))) (by decide +kernel)
private theorem p23057 : Nat.Prime 23057 :=
  certified_prime (a:=5) (f:=[(2, 4), (11, 1), (131, 1)]) (.cons p2 (.cons p11 (.cons p131 .nil))) (by decide +kernel)
private theorem p553369 : Nat.Prime 553369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23057, 1)]) (.cons p2 (.cons p3 (.cons p23057 .nil))) (by decide +kernel)
private theorem p10963346629 : Nat.Prime 10963346629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (127, 1), (553369, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 (.cons p553369 .nil))))) (by decide +kernel)
private theorem row26175 : Covered 26175 26176 :=
  one (certified_pair (j:=26175) (d:=195) p10963346239 p10963346629 (by decide +kernel))
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p716707 : Nat.Prime 716707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1373 .nil)))) (by decide +kernel)
private theorem p10964183687 : Nat.Prime 10964183687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7649, 1), (716707, 1)]) (.cons p2 (.cons p7649 (.cons p716707 .nil))) (by decide +kernel)
private theorem p31873 : Nat.Prime 31873 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p85999 : Nat.Prime 85999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1303 .nil)))) (by decide +kernel)
private theorem p10964184509 : Nat.Prime 10964184509 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31873, 1), (85999, 1)]) (.cons p2 (.cons p31873 (.cons p85999 .nil))) (by decide +kernel)
private theorem row26176 : Covered 26176 26177 :=
  one (certified_pair (j:=26176) (d:=411) p10964183687 p10964184509 (by decide +kernel))
private theorem p57710641 : Nat.Prime 57710641 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (53, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p53 (.cons p349 .nil)))))) (by decide +kernel)
private theorem p10965021791 : Nat.Prime 10965021791 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (19, 1), (57710641, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p57710641 .nil)))) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p10965021797 : Nat.Prime 10965021797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 2), (1277, 2)]) (.cons p2 (.cons p41 (.cons p1277 .nil))) (by decide +kernel)
private theorem row26177 : Covered 26177 26178 :=
  one (certified_pair (j:=26177) (d:=3) p10965021791 p10965021797 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p79283 : Nat.Prime 79283 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (809, 1)]) (.cons p2 (.cons p7 (.cons p809 .nil))) (by decide +kernel)
private theorem p158567 : Nat.Prime 158567 :=
  certified_prime (a:=5) (f:=[(2, 1), (79283, 1)]) (.cons p2 (.cons p79283 .nil)) (by decide +kernel)
private theorem p10965859453 : Nat.Prime 10965859453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (113, 1), (158567, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 (.cons p158567 .nil))))) (by decide +kernel)
private theorem p20879 : Nat.Prime 20879 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p10965859591 : Nat.Prime 10965859591 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (41, 1), (61, 1), (20879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p61 (.cons p20879 .nil))))))) (by decide +kernel)
private theorem row26178 : Covered 26178 26179 :=
  one (certified_pair (j:=26178) (d:=69) p10965859453 p10965859591 (by decide +kernel))
private theorem p23333 : Nat.Prime 23333 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (307, 1)]) (.cons p2 (.cons p19 (.cons p307 .nil))) (by decide +kernel)
private theorem p35606159 : Nat.Prime 35606159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (109, 1), (23333, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p23333 .nil)))) (by decide +kernel)
private theorem p10966696973 : Nat.Prime 10966696973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (35606159, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p35606159 .nil)))) (by decide +kernel)
private theorem p54401 : Nat.Prime 54401 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 2), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10966697591 : Nat.Prime 10966697591 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (1061, 1), (54401, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1061 (.cons p54401 .nil))))) (by decide +kernel)
private theorem row26179 : Covered 26179 26180 :=
  one (certified_pair (j:=26179) (d:=309) p10966696973 p10966697591 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p331907 : Nat.Prime 331907 :=
  certified_prime (a:=2) (f:=[(2, 1), (263, 1), (631, 1)]) (.cons p2 (.cons p263 (.cons p631 .nil))) (by decide +kernel)
private theorem p10967534909 : Nat.Prime 10967534909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (751, 1), (331907, 1)]) (.cons p2 (.cons p11 (.cons p751 (.cons p331907 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2307983 : Nat.Prime 2307983 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (47, 1), (571, 1)]) (.cons p2 (.cons p43 (.cons p47 (.cons p571 .nil)))) (by decide +kernel)
private theorem p498524329 : Nat.Prime 498524329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (2307983, 1)]) (.cons p2 (.cons p3 (.cons p2307983 .nil))) (by decide +kernel)
private theorem p10967535239 : Nat.Prime 10967535239 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (498524329, 1)]) (.cons p2 (.cons p11 (.cons p498524329 .nil))) (by decide +kernel)
private theorem row26180 : Covered 26180 26181 :=
  one (certified_pair (j:=26180) (d:=165) p10967534909 p10967535239 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p10968372769 : Nat.Prime 10968372769 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 5), (3, 1), (103, 1), (907, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p907 (.cons p1223 .nil))))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p14387 : Nat.Prime 14387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7193, 1)]) (.cons p2 (.cons p7193 .nil)) (by decide +kernel)
private theorem p86323 : Nat.Prime 86323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (14387, 1)]) (.cons p2 (.cons p3 (.cons p14387 .nil))) (by decide +kernel)
private theorem p10968373027 : Nat.Prime 10968373027 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (3, 3), (13, 1), (181, 1), (86323, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p181 (.cons p86323 .nil))))) (by decide +kernel)
private theorem row26181 : Covered 26181 26182 :=
  one (certified_pair (j:=26181) (d:=129) p10968372769 p10968373027 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p49547 : Nat.Prime 49547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3539, 1)]) (.cons p2 (.cons p7 (.cons p3539 .nil))) (by decide +kernel)
private theorem p10969210331 : Nat.Prime 10969210331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13, 2), (131, 1), (49547, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p131 (.cons p49547 .nil))))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p22859 : Nat.Prime 22859 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1039, 1)]) (.cons p2 (.cons p11 (.cons p1039 .nil))) (by decide +kernel)
private theorem p10969211177 : Nat.Prime 10969211177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (19, 1), (41, 1), (22859, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p41 (.cons p22859 .nil)))))) (by decide +kernel)
private theorem row26182 : Covered 26182 26183 :=
  one (certified_pair (j:=26182) (d:=423) p10969210331 p10969211177 (by decide +kernel))
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p50119 : Nat.Prime 50119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8353, 1)]) (.cons p2 (.cons p3 (.cons p8353 .nil))) (by decide +kernel)
private theorem p8019041 : Nat.Prime 8019041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (50119, 1)]) (.cons p2 (.cons p5 (.cons p50119 .nil))) (by decide +kernel)
private theorem p2742512023 : Nat.Prime 2742512023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (8019041, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p8019041 .nil)))) (by decide +kernel)
private theorem p10970048093 : Nat.Prime 10970048093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2742512023, 1)]) (.cons p2 (.cons p2742512023 .nil)) (by decide +kernel)
private theorem p6221 : Nat.Prime 6221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p9281 : Nat.Prime 9281 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p10970049191 : Nat.Prime 10970049191 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (19, 1), (6221, 1), (9281, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p6221 (.cons p9281 .nil))))) (by decide +kernel)
private theorem row26183 : Covered 26183 26184 :=
  one (certified_pair (j:=26183) (d:=549) p10970048093 p10970049191 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p51769 : Nat.Prime 51769 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p10970886481 : Nat.Prime 10970886481 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 4), (3, 1), (5, 1), (883, 1), (51769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p883 (.cons p51769 .nil))))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p1828481107 : Nat.Prime 1828481107 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (347, 1), (593, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p593 (.cons p1481 .nil))))) (by decide +kernel)
private theorem p10970886643 : Nat.Prime 10970886643 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1828481107, 1)]) (.cons p2 (.cons p3 (.cons p1828481107 .nil))) (by decide +kernel)
private theorem row26184 : Covered 26184 26185 :=
  one (certified_pair (j:=26184) (d:=81) p10970886481 p10970886643 (by decide +kernel))
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p1415341 : Nat.Prime 1415341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (2621, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2621 .nil)))) (by decide +kernel)
private theorem p144364783 : Nat.Prime 144364783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (1415341, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1415341 .nil)))) (by decide +kernel)
private theorem p10971723509 : Nat.Prime 10971723509 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (144364783, 1)]) (.cons p2 (.cons p19 (.cons p144364783 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p15071051 : Nat.Prime 15071051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (383, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p383 (.cons p787 .nil)))) (by decide +kernel)
private theorem p30142103 : Nat.Prime 30142103 :=
  certified_prime (a:=5) (f:=[(2, 1), (15071051, 1)]) (.cons p2 (.cons p15071051 .nil)) (by decide +kernel)
private theorem p421989443 : Nat.Prime 421989443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (30142103, 1)]) (.cons p2 (.cons p7 (.cons p30142103 .nil))) (by decide +kernel)
private theorem p10971725519 : Nat.Prime 10971725519 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (13, 1), (421989443, 1)]) (.cons p2 (.cons p13 (.cons p421989443 .nil))) (by decide +kernel)
private theorem row26185 : Covered 26185 26186 :=
  one (certified_pair (j:=26185) (d:=1005) p10971723509 p10971725519 (by decide +kernel))
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p34289257 : Nat.Prime 34289257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (317, 1), (4507, 1)]) (.cons p2 (.cons p3 (.cons p317 (.cons p4507 .nil)))) (by decide +kernel)
private theorem p5486281121 : Nat.Prime 5486281121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (34289257, 1)]) (.cons p2 (.cons p5 (.cons p34289257 .nil))) (by decide +kernel)
private theorem p10972562243 : Nat.Prime 10972562243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5486281121, 1)]) (.cons p2 (.cons p5486281121 .nil)) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p36791 : Nat.Prime 36791 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p283 .nil)))) (by decide +kernel)
private theorem p735821 : Nat.Prime 735821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (36791, 1)]) (.cons p2 (.cons p5 (.cons p36791 .nil))) (by decide +kernel)
private theorem p10972562753 : Nat.Prime 10972562753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (233, 1), (735821, 1)]) (.cons p2 (.cons p233 (.cons p735821 .nil))) (by decide +kernel)
private theorem row26186 : Covered 26186 26187 :=
  one (certified_pair (j:=26186) (d:=255) p10972562243 p10972562753 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p10973400439 : Nat.Prime 10973400439 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (1163, 1), (1571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p1163 (.cons p1571 .nil))))))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p8539 : Nat.Prime 8539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p10973400589 : Nat.Prime 10973400589 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (73, 1), (163, 1), (8539, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p163 (.cons p8539 .nil))))) (by decide +kernel)
private theorem row26187 : Covered 26187 26188 :=
  one (certified_pair (j:=26187) (d:=75) p10973400439 p10973400589 (by decide +kernel))
private theorem p17815321 : Nat.Prime 17815321 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (41, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p10974237737 : Nat.Prime 10974237737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (17815321, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17815321 .nil)))) (by decide +kernel)
private theorem p3060301 : Nat.Prime 3060301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (101, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p10974239387 : Nat.Prime 10974239387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (163, 1), (3060301, 1)]) (.cons p2 (.cons p11 (.cons p163 (.cons p3060301 .nil)))) (by decide +kernel)
private theorem row26188 : Covered 26188 26189 :=
  one (certified_pair (j:=26188) (d:=825) p10974237737 p10974239387 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p10975076531 : Nat.Prime 10975076531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (37, 1), (1489, 1), (1811, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p1489 (.cons p1811 .nil)))))) (by decide +kernel)
private theorem p5237 : Nat.Prime 5237 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p18538981 : Nat.Prime 18538981 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1), (5237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p5237 .nil))))) (by decide +kernel)
private theorem p10975076753 : Nat.Prime 10975076753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (37, 1), (18538981, 1)]) (.cons p2 (.cons p37 (.cons p18538981 .nil))) (by decide +kernel)
private theorem row26189 : Covered 26189 26190 :=
  one (certified_pair (j:=26189) (d:=111) p10975076531 p10975076753 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p10975914361 : Nat.Prime 10975914361 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (3803, 1), (8017, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3803 (.cons p8017 .nil))))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p10975915147 : Nat.Prime 10975915147 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (73, 1), (317, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p73 (.cons p317 (.cons p491 .nil))))))) (by decide +kernel)
private theorem row26190 : Covered 26190 26191 :=
  one (certified_pair (j:=26190) (d:=393) p10975914361 p10975915147 (by decide +kernel))
private theorem p10303 : Nat.Prime 10303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p41213 : Nat.Prime 41213 :=
  certified_prime (a:=2) (f:=[(2, 2), (10303, 1)]) (.cons p2 (.cons p10303 .nil)) (by decide +kernel)
private theorem p10976752847 : Nat.Prime 10976752847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (43, 1), (163, 1), (41213, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p163 (.cons p41213 .nil))))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p652291 : Nat.Prime 652291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1279 .nil))))) (by decide +kernel)
private theorem p10976752949 : Nat.Prime 10976752949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (601, 1), (652291, 1)]) (.cons p2 (.cons p7 (.cons p601 (.cons p652291 .nil)))) (by decide +kernel)
private theorem row26191 : Covered 26191 26192 :=
  one (certified_pair (j:=26191) (d:=51) p10976752847 p10976752949 (by decide +kernel))
private theorem p6089 : Nat.Prime 6089 :=
  certified_prime (a:=3) (f:=[(2, 3), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p6829 : Nat.Prime 6829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p2744397547 : Nat.Prime 2744397547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (6089, 1), (6829, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6089 (.cons p6829 .nil))))) (by decide +kernel)
private theorem p10977590189 : Nat.Prime 10977590189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2744397547, 1)]) (.cons p2 (.cons p2744397547 .nil)) (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p180043 : Nat.Prime 180043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p811 .nil)))) (by decide +kernel)
private theorem p1080259 : Nat.Prime 1080259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (180043, 1)]) (.cons p2 (.cons p3 (.cons p180043 .nil))) (by decide +kernel)
private theorem p10977591959 : Nat.Prime 10977591959 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5081, 1), (1080259, 1)]) (.cons p2 (.cons p5081 (.cons p1080259 .nil))) (by decide +kernel)
private theorem row26192 : Covered 26192 26193 :=
  one (certified_pair (j:=26192) (d:=885) p10977590189 p10977591959 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p355427 : Nat.Prime 355427 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (2503, 1)]) (.cons p2 (.cons p71 (.cons p2503 .nil))) (by decide +kernel)
private theorem p304956367 : Nat.Prime 304956367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (355427, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p355427 .nil))))) (by decide +kernel)
private theorem p10978429213 : Nat.Prime 10978429213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (304956367, 1)]) (.cons p2 (.cons p3 (.cons p304956367 .nil))) (by decide +kernel)
private theorem p10455647 : Nat.Prime 10455647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (181, 1), (1699, 1)]) (.cons p2 (.cons p17 (.cons p181 (.cons p1699 .nil)))) (by decide +kernel)
private theorem p10978429351 : Nat.Prime 10978429351 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (10455647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p10455647 .nil))))) (by decide +kernel)
private theorem row26193 : Covered 26193 26194 :=
  one (certified_pair (j:=26193) (d:=69) p10978429213 p10978429351 (by decide +kernel))
private theorem p112603 : Nat.Prime 112603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 .nil)))) (by decide +kernel)
private theorem p450413 : Nat.Prime 450413 :=
  certified_prime (a:=2) (f:=[(2, 2), (112603, 1)]) (.cons p2 (.cons p112603 .nil)) (by decide +kernel)
private theorem p249528803 : Nat.Prime 249528803 :=
  certified_prime (a:=2) (f:=[(2, 1), (277, 1), (450413, 1)]) (.cons p2 (.cons p277 (.cons p450413 .nil))) (by decide +kernel)
private theorem p10979267333 : Nat.Prime 10979267333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (249528803, 1)]) (.cons p2 (.cons p11 (.cons p249528803 .nil))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p10979267711 : Nat.Prime 10979267711 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (503, 1), (829, 1), (2633, 1)]) (.cons p2 (.cons p5 (.cons p503 (.cons p829 (.cons p2633 .nil))))) (by decide +kernel)
private theorem row26194 : Covered 26194 26195 :=
  one (certified_pair (j:=26194) (d:=189) p10979267333 p10979267711 (by decide +kernel))
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p233371 : Nat.Prime 233371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2593 .nil)))) (by decide +kernel)
private theorem p10980105551 : Nat.Prime 10980105551 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (941, 1), (233371, 1)]) (.cons p2 (.cons p5 (.cons p941 (.cons p233371 .nil)))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10980106037 : Nat.Prime 10980106037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (53, 1), (79, 1), (257, 1), (2551, 1)]) (.cons p2 (.cons p53 (.cons p79 (.cons p257 (.cons p2551 .nil))))) (by decide +kernel)
private theorem row26195 : Covered 26195 26196 :=
  one (certified_pair (j:=26195) (d:=243) p10980105551 p10980106037 (by decide +kernel))
private theorem p43451 : Nat.Prime 43451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1564237 : Nat.Prime 1564237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43451, 1)]) (.cons p2 (.cons p3 (.cons p43451 .nil))) (by decide +kernel)
private theorem p610052431 : Nat.Prime 610052431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (1564237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1564237 .nil))))) (by decide +kernel)
private theorem p10980943759 : Nat.Prime 10980943759 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (610052431, 1)]) (.cons p2 (.cons p3 (.cons p610052431 .nil))) (by decide +kernel)
private theorem p36793 : Nat.Prime 36793 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p10980944437 : Nat.Prime 10980944437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (36793, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p19 (.cons p36793 .nil))))))) (by decide +kernel)
private theorem row26196 : Covered 26196 26197 :=
  one (certified_pair (j:=26196) (d:=339) p10980943759 p10980944437 (by decide +kernel))
private theorem p12451 : Nat.Prime 12451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p36605941 : Nat.Prime 36605941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (12451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p12451 .nil))))) (by decide +kernel)
private theorem p1098178231 : Nat.Prime 1098178231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (36605941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p36605941 .nil)))) (by decide +kernel)
private theorem p10981782311 : Nat.Prime 10981782311 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1098178231, 1)]) (.cons p2 (.cons p5 (.cons p1098178231 .nil))) (by decide +kernel)
private theorem p679229 : Nat.Prime 679229 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (43, 1), (359, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p359 .nil)))) (by decide +kernel)
private theorem p1358459 : Nat.Prime 1358459 :=
  certified_prime (a:=2) (f:=[(2, 1), (679229, 1)]) (.cons p2 (.cons p679229 .nil)) (by decide +kernel)
private theorem p10981782557 : Nat.Prime 10981782557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43, 1), (47, 1), (1358459, 1)]) (.cons p2 (.cons p43 (.cons p47 (.cons p1358459 .nil)))) (by decide +kernel)
private theorem row26197 : Covered 26197 26198 :=
  one (certified_pair (j:=26197) (d:=123) p10981782311 p10981782557 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4471751 : Nat.Prime 4471751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (31, 1), (577, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p577 .nil)))) (by decide +kernel)
private theorem p10982620457 : Nat.Prime 10982620457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (307, 1), (4471751, 1)]) (.cons p2 (.cons p307 (.cons p4471751 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p10982621147 : Nat.Prime 10982621147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (29, 1), (547, 1), (2909, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p29 (.cons p547 (.cons p2909 .nil)))))) (by decide +kernel)
private theorem row26198 : Covered 26198 26199 :=
  one (certified_pair (j:=26198) (d:=345) p10982620457 p10982621147 (by decide +kernel))
private theorem p8429 : Nat.Prime 8429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p9049 : Nat.Prime 9049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p152548043 : Nat.Prime 152548043 :=
  certified_prime (a:=2) (f:=[(2, 1), (8429, 1), (9049, 1)]) (.cons p2 (.cons p8429 (.cons p9049 .nil))) (by decide +kernel)
private theorem p305096087 : Nat.Prime 305096087 :=
  certified_prime (a:=5) (f:=[(2, 1), (152548043, 1)]) (.cons p2 (.cons p152548043 .nil)) (by decide +kernel)
private theorem p10983459133 : Nat.Prime 10983459133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (305096087, 1)]) (.cons p2 (.cons p3 (.cons p305096087 .nil))) (by decide +kernel)
private theorem p10983459271 : Nat.Prime 10983459271 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (79, 1), (271, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 (.cons p271 (.cons p349 .nil))))))) (by decide +kernel)
private theorem row26199 : Covered 26199 26200 :=
  one (certified_pair (j:=26199) (d:=69) p10983459133 p10983459271 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1111771 : Nat.Prime 1111771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p10984297481 : Nat.Prime 10984297481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (19, 1), (1111771, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p1111771 .nil))))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p36559 : Nat.Prime 36559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p10984297787 : Nat.Prime 10984297787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (1951, 1), (36559, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1951 (.cons p36559 .nil))))) (by decide +kernel)
private theorem row26200 : Covered 26200 26201 :=
  one (certified_pair (j:=26200) (d:=153) p10984297481 p10984297787 (by decide +kernel))
private theorem p24853249 : Nat.Prime 24853249 :=
  certified_prime (a:=13) (f:=[(2, 8), (3, 2), (7, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p67 .nil))))) (by decide +kernel)
private theorem p10985136059 : Nat.Prime 10985136059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (24853249, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p24853249 .nil)))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p112249 : Nat.Prime 112249 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 2), (1559, 1)]) (.cons p2 (.cons p3 (.cons p1559 .nil))) (by decide +kernel)
private theorem p10985136137 : Nat.Prime 10985136137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (941, 1), (112249, 1)]) (.cons p2 (.cons p13 (.cons p941 (.cons p112249 .nil)))) (by decide +kernel)
private theorem row26201 : Covered 26201 26202 :=
  one (certified_pair (j:=26201) (d:=39) p10985136059 p10985136137 (by decide +kernel))
private theorem p366419 : Nat.Prime 366419 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (829, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p829 .nil)))) (by decide +kernel)
private theorem p10985974459 : Nat.Prime 10985974459 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (19, 1), (263, 1), (366419, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p263 (.cons p366419 .nil))))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p9679 : Nat.Prime 9679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p1613 .nil))) (by decide +kernel)
private theorem p47293 : Nat.Prime 47293 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p563 .nil)))) (by decide +kernel)
private theorem p10985974729 : Nat.Prime 10985974729 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (9679, 1), (47293, 1)]) (.cons p2 (.cons p3 (.cons p9679 (.cons p47293 .nil)))) (by decide +kernel)
private theorem row26202 : Covered 26202 26203 :=
  one (certified_pair (j:=26202) (d:=135) p10985974459 p10985974729 (by decide +kernel))
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p1998329 : Nat.Prime 1998329 :=
  certified_prime (a:=3) (f:=[(2, 3), (439, 1), (569, 1)]) (.cons p2 (.cons p439 (.cons p569 .nil))) (by decide +kernel)
private theorem p10986812843 : Nat.Prime 10986812843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2749, 1), (1998329, 1)]) (.cons p2 (.cons p2749 (.cons p1998329 .nil))) (by decide +kernel)
private theorem p416167 : Nat.Prime 416167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (139, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p499 .nil)))) (by decide +kernel)
private theorem p2497003 : Nat.Prime 2497003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (416167, 1)]) (.cons p2 (.cons p3 (.cons p416167 .nil))) (by decide +kernel)
private theorem p54934067 : Nat.Prime 54934067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2497003, 1)]) (.cons p2 (.cons p11 (.cons p2497003 .nil))) (by decide +kernel)
private theorem p10986813401 : Nat.Prime 10986813401 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (54934067, 1)]) (.cons p2 (.cons p5 (.cons p54934067 .nil))) (by decide +kernel)
private theorem row26203 : Covered 26203 26204 :=
  one (certified_pair (j:=26203) (d:=279) p10986812843 p10986813401 (by decide +kernel))
private theorem p4903 : Nat.Prime 4903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p49031 : Nat.Prime 49031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (4903, 1)]) (.cons p2 (.cons p5 (.cons p4903 .nil))) (by decide +kernel)
private theorem p10987650977 : Nat.Prime 10987650977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (47, 1), (149, 1), (49031, 1)]) (.cons p2 (.cons p47 (.cons p149 (.cons p49031 .nil)))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p166273 : Nat.Prime 166273 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p10987652387 : Nat.Prime 10987652387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (37, 1), (47, 1), (166273, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p47 (.cons p166273 .nil))))) (by decide +kernel)
private theorem row26204 : Covered 26204 26205 :=
  one (certified_pair (j:=26204) (d:=705) p10987650977 p10987652387 (by decide +kernel))
private theorem p9949 : Nat.Prime 9949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p829 .nil))) (by decide +kernel)
private theorem p596941 : Nat.Prime 596941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (9949, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9949 .nil)))) (by decide +kernel)
private theorem p10988489929 : Nat.Prime 10988489929 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (13, 1), (59, 1), (596941, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p596941 .nil))))) (by decide +kernel)
private theorem p30187 : Nat.Prime 30187 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10988490619 : Nat.Prime 10988490619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 5), (7, 1), (107, 1), (30187, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p30187 .nil))))) (by decide +kernel)
private theorem row26205 : Covered 26205 26206 :=
  one (certified_pair (j:=26205) (d:=345) p10988489929 p10988490619 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p1124113 : Nat.Prime 1124113 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (11, 1), (2129, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2129 .nil)))) (by decide +kernel)
private theorem p58453877 : Nat.Prime 58453877 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1124113, 1)]) (.cons p2 (.cons p13 (.cons p1124113 .nil))) (by decide +kernel)
private theorem p10989328877 : Nat.Prime 10989328877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47, 1), (58453877, 1)]) (.cons p2 (.cons p47 (.cons p58453877 .nil))) (by decide +kernel)
private theorem p686833057 : Nat.Prime 686833057 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (13, 1), (73, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p73 (.cons p359 .nil)))))) (by decide +kernel)
private theorem p2747332229 : Nat.Prime 2747332229 :=
  certified_prime (a:=2) (f:=[(2, 2), (686833057, 1)]) (.cons p2 (.cons p686833057 .nil)) (by decide +kernel)
private theorem p5494664459 : Nat.Prime 5494664459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2747332229, 1)]) (.cons p2 (.cons p2747332229 .nil)) (by decide +kernel)
private theorem p10989328919 : Nat.Prime 10989328919 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5494664459, 1)]) (.cons p2 (.cons p5494664459 .nil)) (by decide +kernel)
private theorem row26206 : Covered 26206 26207 :=
  one (certified_pair (j:=26206) (d:=21) p10989328877 p10989328919 (by decide +kernel))
private theorem p9833 : Nat.Prime 9833 :=
  certified_prime (a:=3) (f:=[(2, 3), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p10990167107 : Nat.Prime 10990167107 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (17, 1), (71, 1), (463, 1), (9833, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p463 (.cons p9833 .nil))))) (by decide +kernel)
private theorem p10990168001 : Nat.Prime 10990168001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 3), (7, 1), (229, 1), (857, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p229 (.cons p857 .nil))))) (by decide +kernel)
private theorem row26207 : Covered 26207 26208 :=
  one (certified_pair (j:=26207) (d:=447) p10990167107 p10990168001 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p21107 : Nat.Prime 21107 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (173, 1)]) (.cons p2 (.cons p61 (.cons p173 .nil))) (by decide +kernel)
private theorem p70455167 : Nat.Prime 70455167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1669, 1), (21107, 1)]) (.cons p2 (.cons p1669 (.cons p21107 .nil))) (by decide +kernel)
private theorem p10991006053 : Nat.Prime 10991006053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (70455167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p70455167 .nil)))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p20903 : Nat.Prime 20903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1493, 1)]) (.cons p2 (.cons p7 (.cons p1493 .nil))) (by decide +kernel)
private theorem p10991006431 : Nat.Prime 10991006431 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (1031, 1), (20903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1031 (.cons p20903 .nil)))))) (by decide +kernel)
private theorem row26208 : Covered 26208 26209 :=
  one (certified_pair (j:=26208) (d:=189) p10991006053 p10991006431 (by decide +kernel))
private theorem p23761 : Nat.Prime 23761 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2138491 : Nat.Prime 2138491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (23761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23761 .nil)))) (by decide +kernel)
private theorem p10991843741 : Nat.Prime 10991843741 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (257, 1), (2138491, 1)]) (.cons p2 (.cons p5 (.cons p257 (.cons p2138491 .nil)))) (by decide +kernel)
private theorem p4132273 : Nat.Prime 4132273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (23, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p197 .nil))))) (by decide +kernel)
private theorem p5495923091 : Nat.Prime 5495923091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (4132273, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p4132273 .nil))))) (by decide +kernel)
private theorem p10991846183 : Nat.Prime 10991846183 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5495923091, 1)]) (.cons p2 (.cons p5495923091 .nil)) (by decide +kernel)
private theorem row26209 : Covered 26209 26210 :=
  one (certified_pair (j:=26209) (d:=1221) p10991843741 p10991846183 (by decide +kernel))
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p727799 : Nat.Prime 727799 :=
  certified_prime (a:=7) (f:=[(2, 1), (103, 1), (3533, 1)]) (.cons p2 (.cons p103 (.cons p3533 .nil))) (by decide +kernel)
private theorem p1455599 : Nat.Prime 1455599 :=
  certified_prime (a:=13) (f:=[(2, 1), (727799, 1)]) (.cons p2 (.cons p727799 .nil)) (by decide +kernel)
private theorem p1374085457 : Nat.Prime 1374085457 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 1), (1455599, 1)]) (.cons p2 (.cons p59 (.cons p1455599 .nil))) (by decide +kernel)
private theorem p10992683657 : Nat.Prime 10992683657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1374085457, 1)]) (.cons p2 (.cons p1374085457 .nil)) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p38393 : Nat.Prime 38393 :=
  certified_prime (a:=3) (f:=[(2, 3), (4799, 1)]) (.cons p2 (.cons p4799 .nil)) (by decide +kernel)
private theorem p1099268377 : Nat.Prime 1099268377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1193, 1), (38393, 1)]) (.cons p2 (.cons p3 (.cons p1193 (.cons p38393 .nil)))) (by decide +kernel)
private theorem p10992683771 : Nat.Prime 10992683771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1099268377, 1)]) (.cons p2 (.cons p5 (.cons p1099268377 .nil))) (by decide +kernel)
private theorem row26210 : Covered 26210 26211 :=
  one (certified_pair (j:=26210) (d:=57) p10992683657 p10992683771 (by decide +kernel))
private theorem p7691 : Nat.Prime 7691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p769 .nil))) (by decide +kernel)
private theorem p15383 : Nat.Prime 15383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7691, 1)]) (.cons p2 (.cons p7691 .nil)) (by decide +kernel)
private theorem p39703 : Nat.Prime 39703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p509 .nil)))) (by decide +kernel)
private theorem p10993522483 : Nat.Prime 10993522483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (15383, 1), (39703, 1)]) (.cons p2 (.cons p3 (.cons p15383 (.cons p39703 .nil)))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p10993522513 : Nat.Prime 10993522513 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (751, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p751 (.cons p2293 .nil)))))) (by decide +kernel)
private theorem row26211 : Covered 26211 26212 :=
  one (certified_pair (j:=26211) (d:=15) p10993522483 p10993522513 (by decide +kernel))
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p10994361281 : Nat.Prime 10994361281 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (7, 2), (107, 1), (6553, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p107 (.cons p6553 .nil))))) (by decide +kernel)
private theorem p208891 : Nat.Prime 208891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p211 .nil))))) (by decide +kernel)
private theorem p1253347 : Nat.Prime 1253347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (208891, 1)]) (.cons p2 (.cons p3 (.cons p208891 .nil))) (by decide +kernel)
private theorem p7520083 : Nat.Prime 7520083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1253347, 1)]) (.cons p2 (.cons p3 (.cons p1253347 .nil))) (by decide +kernel)
private theorem p10994361347 : Nat.Prime 10994361347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (43, 1), (7520083, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p7520083 .nil)))) (by decide +kernel)
private theorem row26212 : Covered 26212 26213 :=
  one (certified_pair (j:=26212) (d:=33) p10994361281 p10994361347 (by decide +kernel))
private theorem p8821 : Nat.Prime 8821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p15581 : Nat.Prime 15581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p10995200081 : Nat.Prime 10995200081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (8821, 1), (15581, 1)]) (.cons p2 (.cons p5 (.cons p8821 (.cons p15581 .nil)))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p6037 : Nat.Prime 6037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p905551 : Nat.Prime 905551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (6037, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6037 .nil)))) (by decide +kernel)
private theorem p10995200243 : Nat.Prime 10995200243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (467, 1), (905551, 1)]) (.cons p2 (.cons p13 (.cons p467 (.cons p905551 .nil)))) (by decide +kernel)
private theorem row26213 : Covered 26213 26214 :=
  one (certified_pair (j:=26213) (d:=81) p10995200081 p10995200243 (by decide +kernel))
private theorem p32957 : Nat.Prime 32957 :=
  certified_prime (a:=12) (f:=[(2, 2), (7, 1), (11, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p107 .nil)))) (by decide +kernel)
private theorem p10996037137 : Nat.Prime 10996037137 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 2), (7, 1), (331, 1), (32957, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 (.cons p32957 .nil))))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p208519 : Nat.Prime 208519 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (23, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1511 .nil)))) (by decide +kernel)
private theorem p10996040947 : Nat.Prime 10996040947 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (47, 1), (208519, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p47 (.cons p208519 .nil)))))) (by decide +kernel)
private theorem row26214 : Covered 26214 26215 :=
  one (certified_pair (j:=26214) (d:=1905) p10996037137 p10996040947 (by decide +kernel))
private theorem p46867 : Nat.Prime 46867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p107 .nil)))) (by decide +kernel)
private theorem p3280691 : Nat.Prime 3280691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (46867, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p46867 .nil)))) (by decide +kernel)
private theorem p6561383 : Nat.Prime 6561383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3280691, 1)]) (.cons p2 (.cons p3280691 .nil)) (by decide +kernel)
private theorem p10996877909 : Nat.Prime 10996877909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (419, 1), (6561383, 1)]) (.cons p2 (.cons p419 (.cons p6561383 .nil))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p5520521 : Nat.Prime 5520521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (79, 1), (1747, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p66246253 : Nat.Prime 66246253 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5520521, 1)]) (.cons p2 (.cons p3 (.cons p5520521 .nil))) (by decide +kernel)
private theorem p10996877999 : Nat.Prime 10996877999 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (83, 1), (66246253, 1)]) (.cons p2 (.cons p83 (.cons p66246253 .nil))) (by decide +kernel)
private theorem row26215 : Covered 26215 26216 :=
  one (certified_pair (j:=26215) (d:=45) p10996877909 p10996877999 (by decide +kernel))
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p309481 : Nat.Prime 309481 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (2579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2579 .nil)))) (by decide +kernel)
private theorem p10997716817 : Nat.Prime 10997716817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (2221, 1), (309481, 1)]) (.cons p2 (.cons p2221 (.cons p309481 .nil))) (by decide +kernel)
private theorem p1134487 : Nat.Prime 1134487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (47, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p149 .nil)))) (by decide +kernel)
private theorem p10997716979 : Nat.Prime 10997716979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (131, 1), (1134487, 1)]) (.cons p2 (.cons p37 (.cons p131 (.cons p1134487 .nil)))) (by decide +kernel)
private theorem row26216 : Covered 26216 26217 :=
  one (certified_pair (j:=26216) (d:=81) p10997716817 p10997716979 (by decide +kernel))
private theorem p82601 : Nat.Prime 82601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p165203 : Nat.Prime 165203 :=
  certified_prime (a:=2) (f:=[(2, 1), (82601, 1)]) (.cons p2 (.cons p82601 .nil)) (by decide +kernel)
private theorem p25110857 : Nat.Prime 25110857 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (165203, 1)]) (.cons p2 (.cons p19 (.cons p165203 .nil))) (by decide +kernel)
private theorem p10998555367 : Nat.Prime 10998555367 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (25110857, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p25110857 .nil)))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p24247 : Nat.Prime 24247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (449, 1)]) (.cons p2 (.cons p3 (.cons p449 .nil))) (by decide +kernel)
private theorem p96989 : Nat.Prime 96989 :=
  certified_prime (a:=2) (f:=[(2, 2), (24247, 1)]) (.cons p2 (.cons p24247 .nil)) (by decide +kernel)
private theorem p2909671 : Nat.Prime 2909671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (96989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p96989 .nil)))) (by decide +kernel)
private theorem p10998556381 : Nat.Prime 10998556381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (2909671, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2909671 .nil))))) (by decide +kernel)
private theorem row26217 : Covered 26217 26218 :=
  one (certified_pair (j:=26217) (d:=507) p10998555367 p10998556381 (by decide +kernel))
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p68711 : Nat.Prime 68711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (6871, 1)]) (.cons p2 (.cons p5 (.cons p6871 .nil))) (by decide +kernel)
private theorem p10999394303 : Nat.Prime 10999394303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (47, 1), (131, 1), (68711, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p131 (.cons p68711 .nil))))) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p10999395461 : Nat.Prime 10999395461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (449, 1), (461, 1), (2657, 1)]) (.cons p2 (.cons p5 (.cons p449 (.cons p461 (.cons p2657 .nil))))) (by decide +kernel)
private theorem row26218 : Covered 26218 26219 :=
  one (certified_pair (j:=26218) (d:=579) p10999394303 p10999395461 (by decide +kernel))
private theorem p275005831 : Nat.Prime 275005831 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (37, 1), (101, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p101 (.cons p223 .nil))))))) (by decide +kernel)
private theorem p11000233241 : Nat.Prime 11000233241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (275005831, 1)]) (.cons p2 (.cons p5 (.cons p275005831 .nil))) (by decide +kernel)
private theorem p26177 : Nat.Prime 26177 :=
  certified_prime (a:=3) (f:=[(2, 6), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p366479 : Nat.Prime 366479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (26177, 1)]) (.cons p2 (.cons p7 (.cons p26177 .nil))) (by decide +kernel)
private theorem p11727329 : Nat.Prime 11727329 :=
  certified_prime (a:=3) (f:=[(2, 5), (366479, 1)]) (.cons p2 (.cons p366479 .nil)) (by decide +kernel)
private theorem p11000234603 : Nat.Prime 11000234603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (67, 1), (11727329, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p11727329 .nil)))) (by decide +kernel)
private theorem row26219 : Covered 26219 26220 :=
  one (certified_pair (j:=26219) (d:=681) p11000233241 p11000234603 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p22697 : Nat.Prime 22697 :=
  certified_prime (a:=3) (f:=[(2, 3), (2837, 1)]) (.cons p2 (.cons p2837 .nil)) (by decide +kernel)
private theorem p590123 : Nat.Prime 590123 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (22697, 1)]) (.cons p2 (.cons p13 (.cons p22697 .nil))) (by decide +kernel)
private theorem p11001072967 : Nat.Prime 11001072967 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (239, 1), (590123, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p239 (.cons p590123 .nil))))) (by decide +kernel)
private theorem p6373 : Nat.Prime 6373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p26193031 : Nat.Prime 26193031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (137, 1), (6373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p6373 .nil))))) (by decide +kernel)
private theorem p11001073021 : Nat.Prime 11001073021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (26193031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p26193031 .nil))))) (by decide +kernel)
private theorem row26220 : Covered 26220 26221 :=
  one (certified_pair (j:=26220) (d:=27) p11001072967 p11001073021 (by decide +kernel))
private theorem p5199391 : Nat.Prime 5199391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (7, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 .nil))))) (by decide +kernel)
private theorem p11001911357 : Nat.Prime 11001911357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 2), (5199391, 1)]) (.cons p2 (.cons p23 (.cons p5199391 .nil))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p35437 : Nat.Prime 35437 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (2953, 1)]) (.cons p2 (.cons p3 (.cons p2953 .nil))) (by decide +kernel)
private theorem p196462729 : Nat.Prime 196462729 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (35437, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p35437 .nil))))) (by decide +kernel)
private theorem p785850917 : Nat.Prime 785850917 :=
  certified_prime (a:=2) (f:=[(2, 2), (196462729, 1)]) (.cons p2 (.cons p196462729 .nil)) (by decide +kernel)
private theorem p11001912839 : Nat.Prime 11001912839 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (785850917, 1)]) (.cons p2 (.cons p7 (.cons p785850917 .nil))) (by decide +kernel)
private theorem row26221 : Covered 26221 26222 :=
  one (certified_pair (j:=26221) (d:=741) p11001911357 p11001912839 (by decide +kernel))
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p289897 : Nat.Prime 289897 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (47, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p257 .nil)))) (by decide +kernel)
private theorem p11002750739 : Nat.Prime 11002750739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (2711, 1), (289897, 1)]) (.cons p2 (.cons p7 (.cons p2711 (.cons p289897 .nil)))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8297 : Nat.Prime 8297 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p61 .nil))) (by decide +kernel)
private theorem p23712827 : Nat.Prime 23712827 :=
  certified_prime (a:=2) (f:=[(2, 1), (1429, 1), (8297, 1)]) (.cons p2 (.cons p1429 (.cons p8297 .nil))) (by decide +kernel)
private theorem p11002751729 : Nat.Prime 11002751729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (29, 1), (23712827, 1)]) (.cons p2 (.cons p29 (.cons p23712827 .nil))) (by decide +kernel)
private theorem row26222 : Covered 26222 26223 :=
  one (certified_pair (j:=26222) (d:=495) p11002750739 p11002751729 (by decide +kernel))
private theorem p17707 : Nat.Prime 17707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p227 .nil)))) (by decide +kernel)
private theorem p11003590183 : Nat.Prime 11003590183 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (31, 1), (257, 1), (17707, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p257 (.cons p17707 .nil)))))) (by decide +kernel)
private theorem p5557369 : Nat.Prime 5557369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (53, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 (.cons p257 .nil))))) (by decide +kernel)
private theorem p11003590621 : Nat.Prime 11003590621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (5557369, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p5557369 .nil))))) (by decide +kernel)
private theorem row26223 : Covered 26223 26224 :=
  one (certified_pair (j:=26223) (d:=219) p11003590183 p11003590621 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11004429221 : Nat.Prime 11004429221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (1993, 1), (5209, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1993 (.cons p5209 .nil))))) (by decide +kernel)
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p173249 : Nat.Prime 173249 :=
  certified_prime (a:=3) (f:=[(2, 6), (2707, 1)]) (.cons p2 (.cons p2707 .nil)) (by decide +kernel)
private theorem p11004429983 : Nat.Prime 11004429983 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (349, 1), (173249, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p349 (.cons p173249 .nil))))) (by decide +kernel)
private theorem row26224 : Covered 26224 26225 :=
  one (certified_pair (j:=26224) (d:=381) p11004429221 p11004429983 (by decide +kernel))
private theorem p29743969 : Nat.Prime 29743969 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (19, 1), (23, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p709 .nil))))) (by decide +kernel)
private theorem p11005268531 : Nat.Prime 11005268531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (29743969, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p29743969 .nil)))) (by decide +kernel)
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p212293 : Nat.Prime 212293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5897, 1)]) (.cons p2 (.cons p3 (.cons p5897 .nil))) (by decide +kernel)
private theorem p687829321 : Nat.Prime 687829321 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 4), (5, 1), (212293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p212293 .nil)))) (by decide +kernel)
private theorem p11005269137 : Nat.Prime 11005269137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (687829321, 1)]) (.cons p2 (.cons p687829321 .nil)) (by decide +kernel)
private theorem row26225 : Covered 26225 26226 :=
  one (certified_pair (j:=26225) (d:=303) p11005268531 p11005269137 (by decide +kernel))
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p67153 : Nat.Prime 67153 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1399, 1)]) (.cons p2 (.cons p3 (.cons p1399 .nil))) (by decide +kernel)
private theorem p11006108089 : Nat.Prime 11006108089 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (6829, 1), (67153, 1)]) (.cons p2 (.cons p3 (.cons p6829 (.cons p67153 .nil)))) (by decide +kernel)
private theorem p1514741 : Nat.Prime 1514741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (1429, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p11006108107 : Nat.Prime 11006108107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (173, 1), (1514741, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 (.cons p1514741 .nil))))) (by decide +kernel)
private theorem row26226 : Covered 26226 26227 :=
  one (certified_pair (j:=26226) (d:=9) p11006108089 p11006108107 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p28368421 : Nat.Prime 28368421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (431, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p431 (.cons p1097 .nil))))) (by decide +kernel)
private theorem p11006947349 : Nat.Prime 11006947349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (97, 1), (28368421, 1)]) (.cons p2 (.cons p97 (.cons p28368421 .nil))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p5503473719 : Nat.Prime 5503473719 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (23, 2), (2131, 1), (2441, 1)]) (.cons p2 (.cons p23 (.cons p2131 (.cons p2441 .nil)))) (by decide +kernel)
private theorem p11006947439 : Nat.Prime 11006947439 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5503473719, 1)]) (.cons p2 (.cons p5503473719 .nil)) (by decide +kernel)
private theorem row26227 : Covered 26227 26228 :=
  one (certified_pair (j:=26227) (d:=45) p11006947349 p11006947439 (by decide +kernel))
private theorem p748829 : Nat.Prime 748829 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (59, 1), (167, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p167 .nil)))) (by decide +kernel)
private theorem p157254091 : Nat.Prime 157254091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (748829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p748829 .nil))))) (by decide +kernel)
private theorem p11007786371 : Nat.Prime 11007786371 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (157254091, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p157254091 .nil)))) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p13997 : Nat.Prime 13997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3499, 1)]) (.cons p2 (.cons p3499 .nil)) (by decide +kernel)
private theorem p111977 : Nat.Prime 111977 :=
  certified_prime (a:=3) (f:=[(2, 3), (13997, 1)]) (.cons p2 (.cons p13997 .nil)) (by decide +kernel)
private theorem p171996673 : Nat.Prime 171996673 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (111977, 1)]) (.cons p2 (.cons p3 (.cons p111977 .nil))) (by decide +kernel)
private theorem p11007787073 : Nat.Prime 11007787073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (171996673, 1)]) (.cons p2 (.cons p171996673 .nil)) (by decide +kernel)
private theorem row26228 : Covered 26228 26229 :=
  one (certified_pair (j:=26228) (d:=351) p11007786371 p11007787073 (by decide +kernel))
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p11008625851 : Nat.Prime 11008625851 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (3, 2), (5, 2), (4423, 1), (5531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4423 (.cons p5531 .nil))))) (by decide +kernel)
private theorem p8951 : Nat.Prime 8951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p17903 : Nat.Prime 17903 :=
  certified_prime (a:=5) (f:=[(2, 1), (8951, 1)]) (.cons p2 (.cons p8951 .nil)) (by decide +kernel)
private theorem p25621 : Nat.Prime 25621 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 .nil))))) (by decide +kernel)
private theorem p11008626313 : Nat.Prime 11008626313 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (17903, 1), (25621, 1)]) (.cons p2 (.cons p3 (.cons p17903 (.cons p25621 .nil)))) (by decide +kernel)
private theorem row26229 : Covered 26229 26230 :=
  one (certified_pair (j:=26229) (d:=231) p11008625851 p11008626313 (by decide +kernel))
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p550473251 : Nat.Prime 550473251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (563, 1), (3911, 1)]) (.cons p2 (.cons p5 (.cons p563 (.cons p3911 .nil)))) (by decide +kernel)
private theorem p11009465021 : Nat.Prime 11009465021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (550473251, 1)]) (.cons p2 (.cons p5 (.cons p550473251 .nil))) (by decide +kernel)
private theorem p56843 : Nat.Prime 56843 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (293, 1)]) (.cons p2 (.cons p97 (.cons p293 .nil))) (by decide +kernel)
private theorem p11009465927 : Nat.Prime 11009465927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (113, 1), (857, 1), (56843, 1)]) (.cons p2 (.cons p113 (.cons p857 (.cons p56843 .nil)))) (by decide +kernel)
private theorem row26230 : Covered 26230 26231 :=
  one (certified_pair (j:=26230) (d:=453) p11009465021 p11009465927 (by decide +kernel))
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p54059 : Nat.Prime 54059 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (179, 1)]) (.cons p2 (.cons p151 (.cons p179 .nil))) (by decide +kernel)
private theorem p11010304649 : Nat.Prime 11010304649 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (3637, 1), (54059, 1)]) (.cons p2 (.cons p7 (.cons p3637 (.cons p54059 .nil)))) (by decide +kernel)
private theorem p1041853 : Nat.Prime 1041853 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (79, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p157 .nil))))) (by decide +kernel)
private theorem p4167413 : Nat.Prime 4167413 :=
  certified_prime (a:=2) (f:=[(2, 2), (1041853, 1)]) (.cons p2 (.cons p1041853 .nil)) (by decide +kernel)
private theorem p11010305147 : Nat.Prime 11010305147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1321, 1), (4167413, 1)]) (.cons p2 (.cons p1321 (.cons p4167413 .nil))) (by decide +kernel)
private theorem row26231 : Covered 26231 26232 :=
  one (certified_pair (j:=26231) (d:=249) p11010304649 p11010305147 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p11011144321 : Nat.Prime 11011144321 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 7), (3, 3), (5, 1), (11, 1), (53, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 (.cons p1093 .nil)))))) (by decide +kernel)
private theorem p11011144387 : Nat.Prime 11011144387 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (31, 1), (151, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p31 (.cons p151 (.cons p1229 .nil))))))) (by decide +kernel)
private theorem row26232 : Covered 26232 26233 :=
  one (certified_pair (j:=26232) (d:=33) p11011144321 p11011144387 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p344189 : Nat.Prime 344189 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (6619, 1)]) (.cons p2 (.cons p13 (.cons p6619 .nil))) (by decide +kernel)
private theorem p11011982867 : Nat.Prime 11011982867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (941, 1), (344189, 1)]) (.cons p2 (.cons p17 (.cons p941 (.cons p344189 .nil)))) (by decide +kernel)
private theorem p286651 : Nat.Prime 286651 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p11011984817 : Nat.Prime 11011984817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 4), (286651, 1)]) (.cons p2 (.cons p7 (.cons p286651 .nil))) (by decide +kernel)
private theorem row26233 : Covered 26233 26234 :=
  one (certified_pair (j:=26233) (d:=975) p11011982867 p11011984817 (by decide +kernel))
private theorem p5297 : Nat.Prime 5297 :=
  certified_prime (a:=3) (f:=[(2, 4), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p17923 : Nat.Prime 17923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p103 .nil)))) (by decide +kernel)
private theorem p11012823197 : Nat.Prime 11012823197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (5297, 1), (17923, 1)]) (.cons p2 (.cons p29 (.cons p5297 (.cons p17923 .nil)))) (by decide +kernel)
private theorem p38729 : Nat.Prime 38729 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (103, 1)]) (.cons p2 (.cons p47 (.cons p103 .nil))) (by decide +kernel)
private theorem p71089 : Nat.Prime 71089 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p1481 .nil))) (by decide +kernel)
private theorem p5506411763 : Nat.Prime 5506411763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (38729, 1), (71089, 1)]) (.cons p2 (.cons p38729 (.cons p71089 .nil))) (by decide +kernel)
private theorem p11012823527 : Nat.Prime 11012823527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5506411763, 1)]) (.cons p2 (.cons p5506411763 .nil)) (by decide +kernel)
private theorem row26234 : Covered 26234 26235 :=
  one (certified_pair (j:=26234) (d:=165) p11012823197 p11012823527 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11013662731 : Nat.Prime 11013662731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (193, 1), (439, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p193 (.cons p439 (.cons p619 .nil))))))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p50989181 : Nat.Prime 50989181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (53, 1), (4373, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p4373 .nil))))) (by decide +kernel)
private theorem p11013663097 : Nat.Prime 11013663097 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 3), (50989181, 1)]) (.cons p2 (.cons p3 (.cons p50989181 .nil))) (by decide +kernel)
private theorem row26235 : Covered 26235 26236 :=
  one (certified_pair (j:=26235) (d:=183) p11013662731 p11013663097 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p5507251163 : Nat.Prime 5507251163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (37, 1), (151, 1), (181, 1), (389, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p151 (.cons p181 (.cons p389 .nil)))))) (by decide +kernel)
private theorem p11014502327 : Nat.Prime 11014502327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5507251163, 1)]) (.cons p2 (.cons p5507251163 .nil)) (by decide +kernel)
private theorem p99961 : Nat.Prime 99961 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p11014502669 : Nat.Prime 11014502669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 2), (163, 1), (99961, 1)]) (.cons p2 (.cons p13 (.cons p163 (.cons p99961 .nil)))) (by decide +kernel)
private theorem row26236 : Covered 26236 26237 :=
  one (certified_pair (j:=26236) (d:=171) p11014502327 p11014502669 (by decide +kernel))
private theorem p6263 : Nat.Prime 6263 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p12527 : Nat.Prime 12527 :=
  certified_prime (a:=5) (f:=[(2, 1), (6263, 1)]) (.cons p2 (.cons p6263 .nil)) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p27479 : Nat.Prime 27479 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (1249, 1)]) (.cons p2 (.cons p11 (.cons p1249 .nil))) (by decide +kernel)
private theorem p5507670929 : Nat.Prime 5507670929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (12527, 1), (27479, 1)]) (.cons p2 (.cons p12527 (.cons p27479 .nil))) (by decide +kernel)
private theorem p11015341859 : Nat.Prime 11015341859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5507670929, 1)]) (.cons p2 (.cons p5507670929 .nil)) (by decide +kernel)
private theorem p11869981 : Nat.Prime 11869981 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (181, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p1093 .nil))))) (by decide +kernel)
private theorem p11015342369 : Nat.Prime 11015342369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (29, 1), (11869981, 1)]) (.cons p2 (.cons p29 (.cons p11869981 .nil))) (by decide +kernel)
private theorem row26237 : Covered 26237 26238 :=
  one (certified_pair (j:=26237) (d:=255) p11015341859 p11015342369 (by decide +kernel))
private theorem p185833 : Nat.Prime 185833 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (29, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p89 .nil)))) (by decide +kernel)
private theorem p14123309 : Nat.Prime 14123309 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (185833, 1)]) (.cons p2 (.cons p19 (.cons p185833 .nil))) (by decide +kernel)
private theorem p28246619 : Nat.Prime 28246619 :=
  certified_prime (a:=2) (f:=[(2, 1), (14123309, 1)]) (.cons p2 (.cons p14123309 .nil)) (by decide +kernel)
private theorem p11016181411 : Nat.Prime 11016181411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (28246619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p28246619 .nil))))) (by decide +kernel)
private theorem p33563 : Nat.Prime 33563 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (173, 1)]) (.cons p2 (.cons p97 (.cons p173 .nil))) (by decide +kernel)
private theorem p11016182113 : Nat.Prime 11016182113 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (263, 1), (33563, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p263 (.cons p33563 .nil))))) (by decide +kernel)
private theorem row26238 : Covered 26238 26239 :=
  one (certified_pair (j:=26238) (d:=351) p11016181411 p11016182113 (by decide +kernel))
private theorem p29531 : Nat.Prime 29531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2953, 1)]) (.cons p2 (.cons p5 (.cons p2953 .nil))) (by decide +kernel)
private theorem p59063 : Nat.Prime 59063 :=
  certified_prime (a:=5) (f:=[(2, 1), (29531, 1)]) (.cons p2 (.cons p29531 .nil)) (by decide +kernel)
private theorem p11017021391 : Nat.Prime 11017021391 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (23, 1), (811, 1), (59063, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p811 (.cons p59063 .nil))))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p7321 : Nat.Prime 7321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p11017021493 : Nat.Prime 11017021493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (211, 1), (1783, 1), (7321, 1)]) (.cons p2 (.cons p211 (.cons p1783 (.cons p7321 .nil)))) (by decide +kernel)
private theorem row26239 : Covered 26239 26240 :=
  one (certified_pair (j:=26239) (d:=51) p11017021391 p11017021493 (by decide +kernel))
private theorem p34849 : Nat.Prime 34849 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p10594097 : Nat.Prime 10594097 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (34849, 1)]) (.cons p2 (.cons p19 (.cons p34849 .nil))) (by decide +kernel)
private theorem p11017860881 : Nat.Prime 11017860881 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (10594097, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p10594097 .nil)))) (by decide +kernel)
private theorem p59359 : Nat.Prime 59359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p761 .nil)))) (by decide +kernel)
private theorem p11017861427 : Nat.Prime 11017861427 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 2), (13, 1), (59, 1), (59359, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p59 (.cons p59359 .nil))))) (by decide +kernel)
private theorem row26240 : Covered 26240 26241 :=
  one (certified_pair (j:=26240) (d:=273) p11017860881 p11017861427 (by decide +kernel))
private theorem p35671 : Nat.Prime 35671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p11018700559 : Nat.Prime 11018700559 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (131, 2), (35671, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p35671 .nil)))) (by decide +kernel)
private theorem p63841 : Nat.Prime 63841 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p11018701237 : Nat.Prime 11018701237 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (757, 1), (63841, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p757 (.cons p63841 .nil))))) (by decide +kernel)
private theorem row26241 : Covered 26241 26242 :=
  one (certified_pair (j:=26241) (d:=339) p11018700559 p11018701237 (by decide +kernel))
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p11019539987 : Nat.Prime 11019539987 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (83, 1), (151, 1), (4831, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p83 (.cons p151 (.cons p4831 .nil)))))) (by decide +kernel)
private theorem p169219 : Nat.Prime 169219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p79 .nil))))) (by decide +kernel)
private theorem p137744267 : Nat.Prime 137744267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (169219, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p169219 .nil)))) (by decide +kernel)
private theorem p11019541361 : Nat.Prime 11019541361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (137744267, 1)]) (.cons p2 (.cons p5 (.cons p137744267 .nil))) (by decide +kernel)
private theorem row26242 : Covered 26242 26243 :=
  one (certified_pair (j:=26242) (d:=687) p11019539987 p11019541361 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p1648277 : Nat.Prime 1648277 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (37, 2), (43, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p11020380023 : Nat.Prime 11020380023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3343, 1), (1648277, 1)]) (.cons p2 (.cons p3343 (.cons p1648277 .nil))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11020380941 : Nat.Prime 11020380941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (197, 1), (1447, 1), (1933, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p1447 (.cons p1933 .nil))))) (by decide +kernel)
private theorem row26243 : Covered 26243 26244 :=
  one (certified_pair (j:=26243) (d:=459) p11020380023 p11020380941 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p821131 : Nat.Prime 821131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (101, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p271 .nil))))) (by decide +kernel)
private theorem p11021220283 : Nat.Prime 11021220283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2237, 1), (821131, 1)]) (.cons p2 (.cons p3 (.cons p2237 (.cons p821131 .nil)))) (by decide +kernel)
private theorem p1800853 : Nat.Prime 1800853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (47, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 (.cons p103 .nil))))) (by decide +kernel)
private theorem p11021220361 : Nat.Prime 11021220361 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (1800853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1800853 .nil))))) (by decide +kernel)
private theorem row26244 : Covered 26244 26245 :=
  one (certified_pair (j:=26244) (d:=39) p11021220283 p11021220361 (by decide +kernel))
private theorem p11022059777 : Nat.Prime 11022059777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (7, 1), (13, 1), (53, 1), (79, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p53 (.cons p79 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p246193 : Nat.Prime 246193 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (23, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p223 .nil)))) (by decide +kernel)
private theorem p11022060611 : Nat.Prime 11022060611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (37, 1), (246193, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p246193 .nil))))) (by decide +kernel)
private theorem row26245 : Covered 26245 26246 :=
  one (certified_pair (j:=26245) (d:=417) p11022059777 p11022060611 (by decide +kernel))
private theorem p443899 : Nat.Prime 443899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p271 .nil))))) (by decide +kernel)
private theorem p11022899969 : Nat.Prime 11022899969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (97, 1), (443899, 1)]) (.cons p2 (.cons p97 (.cons p443899 .nil))) (by decide +kernel)
private theorem p4197601 : Nat.Prime 4197601 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 2), (5, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p11022900227 : Nat.Prime 11022900227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (101, 1), (4197601, 1)]) (.cons p2 (.cons p13 (.cons p101 (.cons p4197601 .nil)))) (by decide +kernel)
private theorem row26246 : Covered 26246 26247 :=
  one (certified_pair (j:=26246) (d:=129) p11022899969 p11022900227 (by decide +kernel))
private theorem p113329 : Nat.Prime 113329 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p9519637 : Nat.Prime 9519637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (113329, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113329 .nil)))) (by decide +kernel)
private theorem p11023739647 : Nat.Prime 11023739647 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (193, 1), (9519637, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p9519637 .nil)))) (by decide +kernel)
private theorem p82279 : Nat.Prime 82279 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p653 .nil)))) (by decide +kernel)
private theorem p11023740421 : Nat.Prime 11023740421 :=
  certified_prime_with_fuel (fuel:=34) (a:=30) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (29, 1), (82279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p82279 .nil))))))) (by decide +kernel)
private theorem row26247 : Covered 26247 26248 :=
  one (certified_pair (j:=26247) (d:=387) p11023739647 p11023740421 (by decide +kernel))
private theorem p44497 : Nat.Prime 44497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p3381773 : Nat.Prime 3381773 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (44497, 1)]) (.cons p2 (.cons p19 (.cons p44497 .nil))) (by decide +kernel)
private theorem p11024579981 : Nat.Prime 11024579981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (163, 1), (3381773, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p3381773 .nil)))) (by decide +kernel)
private theorem p38459 : Nat.Prime 38459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p67 .nil)))) (by decide +kernel)
private theorem p143329 : Nat.Prime 143329 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p1493 .nil))) (by decide +kernel)
private theorem p11024580023 : Nat.Prime 11024580023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (38459, 1), (143329, 1)]) (.cons p2 (.cons p38459 (.cons p143329 .nil))) (by decide +kernel)
private theorem row26248 : Covered 26248 26249 :=
  one (certified_pair (j:=26248) (d:=21) p11024579981 p11024580023 (by decide +kernel))
private theorem p22447 : Nat.Prime 22447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p134683 : Nat.Prime 134683 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (22447, 1)]) (.cons p2 (.cons p3 (.cons p22447 .nil))) (by decide +kernel)
private theorem p11025419747 : Nat.Prime 11025419747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (61, 2), (134683, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p134683 .nil)))) (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p135221 : Nat.Prime 135221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6761, 1)]) (.cons p2 (.cons p5 (.cons p6761 .nil))) (by decide +kernel)
private theorem p270443 : Nat.Prime 270443 :=
  certified_prime (a:=2) (f:=[(2, 1), (135221, 1)]) (.cons p2 (.cons p135221 .nil)) (by decide +kernel)
private theorem p344544383 : Nat.Prime 344544383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (13, 1), (270443, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p270443 .nil)))) (by decide +kernel)
private theorem p11025420257 : Nat.Prime 11025420257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (344544383, 1)]) (.cons p2 (.cons p344544383 .nil)) (by decide +kernel)
private theorem row26249 : Covered 26249 26250 :=
  one (certified_pair (j:=26249) (d:=255) p11025419747 p11025420257 (by decide +kernel))
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11026260001 : Nat.Prime 11026260001 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 5), (3, 3), (5, 4), (7, 1), (2917, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2917 .nil))))) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p39100213 : Nat.Prime 39100213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (277, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p1307 .nil)))) (by decide +kernel)
private theorem p11026260067 : Nat.Prime 11026260067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (39100213, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p39100213 .nil)))) (by decide +kernel)
private theorem row26250 : Covered 26250 26251 :=
  one (certified_pair (j:=26250) (d:=33) p11026260001 p11026260067 (by decide +kernel))
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5394863 : Nat.Prime 5394863 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (41, 1), (5981, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p5981 .nil)))) (by decide +kernel)
private theorem p787649999 : Nat.Prime 787649999 :=
  certified_prime (a:=11) (f:=[(2, 1), (73, 1), (5394863, 1)]) (.cons p2 (.cons p73 (.cons p5394863 .nil))) (by decide +kernel)
private theorem p11027099987 : Nat.Prime 11027099987 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (787649999, 1)]) (.cons p2 (.cons p7 (.cons p787649999 .nil))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p1071841 : Nat.Prime 1071841 :=
  certified_prime (a:=38) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p11027100209 : Nat.Prime 11027100209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (643, 1), (1071841, 1)]) (.cons p2 (.cons p643 (.cons p1071841 .nil))) (by decide +kernel)
private theorem row26251 : Covered 26251 26252 :=
  one (certified_pair (j:=26251) (d:=111) p11027099987 p11027100209 (by decide +kernel))
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p8693 : Nat.Prime 8693 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (53, 1)]) (.cons p2 (.cons p41 (.cons p53 .nil))) (by decide +kernel)
private theorem p11027939801 : Nat.Prime 11027939801 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (6343, 1), (8693, 1)]) (.cons p2 (.cons p5 (.cons p6343 (.cons p8693 .nil)))) (by decide +kernel)
private theorem p324523 : Nat.Prime 324523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p149 .nil)))) (by decide +kernel)
private theorem p11027940587 : Nat.Prime 11027940587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (1307, 1), (324523, 1)]) (.cons p2 (.cons p13 (.cons p1307 (.cons p324523 .nil)))) (by decide +kernel)
private theorem row26252 : Covered 26252 26253 :=
  one (certified_pair (j:=26252) (d:=393) p11027939801 p11027940587 (by decide +kernel))
private theorem p3881 : Nat.Prime 3881 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p69859 : Nat.Prime 69859 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (3881, 1)]) (.cons p2 (.cons p3 (.cons p3881 .nil))) (by decide +kernel)
private theorem p41775683 : Nat.Prime 41775683 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (69859, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p69859 .nil)))) (by decide +kernel)
private theorem p11028780313 : Nat.Prime 11028780313 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (41775683, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41775683 .nil)))) (by decide +kernel)
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p99817 : Nat.Prime 99817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4159, 1)]) (.cons p2 (.cons p3 (.cons p4159 .nil))) (by decide +kernel)
private theorem p11028780331 : Nat.Prime 11028780331 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (127, 1), (99817, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p127 (.cons p99817 .nil)))))) (by decide +kernel)
private theorem row26253 : Covered 26253 26254 :=
  one (certified_pair (j:=26253) (d:=9) p11028780313 p11028780331 (by decide +kernel))
private theorem p36765401 : Nat.Prime 36765401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (26261, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p26261 .nil)))) (by decide +kernel)
private theorem p1102962031 : Nat.Prime 1102962031 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (36765401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p36765401 .nil)))) (by decide +kernel)
private theorem p11029620311 : Nat.Prime 11029620311 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (1102962031, 1)]) (.cons p2 (.cons p5 (.cons p1102962031 .nil))) (by decide +kernel)
private theorem p7879 : Nat.Prime 7879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p378193 : Nat.Prime 378193 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7879, 1)]) (.cons p2 (.cons p3 (.cons p7879 .nil))) (by decide +kernel)
private theorem p11029620653 : Nat.Prime 11029620653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (317, 1), (378193, 1)]) (.cons p2 (.cons p23 (.cons p317 (.cons p378193 .nil)))) (by decide +kernel)
private theorem row26254 : Covered 26254 26255 :=
  one (certified_pair (j:=26254) (d:=171) p11029620311 p11029620653 (by decide +kernel))
private theorem p79333 : Nat.Prime 79333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p601 .nil)))) (by decide +kernel)
private theorem p69813041 : Nat.Prime 69813041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (79333, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79333 .nil)))) (by decide +kernel)
private theorem p11030460479 : Nat.Prime 11030460479 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (79, 1), (69813041, 1)]) (.cons p2 (.cons p79 (.cons p69813041 .nil))) (by decide +kernel)
private theorem p11030460869 : Nat.Prime 11030460869 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (37, 1), (499, 1), (1123, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 (.cons p499 (.cons p1123 .nil)))))) (by decide +kernel)
private theorem row26255 : Covered 26255 26256 :=
  one (certified_pair (j:=26255) (d:=195) p11030460479 p11030460869 (by decide +kernel))
private theorem p1399201 : Nat.Prime 1399201 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p612850039 : Nat.Prime 612850039 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (73, 1), (1399201, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1399201 .nil)))) (by decide +kernel)
private theorem p11031300703 : Nat.Prime 11031300703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (612850039, 1)]) (.cons p2 (.cons p3 (.cons p612850039 .nil))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p179161 : Nat.Prime 179161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p11031301093 : Nat.Prime 11031301093 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (733, 1), (179161, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p733 (.cons p179161 .nil))))) (by decide +kernel)
private theorem row26256 : Covered 26256 26257 :=
  one (certified_pair (j:=26256) (d:=195) p11031300703 p11031301093 (by decide +kernel))
private theorem p143111 : Nat.Prime 143111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (1301, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1301 .nil)))) (by decide +kernel)
private theorem p125365237 : Nat.Prime 125365237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (143111, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p143111 .nil)))) (by decide +kernel)
private theorem p11032140857 : Nat.Prime 11032140857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (125365237, 1)]) (.cons p2 (.cons p11 (.cons p125365237 .nil))) (by decide +kernel)
private theorem p20058439 : Nat.Prime 20058439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (191, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p191 (.cons p761 .nil))))) (by decide +kernel)
private theorem p11032141451 : Nat.Prime 11032141451 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (20058439, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p20058439 .nil)))) (by decide +kernel)
private theorem row26257 : Covered 26257 26258 :=
  one (certified_pair (j:=26257) (d:=297) p11032140857 p11032141451 (by decide +kernel))
private theorem p318817 : Nat.Prime 318817 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 5), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p11032981103 : Nat.Prime 11032981103 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 3), (13, 1), (318817, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p318817 .nil)))) (by decide +kernel)
private theorem p3997457 : Nat.Prime 3997457 :=
  certified_prime (a:=3) (f:=[(2, 4), (433, 1), (577, 1)]) (.cons p2 (.cons p433 (.cons p577 .nil))) (by decide +kernel)
private theorem p23984743 : Nat.Prime 23984743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3997457, 1)]) (.cons p2 (.cons p3 (.cons p3997457 .nil))) (by decide +kernel)
private theorem p11032981781 : Nat.Prime 11032981781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (23984743, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p23984743 .nil)))) (by decide +kernel)
private theorem row26258 : Covered 26258 26259 :=
  one (certified_pair (j:=26258) (d:=339) p11032981103 p11032981781 (by decide +kernel))
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p11033821741 : Nat.Prime 11033821741 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (23, 1), (71, 1), (5927, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 (.cons p71 (.cons p5927 .nil))))))) (by decide +kernel)
private theorem p2522593 : Nat.Prime 2522593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (19, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p461 .nil)))) (by decide +kernel)
private theorem p11033821783 : Nat.Prime 11033821783 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 1), (3, 7), (2522593, 1)]) (.cons p2 (.cons p3 (.cons p2522593 .nil))) (by decide +kernel)
private theorem row26259 : Covered 26259 26260 :=
  one (certified_pair (j:=26259) (d:=21) p11033821741 p11033821783 (by decide +kernel))
private theorem p42743 : Nat.Prime 42743 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p71 .nil)))) (by decide +kernel)
private theorem p85487 : Nat.Prime 85487 :=
  certified_prime (a:=5) (f:=[(2, 1), (42743, 1)]) (.cons p2 (.cons p42743 .nil)) (by decide +kernel)
private theorem p11034661961 : Nat.Prime 11034661961 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (461, 1), (85487, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p461 (.cons p85487 .nil))))) (by decide +kernel)
private theorem p9343 : Nat.Prime 9343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p10009 : Nat.Prime 10009 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p11034662267 : Nat.Prime 11034662267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (59, 1), (9343, 1), (10009, 1)]) (.cons p2 (.cons p59 (.cons p9343 (.cons p10009 .nil)))) (by decide +kernel)
private theorem row26260 : Covered 26260 26261 :=
  one (certified_pair (j:=26260) (d:=153) p11034661961 p11034662267 (by decide +kernel))
private theorem p5783 : Nat.Prime 5783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p954133 : Nat.Prime 954133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (3457, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3457 .nil)))) (by decide +kernel)
private theorem p11035502279 : Nat.Prime 11035502279 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5783, 1), (954133, 1)]) (.cons p2 (.cons p5783 (.cons p954133 .nil))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p10211 : Nat.Prime 10211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p428863 : Nat.Prime 428863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (10211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10211 .nil)))) (by decide +kernel)
private theorem p11035502717 : Nat.Prime 11035502717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (919, 1), (428863, 1)]) (.cons p2 (.cons p7 (.cons p919 (.cons p428863 .nil)))) (by decide +kernel)
private theorem row26261 : Covered 26261 26262 :=
  one (certified_pair (j:=26261) (d:=219) p11035502279 p11035502717 (by decide +kernel))
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p130121 : Nat.Prime 130121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3253, 1)]) (.cons p2 (.cons p5 (.cons p3253 .nil))) (by decide +kernel)
private theorem p919695229 : Nat.Prime 919695229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1), (130121, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p130121 .nil))))) (by decide +kernel)
private theorem p11036342749 : Nat.Prime 11036342749 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (919695229, 1)]) (.cons p2 (.cons p3 (.cons p919695229 .nil))) (by decide +kernel)
private theorem p32270009 : Nat.Prime 32270009 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (130121, 1)]) (.cons p2 (.cons p31 (.cons p130121 .nil))) (by decide +kernel)
private theorem p11036343079 : Nat.Prime 11036343079 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (19, 1), (32270009, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p32270009 .nil)))) (by decide +kernel)
private theorem row26262 : Covered 26262 26263 :=
  one (certified_pair (j:=26262) (d:=165) p11036342749 p11036343079 (by decide +kernel))
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p4639 : Nat.Prime 4639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p37798573 : Nat.Prime 37798573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (97, 1), (4639, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p4639 .nil))))) (by decide +kernel)
private theorem p11037183317 : Nat.Prime 11037183317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (73, 1), (37798573, 1)]) (.cons p2 (.cons p73 (.cons p37798573 .nil))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p54919 : Nat.Prime 54919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p5162387 : Nat.Prime 5162387 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (54919, 1)]) (.cons p2 (.cons p47 (.cons p54919 .nil))) (by decide +kernel)
private theorem p11037183407 : Nat.Prime 11037183407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1069, 1), (5162387, 1)]) (.cons p2 (.cons p1069 (.cons p5162387 .nil))) (by decide +kernel)
private theorem row26263 : Covered 26263 26264 :=
  one (certified_pair (j:=26263) (d:=45) p11037183317 p11037183407 (by decide +kernel))
private theorem p6229133 : Nat.Prime 6229133 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (109, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p109 (.cons p157 .nil))))) (by decide +kernel)
private theorem p11038023677 : Nat.Prime 11038023677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (443, 1), (6229133, 1)]) (.cons p2 (.cons p443 (.cons p6229133 .nil))) (by decide +kernel)
private theorem p8363 : Nat.Prime 8363 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (113, 1)]) (.cons p2 (.cons p37 (.cons p113 .nil))) (by decide +kernel)
private theorem p8045207 : Nat.Prime 8045207 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (37, 1), (8363, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p8363 .nil)))) (by decide +kernel)
private theorem p5519012003 : Nat.Prime 5519012003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 3), (8045207, 1)]) (.cons p2 (.cons p7 (.cons p8045207 .nil))) (by decide +kernel)
private theorem p11038024007 : Nat.Prime 11038024007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5519012003, 1)]) (.cons p2 (.cons p5519012003 .nil)) (by decide +kernel)
private theorem row26264 : Covered 26264 26265 :=
  one (certified_pair (j:=26264) (d:=165) p11038023677 p11038024007 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p11038864219 : Nat.Prime 11038864219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 2), (1217, 1), (5231, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1217 (.cons p5231 .nil))))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p11471 : Nat.Prime 11471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p11038864489 : Nat.Prime 11038864489 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (3, 1), (101, 1), (397, 1), (11471, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p397 (.cons p11471 .nil))))) (by decide +kernel)
private theorem row26265 : Covered 26265 26266 :=
  one (certified_pair (j:=26265) (d:=135) p11038864219 p11038864489 (by decide +kernel))
private theorem p157207 : Nat.Prime 157207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p197 .nil))))) (by decide +kernel)
private theorem p71686393 : Nat.Prime 71686393 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (19, 1), (157207, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p157207 .nil)))) (by decide +kernel)
private theorem p11039704523 : Nat.Prime 11039704523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (71686393, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p71686393 .nil)))) (by decide +kernel)
private theorem p1379963159 : Nat.Prime 1379963159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (41, 2), (191, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p191 (.cons p307 .nil))))) (by decide +kernel)
private theorem p11039705273 : Nat.Prime 11039705273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1379963159, 1)]) (.cons p2 (.cons p1379963159 .nil)) (by decide +kernel)
private theorem row26266 : Covered 26266 26267 :=
  one (certified_pair (j:=26266) (d:=375) p11039704523 p11039705273 (by decide +kernel))
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p411071 : Nat.Prime 411071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (37, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p101 .nil))))) (by decide +kernel)
private theorem p11040544919 : Nat.Prime 11040544919 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 1), (13, 1), (1033, 1), (411071, 1)]) (.cons p2 (.cons p13 (.cons p1033 (.cons p411071 .nil)))) (by decide +kernel)
private theorem p522061 : Nat.Prime 522061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p11040546029 : Nat.Prime 11040546029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (311, 1), (522061, 1)]) (.cons p2 (.cons p17 (.cons p311 (.cons p522061 .nil)))) (by decide +kernel)
private theorem row26267 : Covered 26267 26268 :=
  one (certified_pair (j:=26267) (d:=555) p11040544919 p11040546029 (by decide +kernel))
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p5083511 : Nat.Prime 5083511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 2), (1759, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1759 .nil)))) (by decide +kernel)
private theorem p11041385893 : Nat.Prime 11041385893 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 1), (181, 1), (5083511, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p5083511 .nil)))) (by decide +kernel)
private theorem p10771 : Nat.Prime 10771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p359 .nil)))) (by decide +kernel)
private theorem p323131 : Nat.Prime 323131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (10771, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10771 .nil)))) (by decide +kernel)
private theorem p11041386271 : Nat.Prime 11041386271 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (67, 1), (323131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p67 (.cons p323131 .nil)))))) (by decide +kernel)
private theorem row26268 : Covered 26268 26269 :=
  one (certified_pair (j:=26268) (d:=189) p11041385893 p11041386271 (by decide +kernel))
private theorem p7789 : Nat.Prime 7789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p264827 : Nat.Prime 264827 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (7789, 1)]) (.cons p2 (.cons p17 (.cons p7789 .nil))) (by decide +kernel)
private theorem p11042226593 : Nat.Prime 11042226593 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (1303, 1), (264827, 1)]) (.cons p2 (.cons p1303 (.cons p264827 .nil))) (by decide +kernel)
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p18223 : Nat.Prime 18223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p3037 .nil))) (by decide +kernel)
private theorem p11042226851 : Nat.Prime 11042226851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (12119, 1), (18223, 1)]) (.cons p2 (.cons p5 (.cons p12119 (.cons p18223 .nil)))) (by decide +kernel)
private theorem row26269 : Covered 26269 26270 :=
  one (certified_pair (j:=26269) (d:=129) p11042226593 p11042226851 (by decide +kernel))
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p2955853 : Nat.Prime 2955853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (3041, 1)]) (.cons p2 (.cons p3 (.cons p3041 .nil))) (by decide +kernel)
private theorem p11043066809 : Nat.Prime 11043066809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (467, 1), (2955853, 1)]) (.cons p2 (.cons p467 (.cons p2955853 .nil))) (by decide +kernel)
private theorem p7591 : Nat.Prime 7591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p42787 : Nat.Prime 42787 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (2377, 1)]) (.cons p2 (.cons p3 (.cons p2377 .nil))) (by decide +kernel)
private theorem p11043067979 : Nat.Prime 11043067979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (7591, 1), (42787, 1)]) (.cons p2 (.cons p17 (.cons p7591 (.cons p42787 .nil)))) (by decide +kernel)
private theorem row26270 : Covered 26270 26271 :=
  one (certified_pair (j:=26270) (d:=585) p11043066809 p11043067979 (by decide +kernel))
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p11043908017 : Nat.Prime 11043908017 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (67, 1), (79, 1), (2557, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 (.cons p79 (.cons p2557 .nil)))))) (by decide +kernel)
private theorem p34729271 : Nat.Prime 34729271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1319, 1), (2633, 1)]) (.cons p2 (.cons p5 (.cons p1319 (.cons p2633 .nil)))) (by decide +kernel)
private theorem p11043908179 : Nat.Prime 11043908179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (34729271, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p34729271 .nil)))) (by decide +kernel)
private theorem row26271 : Covered 26271 26272 :=
  one (certified_pair (j:=26271) (d:=81) p11043908017 p11043908179 (by decide +kernel))
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p6582091 : Nat.Prime 6582091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (151, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p1453 .nil))))) (by decide +kernel)
private theorem p11044748699 : Nat.Prime 11044748699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (839, 1), (6582091, 1)]) (.cons p2 (.cons p839 (.cons p6582091 .nil))) (by decide +kernel)
private theorem p60167 : Nat.Prime 60167 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (449, 1)]) (.cons p2 (.cons p67 (.cons p449 .nil))) (by decide +kernel)
private theorem p842339 : Nat.Prime 842339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (60167, 1)]) (.cons p2 (.cons p7 (.cons p60167 .nil))) (by decide +kernel)
private theorem p11044748969 : Nat.Prime 11044748969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (149, 1), (842339, 1)]) (.cons p2 (.cons p11 (.cons p149 (.cons p842339 .nil)))) (by decide +kernel)
private theorem row26272 : Covered 26272 26273 :=
  one (certified_pair (j:=26272) (d:=135) p11044748699 p11044748969 (by decide +kernel))
private theorem p7723 : Nat.Prime 7723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p502072231 : Nat.Prime 502072231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (197, 1), (7723, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p197 (.cons p7723 .nil)))))) (by decide +kernel)
private theorem p11045589083 : Nat.Prime 11045589083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (502072231, 1)]) (.cons p2 (.cons p11 (.cons p502072231 .nil))) (by decide +kernel)
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p31013 : Nat.Prime 31013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7753, 1)]) (.cons p2 (.cons p7753 .nil)) (by decide +kernel)
private theorem p276139753 : Nat.Prime 276139753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (53, 1), (31013, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p31013 .nil))))) (by decide +kernel)
private theorem p11045590121 : Nat.Prime 11045590121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (276139753, 1)]) (.cons p2 (.cons p5 (.cons p276139753 .nil))) (by decide +kernel)
private theorem row26273 : Covered 26273 26274 :=
  one (certified_pair (j:=26273) (d:=519) p11045589083 p11045590121 (by decide +kernel))
private theorem p43835041 : Nat.Prime 43835041 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 3), (5, 1), (73, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p139 .nil))))) (by decide +kernel)
private theorem p11046430333 : Nat.Prime 11046430333 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (43835041, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43835041 .nil)))) (by decide +kernel)
private theorem p30684529 : Nat.Prime 30684529 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (7, 1), (73, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p139 .nil))))) (by decide +kernel)
private theorem p368214349 : Nat.Prime 368214349 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (30684529, 1)]) (.cons p2 (.cons p3 (.cons p30684529 .nil))) (by decide +kernel)
private theorem p11046430471 : Nat.Prime 11046430471 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (368214349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p368214349 .nil)))) (by decide +kernel)
private theorem row26274 : Covered 26274 26275 :=
  one (certified_pair (j:=26274) (d:=69) p11046430333 p11046430471 (by decide +kernel))
private theorem p2028511 : Nat.Prime 2028511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p683 .nil))))) (by decide +kernel)
private theorem p11047270907 : Nat.Prime 11047270907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (389, 1), (2028511, 1)]) (.cons p2 (.cons p7 (.cons p389 (.cons p2028511 .nil)))) (by decide +kernel)
private theorem p37337 : Nat.Prime 37337 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (359, 1)]) (.cons p2 (.cons p13 (.cons p359 .nil))) (by decide +kernel)
private theorem p11047271561 : Nat.Prime 11047271561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (569, 1), (37337, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p569 (.cons p37337 .nil))))) (by decide +kernel)
private theorem row26275 : Covered 26275 26276 :=
  one (certified_pair (j:=26275) (d:=327) p11047270907 p11047271561 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10091 : Nat.Prime 10091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p1009 .nil))) (by decide +kernel)
private theorem p17107 : Nat.Prime 17107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p2851 .nil))) (by decide +kernel)
private theorem p1381013897 : Nat.Prime 1381013897 :=
  certified_prime (a:=3) (f:=[(2, 3), (10091, 1), (17107, 1)]) (.cons p2 (.cons p10091 (.cons p17107 .nil))) (by decide +kernel)
private theorem p11048111177 : Nat.Prime 11048111177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1381013897, 1)]) (.cons p2 (.cons p1381013897 .nil)) (by decide +kernel)
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11048113019 : Nat.Prime 11048113019 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (461, 1), (3067, 1), (3907, 1)]) (.cons p2 (.cons p461 (.cons p3067 (.cons p3907 .nil)))) (by decide +kernel)
private theorem row26276 : Covered 26276 26277 :=
  one (certified_pair (j:=26276) (d:=921) p11048111177 p11048113019 (by decide +kernel))
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p49993 : Nat.Prime 49993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2083, 1)]) (.cons p2 (.cons p3 (.cons p2083 .nil))) (by decide +kernel)
private theorem p11048952931 : Nat.Prime 11048952931 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (139, 1), (49993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p139 (.cons p49993 .nil)))))) (by decide +kernel)
private theorem p115093261 : Nat.Prime 115093261 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (19, 1), (73, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p73 (.cons p461 .nil)))))) (by decide +kernel)
private theorem p11048953057 : Nat.Prime 11048953057 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (115093261, 1)]) (.cons p2 (.cons p3 (.cons p115093261 .nil))) (by decide +kernel)
private theorem row26277 : Covered 26277 26278 :=
  one (certified_pair (j:=26277) (d:=63) p11048952931 p11048953057 (by decide +kernel))
private theorem p20770289 : Nat.Prime 20770289 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (23, 1), (733, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p733 .nil))))) (by decide +kernel)
private theorem p789270983 : Nat.Prime 789270983 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (20770289, 1)]) (.cons p2 (.cons p19 (.cons p20770289 .nil))) (by decide +kernel)
private theorem p11049793763 : Nat.Prime 11049793763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (789270983, 1)]) (.cons p2 (.cons p7 (.cons p789270983 .nil))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p11049794081 : Nat.Prime 11049794081 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 1), (13, 1), (1913, 1), (2777, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1913 (.cons p2777 .nil))))) (by decide +kernel)
private theorem row26278 : Covered 26278 26279 :=
  one (certified_pair (j:=26278) (d:=159) p11049793763 p11049794081 (by decide +kernel))
private theorem p13553 : Nat.Prime 13553 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p189743 : Nat.Prime 189743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13553, 1)]) (.cons p2 (.cons p7 (.cons p13553 .nil))) (by decide +kernel)
private theorem p6071777 : Nat.Prime 6071777 :=
  certified_prime (a:=3) (f:=[(2, 5), (189743, 1)]) (.cons p2 (.cons p189743 .nil)) (by decide +kernel)
private theorem p11050634141 : Nat.Prime 11050634141 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (6071777, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p6071777 .nil))))) (by decide +kernel)
private theorem p425024447 : Nat.Prime 425024447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (31, 1), (5237, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p31 (.cons p5237 .nil)))))) (by decide +kernel)
private theorem p11050635623 : Nat.Prime 11050635623 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (425024447, 1)]) (.cons p2 (.cons p13 (.cons p425024447 .nil))) (by decide +kernel)
private theorem row26279 : Covered 26279 26280 :=
  one (certified_pair (j:=26279) (d:=741) p11050634141 p11050635623 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p137909 : Nat.Prime 137909 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1499, 1)]) (.cons p2 (.cons p23 (.cons p1499 .nil))) (by decide +kernel)
private theorem p204656957 : Nat.Prime 204656957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (53, 1), (137909, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p137909 .nil)))) (by decide +kernel)
private theorem p11051475679 : Nat.Prime 11051475679 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 3), (204656957, 1)]) (.cons p2 (.cons p3 (.cons p204656957 .nil))) (by decide +kernel)
private theorem p443407 : Nat.Prime 443407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p11051476069 : Nat.Prime 11051476069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (67, 1), (443407, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p67 (.cons p443407 .nil))))) (by decide +kernel)
private theorem row26280 : Covered 26280 26281 :=
  one (certified_pair (j:=26280) (d:=195) p11051475679 p11051476069 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p502378021 : Nat.Prime 502378021 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (29, 1), (157, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p157 (.cons p613 .nil)))))) (by decide +kernel)
private theorem p11052316463 : Nat.Prime 11052316463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (502378021, 1)]) (.cons p2 (.cons p11 (.cons p502378021 .nil))) (by decide +kernel)
private theorem p30713 : Nat.Prime 30713 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (349, 1)]) (.cons p2 (.cons p11 (.cons p349 .nil))) (by decide +kernel)
private theorem p184279 : Nat.Prime 184279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (30713, 1)]) (.cons p2 (.cons p3 (.cons p30713 .nil))) (by decide +kernel)
private theorem p394725619 : Nat.Prime 394725619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (184279, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p184279 .nil))))) (by decide +kernel)
private theorem p11052317333 : Nat.Prime 11052317333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (394725619, 1)]) (.cons p2 (.cons p7 (.cons p394725619 .nil))) (by decide +kernel)
private theorem row26281 : Covered 26281 26282 :=
  one (certified_pair (j:=26281) (d:=435) p11052316463 p11052317333 (by decide +kernel))
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p11053157681 : Nat.Prime 11053157681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (139, 2), (7151, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p7151 .nil)))) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10589 : Nat.Prime 10589 :=
  certified_prime (a:=2) (f:=[(2, 2), (2647, 1)]) (.cons p2 (.cons p2647 .nil)) (by decide +kernel)
private theorem p11053158227 : Nat.Prime 11053158227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (2791, 1), (10589, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p2791 (.cons p10589 .nil))))) (by decide +kernel)
private theorem row26282 : Covered 26282 26283 :=
  one (certified_pair (j:=26282) (d:=273) p11053157681 p11053158227 (by decide +kernel))
private theorem p307055521 : Nat.Prime 307055521 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 2), (5, 1), (23, 1), (73, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p73 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p1842333127 : Nat.Prime 1842333127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (307055521, 1)]) (.cons p2 (.cons p3 (.cons p307055521 .nil))) (by decide +kernel)
private theorem p11053998763 : Nat.Prime 11053998763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1842333127, 1)]) (.cons p2 (.cons p3 (.cons p1842333127 .nil))) (by decide +kernel)
private theorem p9733 : Nat.Prime 9733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p811 .nil))) (by decide +kernel)
private theorem p38933 : Nat.Prime 38933 :=
  certified_prime (a:=2) (f:=[(2, 2), (9733, 1)]) (.cons p2 (.cons p9733 .nil)) (by decide +kernel)
private theorem p77867 : Nat.Prime 77867 :=
  certified_prime (a:=2) (f:=[(2, 1), (38933, 1)]) (.cons p2 (.cons p38933 .nil)) (by decide +kernel)
private theorem p11053999321 : Nat.Prime 11053999321 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (13, 2), (77867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p77867 .nil)))))) (by decide +kernel)
private theorem row26283 : Covered 26283 26284 :=
  one (certified_pair (j:=26283) (d:=279) p11053998763 p11053999321 (by decide +kernel))
private theorem p170347 : Nat.Prime 170347 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p89 .nil))))) (by decide +kernel)
private theorem p26574133 : Nat.Prime 26574133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (170347, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p170347 .nil)))) (by decide +kernel)
private theorem p1381854917 : Nat.Prime 1381854917 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (26574133, 1)]) (.cons p2 (.cons p13 (.cons p26574133 .nil))) (by decide +kernel)
private theorem p11054839337 : Nat.Prime 11054839337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1381854917, 1)]) (.cons p2 (.cons p1381854917 .nil)) (by decide +kernel)
private theorem p4951 : Nat.Prime 4951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p138629 : Nat.Prime 138629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4951, 1)]) (.cons p2 (.cons p7 (.cons p4951 .nil))) (by decide +kernel)
private theorem p1109033 : Nat.Prime 1109033 :=
  certified_prime (a:=3) (f:=[(2, 3), (138629, 1)]) (.cons p2 (.cons p138629 .nil)) (by decide +kernel)
private theorem p394815749 : Nat.Prime 394815749 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (1109033, 1)]) (.cons p2 (.cons p89 (.cons p1109033 .nil))) (by decide +kernel)
private theorem p789631499 : Nat.Prime 789631499 :=
  certified_prime (a:=2) (f:=[(2, 1), (394815749, 1)]) (.cons p2 (.cons p394815749 .nil)) (by decide +kernel)
private theorem p11054840987 : Nat.Prime 11054840987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (789631499, 1)]) (.cons p2 (.cons p7 (.cons p789631499 .nil))) (by decide +kernel)
private theorem row26284 : Covered 26284 26285 :=
  one (certified_pair (j:=26284) (d:=825) p11054839337 p11054840987 (by decide +kernel))
private theorem p1120811 : Nat.Prime 1120811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p347 .nil))))) (by decide +kernel)
private theorem p2763919927 : Nat.Prime 2763919927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (137, 1), (1120811, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p1120811 .nil)))) (by decide +kernel)
private theorem p11055679709 : Nat.Prime 11055679709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2763919927, 1)]) (.cons p2 (.cons p2763919927 .nil)) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p11055682919 : Nat.Prime 11055682919 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (23, 1), (2081, 1), (2357, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p2081 (.cons p2357 .nil))))) (by decide +kernel)
private theorem row26285 : Covered 26285 26286 :=
  one (certified_pair (j:=26285) (d:=1605) p11055679709 p11055682919 (by decide +kernel))
private theorem p8641 : Nat.Prime 8641 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p19387 : Nat.Prime 19387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (359, 1)]) (.cons p2 (.cons p3 (.cons p359 .nil))) (by decide +kernel)
private theorem p11056522423 : Nat.Prime 11056522423 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (8641, 1), (19387, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8641 (.cons p19387 .nil))))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p102375209 : Nat.Prime 102375209 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1), (127, 1), (337, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p127 (.cons p337 .nil))))) (by decide +kernel)
private theorem p11056522573 : Nat.Prime 11056522573 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (102375209, 1)]) (.cons p2 (.cons p3 (.cons p102375209 .nil))) (by decide +kernel)
private theorem row26286 : Covered 26286 26287 :=
  one (certified_pair (j:=26286) (d:=75) p11056522423 p11056522573 (by decide +kernel))
private theorem p52579 : Nat.Prime 52579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p127 .nil)))) (by decide +kernel)
private theorem p1105736371 : Nat.Prime 1105736371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (701, 1), (52579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p701 (.cons p52579 .nil))))) (by decide +kernel)
private theorem p11057363711 : Nat.Prime 11057363711 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1105736371, 1)]) (.cons p2 (.cons p5 (.cons p1105736371 .nil))) (by decide +kernel)
private theorem p11057363717 : Nat.Prime 11057363717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 4), (29, 2), (37, 2)]) (.cons p2 (.cons p7 (.cons p29 (.cons p37 .nil)))) (by decide +kernel)
private theorem row26287 : Covered 26287 26288 :=
  one (certified_pair (j:=26287) (d:=3) p11057363711 p11057363717 (by decide +kernel))
private theorem p93809 : Nat.Prime 93809 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p5529102461 : Nat.Prime 5529102461 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (421, 1), (93809, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p421 (.cons p93809 .nil))))) (by decide +kernel)
private theorem p11058204923 : Nat.Prime 11058204923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5529102461, 1)]) (.cons p2 (.cons p5529102461 .nil)) (by decide +kernel)
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p11058205001 : Nat.Prime 11058205001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 4), (577, 1), (3833, 1)]) (.cons p2 (.cons p5 (.cons p577 (.cons p3833 .nil)))) (by decide +kernel)
private theorem row26288 : Covered 26288 26289 :=
  one (certified_pair (j:=26288) (d:=39) p11058204923 p11058205001 (by decide +kernel))
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p26017 : Nat.Prime 26017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p11059046191 : Nat.Prime 11059046191 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (4723, 1), (26017, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4723 (.cons p26017 .nil))))) (by decide +kernel)
private theorem p13249 : Nat.Prime 13249 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p11059046293 : Nat.Prime 11059046293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (523, 1), (13249, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p523 (.cons p13249 .nil)))))) (by decide +kernel)
private theorem row26289 : Covered 26289 26290 :=
  one (certified_pair (j:=26289) (d:=51) p11059046191 p11059046293 (by decide +kernel))
private theorem p10253 : Nat.Prime 10253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (233, 1)]) (.cons p2 (.cons p11 (.cons p233 .nil))) (by decide +kernel)
private theorem p61519 : Nat.Prime 61519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10253, 1)]) (.cons p2 (.cons p3 (.cons p10253 .nil))) (by decide +kernel)
private theorem p12426839 : Nat.Prime 12426839 :=
  certified_prime (a:=37) (f:=[(2, 1), (101, 1), (61519, 1)]) (.cons p2 (.cons p101 (.cons p61519 .nil))) (by decide +kernel)
private theorem p11059886711 : Nat.Prime 11059886711 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (89, 1), (12426839, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p12426839 .nil)))) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p401477 : Nat.Prime 401477 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (3461, 1)]) (.cons p2 (.cons p29 (.cons p3461 .nil))) (by decide +kernel)
private theorem p11059888397 : Nat.Prime 11059888397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (71, 1), (97, 1), (401477, 1)]) (.cons p2 (.cons p71 (.cons p97 (.cons p401477 .nil)))) (by decide +kernel)
private theorem row26290 : Covered 26290 26291 :=
  one (certified_pair (j:=26290) (d:=843) p11059886711 p11059888397 (by decide +kernel))
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p1908997 : Nat.Prime 1908997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (257, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p619 .nil)))) (by decide +kernel)
private theorem p11060728619 : Nat.Prime 11060728619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2897, 1), (1908997, 1)]) (.cons p2 (.cons p2897 (.cons p1908997 .nil))) (by decide +kernel)
private theorem p11618413 : Nat.Prime 11618413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 2), (17, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p337 .nil))))) (by decide +kernel)
private theorem p11060729177 : Nat.Prime 11060729177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (11618413, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p11618413 .nil)))) (by decide +kernel)
private theorem row26291 : Covered 26291 26292 :=
  one (certified_pair (j:=26291) (d:=279) p11060728619 p11060729177 (by decide +kernel))
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p11061570097 : Nat.Prime 11061570097 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 2), (101, 1), (491, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p491 (.cons p1549 .nil))))) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p10534829 : Nat.Prime 10534829 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (43, 1), (2663, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p2663 .nil)))) (by decide +kernel)
private theorem p11061570451 : Nat.Prime 11061570451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (10534829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p10534829 .nil))))) (by decide +kernel)
private theorem row26292 : Covered 26292 26293 :=
  one (certified_pair (j:=26292) (d:=177) p11061570097 p11061570451 (by decide +kernel))
private theorem p83471 : Nat.Prime 83471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (491, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p491 .nil)))) (by decide +kernel)
private theorem p11062411631 : Nat.Prime 11062411631 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 1), (5, 1), (29, 1), (457, 1), (83471, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p457 (.cons p83471 .nil))))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p45337753 : Nat.Prime 45337753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (431, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p431 (.cons p487 .nil)))) (by decide +kernel)
private theorem p11062411733 : Nat.Prime 11062411733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (45337753, 1)]) (.cons p2 (.cons p61 (.cons p45337753 .nil))) (by decide +kernel)
private theorem row26293 : Covered 26293 26294 :=
  one (certified_pair (j:=26293) (d:=51) p11062411631 p11062411733 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p11063253077 : Nat.Prime 11063253077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (59, 1), (73, 1), (541, 1), (1187, 1)]) (.cons p2 (.cons p59 (.cons p73 (.cons p541 (.cons p1187 .nil))))) (by decide +kernel)
private theorem p762037 : Nat.Prime 762037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p251 .nil))))) (by decide +kernel)
private theorem p11063253167 : Nat.Prime 11063253167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (61, 1), (762037, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p61 (.cons p762037 .nil))))) (by decide +kernel)
private theorem row26294 : Covered 26294 26295 :=
  one (certified_pair (j:=26294) (d:=45) p11063253077 p11063253167 (by decide +kernel))
private theorem p44221 : Nat.Prime 44221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p67 .nil))))) (by decide +kernel)
private theorem p73760629 : Nat.Prime 73760629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (139, 1), (44221, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p44221 .nil)))) (by decide +kernel)
private theorem p11064094351 : Nat.Prime 11064094351 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (73760629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73760629 .nil)))) (by decide +kernel)
private theorem p22769 : Nat.Prime 22769 :=
  certified_prime (a:=3) (f:=[(2, 4), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p54235759 : Nat.Prime 54235759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (397, 1), (22769, 1)]) (.cons p2 (.cons p3 (.cons p397 (.cons p22769 .nil)))) (by decide +kernel)
private theorem p11064094837 : Nat.Prime 11064094837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (54235759, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p54235759 .nil)))) (by decide +kernel)
private theorem row26295 : Covered 26295 26296 :=
  one (certified_pair (j:=26295) (d:=243) p11064094351 p11064094837 (by decide +kernel))
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p5532467729 : Nat.Prime 5532467729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (2903, 1), (6269, 1)]) (.cons p2 (.cons p19 (.cons p2903 (.cons p6269 .nil)))) (by decide +kernel)
private theorem p11064935459 : Nat.Prime 11064935459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5532467729, 1)]) (.cons p2 (.cons p5532467729 .nil)) (by decide +kernel)
private theorem p24698519 : Nat.Prime 24698519 :=
  certified_prime (a:=19) (f:=[(2, 1), (13, 1), (17, 2), (19, 1), (173, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p19 (.cons p173 .nil))))) (by decide +kernel)
private theorem p49397039 : Nat.Prime 49397039 :=
  certified_prime (a:=17) (f:=[(2, 1), (24698519, 1)]) (.cons p2 (.cons p24698519 .nil)) (by decide +kernel)
private theorem p11064936737 : Nat.Prime 11064936737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (49397039, 1)]) (.cons p2 (.cons p7 (.cons p49397039 .nil))) (by decide +kernel)
private theorem row26296 : Covered 26296 26297 :=
  one (certified_pair (j:=26296) (d:=639) p11064935459 p11064936737 (by decide +kernel))
private theorem p408271 : Nat.Prime 408271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p439 .nil))))) (by decide +kernel)
private theorem p5532888593 : Nat.Prime 5532888593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (11, 2), (408271, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p408271 .nil)))) (by decide +kernel)
private theorem p11065777187 : Nat.Prime 11065777187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5532888593, 1)]) (.cons p2 (.cons p5532888593 .nil)) (by decide +kernel)
private theorem p31769 : Nat.Prime 31769 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (19, 2)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p11065778081 : Nat.Prime 11065778081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (311, 1), (31769, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p311 (.cons p31769 .nil))))) (by decide +kernel)
private theorem row26297 : Covered 26297 26298 :=
  one (certified_pair (j:=26297) (d:=447) p11065777187 p11065778081 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p307406081 : Nat.Prime 307406081 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (137, 1), (1753, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p1753 .nil)))) (by decide +kernel)
private theorem p1844436487 : Nat.Prime 1844436487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (307406081, 1)]) (.cons p2 (.cons p3 (.cons p307406081 .nil))) (by decide +kernel)
private theorem p11066618923 : Nat.Prime 11066618923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1844436487, 1)]) (.cons p2 (.cons p3 (.cons p1844436487 .nil))) (by decide +kernel)
private theorem p185557 : Nat.Prime 185557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (47, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p11066619481 : Nat.Prime 11066619481 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (71, 1), (185557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p71 (.cons p185557 .nil)))))) (by decide +kernel)
private theorem row26298 : Covered 26298 26299 :=
  one (certified_pair (j:=26298) (d:=279) p11066618923 p11066619481 (by decide +kernel))
private theorem p11067460721 : Nat.Prime 11067460721 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (37, 1), (59, 1), (127, 1), (499, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p59 (.cons p127 (.cons p499 .nil)))))) (by decide +kernel)
private theorem p26297 : Nat.Prime 26297 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (173, 1)]) (.cons p2 (.cons p19 (.cons p173 .nil))) (by decide +kernel)
private theorem p40392193 : Nat.Prime 40392193 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (26297, 1)]) (.cons p2 (.cons p3 (.cons p26297 .nil))) (by decide +kernel)
private theorem p11067460883 : Nat.Prime 11067460883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (137, 1), (40392193, 1)]) (.cons p2 (.cons p137 (.cons p40392193 .nil))) (by decide +kernel)
private theorem row26299 : Covered 26299 26300 :=
  one (certified_pair (j:=26299) (d:=81) p11067460721 p11067460883 (by decide +kernel))
private theorem p2767075489 : Nat.Prime 2767075489 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (19, 1), (37, 1), (79, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p79 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p11068301957 : Nat.Prime 11068301957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2767075489, 1)]) (.cons p2 (.cons p2767075489 .nil)) (by decide +kernel)
private theorem p13697 : Nat.Prime 13697 :=
  certified_prime (a:=3) (f:=[(2, 7), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p356123 : Nat.Prime 356123 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (13697, 1)]) (.cons p2 (.cons p13 (.cons p13697 .nil))) (by decide +kernel)
private theorem p158118613 : Nat.Prime 158118613 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (37, 1), (356123, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p356123 .nil)))) (by decide +kernel)
private theorem p11068302911 : Nat.Prime 11068302911 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (158118613, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p158118613 .nil)))) (by decide +kernel)
private theorem row26300 : Covered 26300 26301 :=
  one (certified_pair (j:=26300) (d:=477) p11068301957 p11068302911 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p638801 : Nat.Prime 638801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (1597, 1)]) (.cons p2 (.cons p5 (.cons p1597 .nil))) (by decide +kernel)
private theorem p97097753 : Nat.Prime 97097753 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (638801, 1)]) (.cons p2 (.cons p19 (.cons p638801 .nil))) (by decide +kernel)
private theorem p11069143843 : Nat.Prime 11069143843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (97097753, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97097753 .nil)))) (by decide +kernel)
private theorem p5490647 : Nat.Prime 5490647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (179, 1), (313, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p313 .nil)))) (by decide +kernel)
private theorem p11069144353 : Nat.Prime 11069144353 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (5490647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5490647 .nil)))) (by decide +kernel)
private theorem row26301 : Covered 26301 26302 :=
  one (certified_pair (j:=26301) (d:=255) p11069143843 p11069144353 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5613583 : Nat.Prime 5613583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (79, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 (.cons p911 .nil))))) (by decide +kernel)
private theorem p11069985677 : Nat.Prime 11069985677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (5613583, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p5613583 .nil)))) (by decide +kernel)
private theorem p3559481 : Nat.Prime 3559481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (53, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p53 (.cons p73 .nil))))) (by decide +kernel)
private theorem p11069985911 : Nat.Prime 11069985911 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (311, 1), (3559481, 1)]) (.cons p2 (.cons p5 (.cons p311 (.cons p3559481 .nil)))) (by decide +kernel)
private theorem row26302 : Covered 26302 26303 :=
  one (certified_pair (j:=26302) (d:=117) p11069985677 p11069985911 (by decide +kernel))
private theorem p36191 : Nat.Prime 36191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p11070826901 : Nat.Prime 11070826901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (19, 1), (23, 1), (36191, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p23 (.cons p36191 .nil)))))) (by decide +kernel)
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p6151 : Nat.Prime 6151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11070828143 : Nat.Prime 11070828143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (3557, 1), (6151, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p3557 (.cons p6151 .nil))))) (by decide +kernel)
private theorem row26303 : Covered 26303 26304 :=
  one (certified_pair (j:=26303) (d:=621) p11070826901 p11070828143 (by decide +kernel))
private theorem p11071668271 : Nat.Prime 11071668271 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (13, 2), (47, 1), (97, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 (.cons p97 (.cons p479 .nil))))))) (by decide +kernel)
private theorem p553141 : Nat.Prime 553141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p439 .nil))))) (by decide +kernel)
private theorem p307546397 : Nat.Prime 307546397 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (553141, 1)]) (.cons p2 (.cons p139 (.cons p553141 .nil))) (by decide +kernel)
private theorem p11071670293 : Nat.Prime 11071670293 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (307546397, 1)]) (.cons p2 (.cons p3 (.cons p307546397 .nil))) (by decide +kernel)
private theorem row26304 : Covered 26304 26305 :=
  one (certified_pair (j:=26304) (d:=1011) p11071668271 p11071670293 (by decide +kernel))
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p11072510849 : Nat.Prime 11072510849 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (7, 1), (1637, 1), (7549, 1)]) (.cons p2 (.cons p7 (.cons p1637 (.cons p7549 .nil)))) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p11072511299 : Nat.Prime 11072511299 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (107, 1), (1163, 1), (2617, 1)]) (.cons p2 (.cons p17 (.cons p107 (.cons p1163 (.cons p2617 .nil))))) (by decide +kernel)
private theorem row26305 : Covered 26305 26306 :=
  one (certified_pair (j:=26305) (d:=225) p11072510849 p11072511299 (by decide +kernel))
private theorem p160651 : Nat.Prime 160651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p15422497 : Nat.Prime 15422497 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (160651, 1)]) (.cons p2 (.cons p3 (.cons p160651 .nil))) (by decide +kernel)
private theorem p11073352847 : Nat.Prime 11073352847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (359, 1), (15422497, 1)]) (.cons p2 (.cons p359 (.cons p15422497 .nil))) (by decide +kernel)
private theorem p9511 : Nat.Prime 9511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p317 .nil)))) (by decide +kernel)
private theorem p11073352949 : Nat.Prime 11073352949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (967, 1), (9511, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p967 (.cons p9511 .nil))))) (by decide +kernel)
private theorem row26306 : Covered 26306 26307 :=
  one (certified_pair (j:=26306) (d:=51) p11073352847 p11073352949 (by decide +kernel))
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p1744517 : Nat.Prime 1744517 :=
  certified_prime (a:=2) (f:=[(2, 2), (257, 1), (1697, 1)]) (.cons p2 (.cons p257 (.cons p1697 .nil))) (by decide +kernel)
private theorem p11074193917 : Nat.Prime 11074193917 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (23, 2), (1744517, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1744517 .nil)))) (by decide +kernel)
private theorem p355969 : Nat.Prime 355969 :=
  certified_prime (a:=14) (f:=[(2, 7), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p11074195591 : Nat.Prime 11074195591 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (61, 1), (355969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p61 (.cons p355969 .nil)))))) (by decide +kernel)
private theorem row26307 : Covered 26307 26308 :=
  one (certified_pair (j:=26307) (d:=837) p11074193917 p11074195591 (by decide +kernel))
private theorem p3268901 : Nat.Prime 3268901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (97, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p337 .nil)))) (by decide +kernel)
private theorem p791074043 : Nat.Prime 791074043 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (3268901, 1)]) (.cons p2 (.cons p11 (.cons p3268901 .nil))) (by decide +kernel)
private theorem p11075036603 : Nat.Prime 11075036603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (791074043, 1)]) (.cons p2 (.cons p7 (.cons p791074043 .nil))) (by decide +kernel)
private theorem p944969 : Nat.Prime 944969 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (43, 1), (67, 1)]) (.cons p2 (.cons p41 (.cons p43 (.cons p67 .nil)))) (by decide +kernel)
private theorem p11075036681 : Nat.Prime 11075036681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (293, 1), (944969, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p944969 .nil)))) (by decide +kernel)
private theorem row26308 : Covered 26308 26309 :=
  one (certified_pair (j:=26308) (d:=39) p11075036603 p11075036681 (by decide +kernel))
private theorem p44641 : Nat.Prime 44641 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11075878511 : Nat.Prime 11075878511 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (43, 1), (577, 1), (44641, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p577 (.cons p44641 .nil))))) (by decide +kernel)
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p730021 : Nat.Prime 730021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (23, 3)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11075878613 : Nat.Prime 11075878613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3793, 1), (730021, 1)]) (.cons p2 (.cons p3793 (.cons p730021 .nil))) (by decide +kernel)
private theorem row26309 : Covered 26309 26310 :=
  one (certified_pair (j:=26309) (d:=51) p11075878511 p11075878613 (by decide +kernel))
private theorem p34033 : Nat.Prime 34033 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p709 .nil))) (by decide +kernel)
private theorem p11076720511 : Nat.Prime 11076720511 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (571, 1), (34033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p571 (.cons p34033 .nil)))))) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p11076720517 : Nat.Prime 11076720517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 6), (1949, 2)]) (.cons p2 (.cons p3 (.cons p1949 .nil))) (by decide +kernel)
private theorem row26310 : Covered 26310 26311 :=
  one (certified_pair (j:=26310) (d:=3) p11076720511 p11076720517 (by decide +kernel))
private theorem p167441 : Nat.Prime 167441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p11077561679 : Nat.Prime 11077561679 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (19, 1), (1741, 1), (167441, 1)]) (.cons p2 (.cons p19 (.cons p1741 (.cons p167441 .nil)))) (by decide +kernel)
private theorem p31063 : Nat.Prime 31063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p167 .nil)))) (by decide +kernel)
private theorem p21806227 : Nat.Prime 21806227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (31063, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31063 .nil)))) (by decide +kernel)
private theorem p11077563317 : Nat.Prime 11077563317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (127, 1), (21806227, 1)]) (.cons p2 (.cons p127 (.cons p21806227 .nil))) (by decide +kernel)
private theorem row26311 : Covered 26311 26312 :=
  one (certified_pair (j:=26311) (d:=819) p11077561679 p11077563317 (by decide +kernel))
private theorem p16981 : Nat.Prime 16981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1384800551 : Nat.Prime 1384800551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (233, 1), (16981, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p233 (.cons p16981 .nil))))) (by decide +kernel)
private theorem p11078404409 : Nat.Prime 11078404409 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1384800551, 1)]) (.cons p2 (.cons p1384800551 .nil)) (by decide +kernel)
private theorem p132911 : Nat.Prime 132911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13291, 1)]) (.cons p2 (.cons p5 (.cons p13291 .nil))) (by decide +kernel)
private theorem p1594933 : Nat.Prime 1594933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (132911, 1)]) (.cons p2 (.cons p3 (.cons p132911 .nil))) (by decide +kernel)
private theorem p11078404619 : Nat.Prime 11078404619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (151, 1), (1594933, 1)]) (.cons p2 (.cons p23 (.cons p151 (.cons p1594933 .nil)))) (by decide +kernel)
private theorem row26312 : Covered 26312 26313 :=
  one (certified_pair (j:=26312) (d:=105) p11078404409 p11078404619 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p11079246247 : Nat.Prime 11079246247 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (53, 1), (311, 1), (3863, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p53 (.cons p311 (.cons p3863 .nil)))))) (by decide +kernel)
private theorem p23203 : Nat.Prime 23203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p39791 : Nat.Prime 39791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p173 .nil)))) (by decide +kernel)
private theorem p11079246877 : Nat.Prime 11079246877 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (23203, 1), (39791, 1)]) (.cons p2 (.cons p3 (.cons p23203 (.cons p39791 .nil)))) (by decide +kernel)
private theorem row26313 : Covered 26313 26314 :=
  one (certified_pair (j:=26313) (d:=315) p11079246247 p11079246877 (by decide +kernel))
private theorem p5009 : Nat.Prime 5009 :=
  certified_prime (a:=3) (f:=[(2, 4), (313, 1)]) (.cons p2 (.cons p313 .nil)) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p17839 : Nat.Prime 17839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (991, 1)]) (.cons p2 (.cons p3 (.cons p991 .nil))) (by decide +kernel)
private theorem p178711103 : Nat.Prime 178711103 :=
  certified_prime (a:=5) (f:=[(2, 1), (5009, 1), (17839, 1)]) (.cons p2 (.cons p5009 (.cons p17839 .nil))) (by decide +kernel)
private theorem p11080088387 : Nat.Prime 11080088387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (178711103, 1)]) (.cons p2 (.cons p31 (.cons p178711103 .nil))) (by decide +kernel)
private theorem p11551 : Nat.Prime 11551 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p173126389 : Nat.Prime 173126389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1249, 1), (11551, 1)]) (.cons p2 (.cons p3 (.cons p1249 (.cons p11551 .nil)))) (by decide +kernel)
private theorem p11080088897 : Nat.Prime 11080088897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (173126389, 1)]) (.cons p2 (.cons p173126389 .nil)) (by decide +kernel)
private theorem row26314 : Covered 26314 26315 :=
  one (certified_pair (j:=26314) (d:=255) p11080088387 p11080088897 (by decide +kernel))
private theorem p32051 : Nat.Prime 32051 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 2), (641, 1)]) (.cons p2 (.cons p5 (.cons p641 .nil))) (by decide +kernel)
private theorem p4679447 : Nat.Prime 4679447 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (32051, 1)]) (.cons p2 (.cons p73 (.cons p32051 .nil))) (by decide +kernel)
private theorem p346279079 : Nat.Prime 346279079 :=
  certified_prime (a:=11) (f:=[(2, 1), (37, 1), (4679447, 1)]) (.cons p2 (.cons p37 (.cons p4679447 .nil))) (by decide +kernel)
private theorem p11080930529 : Nat.Prime 11080930529 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (346279079, 1)]) (.cons p2 (.cons p346279079 .nil)) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p40093 : Nat.Prime 40093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p400931 : Nat.Prime 400931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (40093, 1)]) (.cons p2 (.cons p5 (.cons p40093 .nil))) (by decide +kernel)
private theorem p11080930979 : Nat.Prime 11080930979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (1063, 1), (400931, 1)]) (.cons p2 (.cons p13 (.cons p1063 (.cons p400931 .nil)))) (by decide +kernel)
private theorem row26315 : Covered 26315 26316 :=
  one (certified_pair (j:=26315) (d:=225) p11080930529 p11080930979 (by decide +kernel))
private theorem p7883 : Nat.Prime 7883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p563 .nil))) (by decide +kernel)
private theorem p15767 : Nat.Prime 15767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7883, 1)]) (.cons p2 (.cons p7883 .nil)) (by decide +kernel)
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p39047 : Nat.Prime 39047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2789, 1)]) (.cons p2 (.cons p7 (.cons p2789 .nil))) (by decide +kernel)
private theorem p11081772883 : Nat.Prime 11081772883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (15767, 1), (39047, 1)]) (.cons p2 (.cons p3 (.cons p15767 (.cons p39047 .nil)))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p891391 : Nat.Prime 891391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p691 .nil))))) (by decide +kernel)
private theorem p11081772913 : Nat.Prime 11081772913 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (37, 1), (891391, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p891391 .nil))))) (by decide +kernel)
private theorem row26316 : Covered 26316 26317 :=
  one (certified_pair (j:=26316) (d:=15) p11081772883 p11081772913 (by decide +kernel))
private theorem p6389 : Nat.Prime 6389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1597, 1)]) (.cons p2 (.cons p1597 .nil)) (by decide +kernel)
private theorem p21683 : Nat.Prime 21683 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (293, 1)]) (.cons p2 (.cons p37 (.cons p293 .nil))) (by decide +kernel)
private theorem p1385326871 : Nat.Prime 1385326871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (6389, 1), (21683, 1)]) (.cons p2 (.cons p5 (.cons p6389 (.cons p21683 .nil)))) (by decide +kernel)
private theorem p11082614969 : Nat.Prime 11082614969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1385326871, 1)]) (.cons p2 (.cons p1385326871 .nil)) (by decide +kernel)
private theorem p9440047 : Nat.Prime 9440047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 3), (11, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p139 .nil))))) (by decide +kernel)
private theorem p11082615179 : Nat.Prime 11082615179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (587, 1), (9440047, 1)]) (.cons p2 (.cons p587 (.cons p9440047 .nil))) (by decide +kernel)
private theorem row26317 : Covered 26317 26318 :=
  one (certified_pair (j:=26317) (d:=105) p11082614969 p11082615179 (by decide +kernel))
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p11083457027 : Nat.Prime 11083457027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (373, 1), (3793, 1), (3917, 1)]) (.cons p2 (.cons p373 (.cons p3793 (.cons p3917 .nil)))) (by decide +kernel)
private theorem p66403 : Nat.Prime 66403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p11083457537 : Nat.Prime 11083457537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 10), (163, 1), (66403, 1)]) (.cons p2 (.cons p163 (.cons p66403 .nil))) (by decide +kernel)
private theorem row26318 : Covered 26318 26319 :=
  one (certified_pair (j:=26318) (d:=255) p11083457027 p11083457537 (by decide +kernel))
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p121291 : Nat.Prime 121291 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p311 .nil))))) (by decide +kernel)
private theorem p11084299327 : Nat.Prime 11084299327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (5077, 1), (121291, 1)]) (.cons p2 (.cons p3 (.cons p5077 (.cons p121291 .nil)))) (by decide +kernel)
private theorem p82939 : Nat.Prime 82939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p601 .nil)))) (by decide +kernel)
private theorem p11084299717 : Nat.Prime 11084299717 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (37, 1), (43, 1), (82939, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p43 (.cons p82939 .nil)))))) (by decide +kernel)
private theorem row26319 : Covered 26319 26320 :=
  one (certified_pair (j:=26319) (d:=195) p11084299327 p11084299717 (by decide +kernel))
private theorem p277128529 : Nat.Prime 277128529 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (277, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p277 (.cons p1097 .nil))))) (by decide +kernel)
private theorem p11085141161 : Nat.Prime 11085141161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (277128529, 1)]) (.cons p2 (.cons p5 (.cons p277128529 .nil))) (by decide +kernel)
private theorem p50291 : Nat.Prime 50291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p107 .nil)))) (by decide +kernel)
private theorem p53811371 : Nat.Prime 53811371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (107, 1), (50291, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p50291 .nil)))) (by decide +kernel)
private theorem p11085142427 : Nat.Prime 11085142427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (103, 1), (53811371, 1)]) (.cons p2 (.cons p103 (.cons p53811371 .nil))) (by decide +kernel)
private theorem row26320 : Covered 26320 26321 :=
  one (certified_pair (j:=26320) (d:=633) p11085141161 p11085142427 (by decide +kernel))
private theorem p11059 : Nat.Prime 11059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 .nil)))) (by decide +kernel)
private theorem p291736421 : Nat.Prime 291736421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1319, 1), (11059, 1)]) (.cons p2 (.cons p5 (.cons p1319 (.cons p11059 .nil)))) (by decide +kernel)
private theorem p11085983999 : Nat.Prime 11085983999 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (19, 1), (291736421, 1)]) (.cons p2 (.cons p19 (.cons p291736421 .nil))) (by decide +kernel)
private theorem p143141 : Nat.Prime 143141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p421 .nil)))) (by decide +kernel)
private theorem p395928007 : Nat.Prime 395928007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1), (143141, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p143141 .nil)))) (by decide +kernel)
private theorem p11085984197 : Nat.Prime 11085984197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (395928007, 1)]) (.cons p2 (.cons p7 (.cons p395928007 .nil))) (by decide +kernel)
private theorem row26321 : Covered 26321 26322 :=
  one (certified_pair (j:=26321) (d:=99) p11085983999 p11085984197 (by decide +kernel))
private theorem p11086826251 : Nat.Prime 11086826251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 4), (17, 1), (61, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p61 (.cons p2851 .nil)))))) (by decide +kernel)
private theorem p11086826617 : Nat.Prime 11086826617 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (47, 1), (61, 1), (17903, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p61 (.cons p17903 .nil))))) (by decide +kernel)
private theorem row26322 : Covered 26322 26323 :=
  one (certified_pair (j:=26322) (d:=183) p11086826251 p11086826617 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p12041 : Nat.Prime 12041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p24083 : Nat.Prime 24083 :=
  certified_prime (a:=2) (f:=[(2, 1), (12041, 1)]) (.cons p2 (.cons p12041 .nil)) (by decide +kernel)
private theorem p11087668703 : Nat.Prime 11087668703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (1231, 1), (24083, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p1231 (.cons p24083 .nil))))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p11087668901 : Nat.Prime 11087668901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (53, 1), (101, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p53 (.cons p101 (.cons p269 .nil))))))) (by decide +kernel)
private theorem row26323 : Covered 26323 26324 :=
  one (certified_pair (j:=26323) (d:=99) p11087668703 p11087668901 (by decide +kernel))
private theorem p436693 : Nat.Prime 436693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (151, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p241 .nil)))) (by decide +kernel)
private theorem p5240317 : Nat.Prime 5240317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (436693, 1)]) (.cons p2 (.cons p3 (.cons p436693 .nil))) (by decide +kernel)
private theorem p11088510773 : Nat.Prime 11088510773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 2), (5240317, 1)]) (.cons p2 (.cons p23 (.cons p5240317 .nil))) (by decide +kernel)
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p321313 : Nat.Prime 321313 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (3347, 1)]) (.cons p2 (.cons p3 (.cons p3347 .nil))) (by decide +kernel)
private theorem p11088511631 : Nat.Prime 11088511631 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (29, 1), (321313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p29 (.cons p321313 .nil)))))) (by decide +kernel)
private theorem row26324 : Covered 26324 26325 :=
  one (certified_pair (j:=26324) (d:=429) p11088510773 p11088511631 (by decide +kernel))
private theorem p35729 : Nat.Prime 35729 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p11089352647 : Nat.Prime 11089352647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (43, 1), (401, 1), (35729, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p401 (.cons p35729 .nil))))) (by decide +kernel)
private theorem p13267 : Nat.Prime 13267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p13931 : Nat.Prime 13931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p199 .nil)))) (by decide +kernel)
private theorem p11089354621 : Nat.Prime 11089354621 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (13267, 1), (13931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13267 (.cons p13931 .nil))))) (by decide +kernel)
private theorem row26325 : Covered 26325 26326 :=
  one (certified_pair (j:=26325) (d:=987) p11089352647 p11089354621 (by decide +kernel))
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p173284273 : Nat.Prime 173284273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 5), (7, 1), (6367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6367 .nil)))) (by decide +kernel)
private theorem p11090193473 : Nat.Prime 11090193473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (173284273, 1)]) (.cons p2 (.cons p173284273 .nil)) (by decide +kernel)
private theorem p650833 : Nat.Prime 650833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p149 .nil))))) (by decide +kernel)
private theorem p2603333 : Nat.Prime 2603333 :=
  certified_prime (a:=2) (f:=[(2, 2), (650833, 1)]) (.cons p2 (.cons p650833 .nil)) (by decide +kernel)
private theorem p78099991 : Nat.Prime 78099991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (2603333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2603333 .nil)))) (by decide +kernel)
private theorem p11090198723 : Nat.Prime 11090198723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (71, 1), (78099991, 1)]) (.cons p2 (.cons p71 (.cons p78099991 .nil))) (by decide +kernel)
private theorem row26326 : Covered 26326 26327 :=
  one (certified_pair (j:=26326) (d:=2625) p11090193473 p11090198723 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p67169 : Nat.Prime 67169 :=
  certified_prime (a:=3) (f:=[(2, 5), (2099, 1)]) (.cons p2 (.cons p2099 .nil)) (by decide +kernel)
private theorem p134339 : Nat.Prime 134339 :=
  certified_prime (a:=2) (f:=[(2, 1), (67169, 1)]) (.cons p2 (.cons p67169 .nil)) (by decide +kernel)
private theorem p1074713 : Nat.Prime 1074713 :=
  certified_prime (a:=3) (f:=[(2, 3), (134339, 1)]) (.cons p2 (.cons p134339 .nil)) (by decide +kernel)
private theorem p25793113 : Nat.Prime 25793113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1074713, 1)]) (.cons p2 (.cons p3 (.cons p1074713 .nil))) (by decide +kernel)
private theorem p11091038591 : Nat.Prime 11091038591 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (43, 1), (25793113, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p25793113 .nil)))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p11091038597 : Nat.Prime 11091038597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (4787, 2)]) (.cons p2 (.cons p11 (.cons p4787 .nil))) (by decide +kernel)
private theorem row26327 : Covered 26327 26328 :=
  one (certified_pair (j:=26327) (d:=3) p11091038591 p11091038597 (by decide +kernel))
private theorem p154053901 : Nat.Prime 154053901 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 4), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p19 .nil))))))) (by decide +kernel)
private theorem p11091880873 : Nat.Prime 11091880873 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (154053901, 1)]) (.cons p2 (.cons p3 (.cons p154053901 .nil))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p11091881371 : Nat.Prime 11091881371 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (19, 1), (367, 1), (3119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p367 (.cons p3119 .nil))))))) (by decide +kernel)
private theorem row26328 : Covered 26328 26329 :=
  one (certified_pair (j:=26328) (d:=249) p11091880873 p11091881371 (by decide +kernel))
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p13163 : Nat.Prime 13163 :=
  certified_prime (a:=2) (f:=[(2, 1), (6581, 1)]) (.cons p2 (.cons p6581 .nil)) (by decide +kernel)
private theorem p11092723361 : Nat.Prime 11092723361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (23, 1), (229, 1), (13163, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p229 (.cons p13163 .nil))))) (by decide +kernel)
private theorem p29867 : Nat.Prime 29867 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (137, 1)]) (.cons p2 (.cons p109 (.cons p137 .nil))) (by decide +kernel)
private theorem p15112703 : Nat.Prime 15112703 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (29867, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p29867 .nil)))) (by decide +kernel)
private theorem p11092724003 : Nat.Prime 11092724003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (367, 1), (15112703, 1)]) (.cons p2 (.cons p367 (.cons p15112703 .nil))) (by decide +kernel)
private theorem row26329 : Covered 26329 26330 :=
  one (certified_pair (j:=26329) (d:=321) p11092723361 p11092724003 (by decide +kernel))
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p11093566091 : Nat.Prime 11093566091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (89, 1), (1619, 1), (7699, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p1619 (.cons p7699 .nil))))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p736429 : Nat.Prime 736429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p797 .nil))))) (by decide +kernel)
private theorem p11093566457 : Nat.Prime 11093566457 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (7, 1), (269, 1), (736429, 1)]) (.cons p2 (.cons p7 (.cons p269 (.cons p736429 .nil)))) (by decide +kernel)
private theorem row26330 : Covered 26330 26331 :=
  one (certified_pair (j:=26330) (d:=183) p11093566091 p11093566457 (by decide +kernel))
private theorem p15733 : Nat.Prime 15733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p22277929 : Nat.Prime 22277929 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (59, 1), (15733, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p15733 .nil)))) (by decide +kernel)
private theorem p11094408643 : Nat.Prime 11094408643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (22277929, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p22277929 .nil)))) (by decide +kernel)
private theorem p52057 : Nat.Prime 52057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p520571 : Nat.Prime 520571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (52057, 1)]) (.cons p2 (.cons p5 (.cons p52057 .nil))) (by decide +kernel)
private theorem p11094409153 : Nat.Prime 11094409153 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 6), (3, 2), (37, 1), (520571, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p520571 .nil)))) (by decide +kernel)
private theorem row26331 : Covered 26331 26332 :=
  one (certified_pair (j:=26331) (d:=255) p11094408643 p11094409153 (by decide +kernel))
private theorem p22271 : Nat.Prime 22271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p131 .nil)))) (by decide +kernel)
private theorem p44543 : Nat.Prime 44543 :=
  certified_prime (a:=5) (f:=[(2, 1), (22271, 1)]) (.cons p2 (.cons p22271 .nil)) (by decide +kernel)
private theorem p89087 : Nat.Prime 89087 :=
  certified_prime (a:=5) (f:=[(2, 1), (44543, 1)]) (.cons p2 (.cons p44543 .nil)) (by decide +kernel)
private theorem p11095251329 : Nat.Prime 11095251329 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (7, 1), (139, 1), (89087, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p89087 .nil)))) (by decide +kernel)
private theorem p6571 : Nat.Prime 6571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p11095251779 : Nat.Prime 11095251779 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (101, 1), (643, 1), (6571, 1)]) (.cons p2 (.cons p13 (.cons p101 (.cons p643 (.cons p6571 .nil))))) (by decide +kernel)
private theorem row26332 : Covered 26332 26333 :=
  one (certified_pair (j:=26332) (d:=225) p11095251329 p11095251779 (by decide +kernel))
private theorem p11617 : Nat.Prime 11617 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p11939 : Nat.Prime 11939 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (127, 1)]) (.cons p2 (.cons p47 (.cons p127 .nil))) (by decide +kernel)
private theorem p23879 : Nat.Prime 23879 :=
  certified_prime (a:=7) (f:=[(2, 1), (11939, 1)]) (.cons p2 (.cons p11939 .nil)) (by decide +kernel)
private theorem p554804687 : Nat.Prime 554804687 :=
  certified_prime (a:=5) (f:=[(2, 1), (11617, 1), (23879, 1)]) (.cons p2 (.cons p11617 (.cons p23879 .nil))) (by decide +kernel)
private theorem p11096093741 : Nat.Prime 11096093741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (554804687, 1)]) (.cons p2 (.cons p5 (.cons p554804687 .nil))) (by decide +kernel)
private theorem p167261 : Nat.Prime 167261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (8363, 1)]) (.cons p2 (.cons p5 (.cons p8363 .nil))) (by decide +kernel)
private theorem p5548047371 : Nat.Prime 5548047371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (107, 1), (167261, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p107 (.cons p167261 .nil))))) (by decide +kernel)
private theorem p11096094743 : Nat.Prime 11096094743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5548047371, 1)]) (.cons p2 (.cons p5548047371 .nil)) (by decide +kernel)
private theorem row26333 : Covered 26333 26334 :=
  one (certified_pair (j:=26333) (d:=501) p11096093741 p11096094743 (by decide +kernel))
private theorem p62801 : Nat.Prime 62801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p11096936701 : Nat.Prime 11096936701 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (19, 1), (31, 1), (62801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p31 (.cons p62801 .nil)))))) (by decide +kernel)
private theorem p21961 : Nat.Prime 21961 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p11096937223 : Nat.Prime 11096937223 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (227, 1), (21961, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p227 (.cons p21961 .nil)))))) (by decide +kernel)
private theorem row26334 : Covered 26334 26335 :=
  one (certified_pair (j:=26334) (d:=261) p11096936701 p11096937223 (by decide +kernel))
private theorem p6481 : Nat.Prime 6481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p22531 : Nat.Prime 22531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p751 .nil)))) (by decide +kernel)
private theorem p11097779237 : Nat.Prime 11097779237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (6481, 1), (22531, 1)]) (.cons p2 (.cons p19 (.cons p6481 (.cons p22531 .nil)))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p11097780191 : Nat.Prime 11097780191 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (7, 2), (3643, 1), (6217, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3643 (.cons p6217 .nil))))) (by decide +kernel)
private theorem row26335 : Covered 26335 26336 :=
  one (certified_pair (j:=26335) (d:=477) p11097779237 p11097780191 (by decide +kernel))
private theorem p18149 : Nat.Prime 18149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (349, 1)]) (.cons p2 (.cons p13 (.cons p349 .nil))) (by decide +kernel)
private theorem p76441 : Nat.Prime 76441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p11098621673 : Nat.Prime 11098621673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (18149, 1), (76441, 1)]) (.cons p2 (.cons p18149 (.cons p76441 .nil))) (by decide +kernel)
private theorem p12063721 : Nat.Prime 12063721 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (229, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 (.cons p439 .nil))))) (by decide +kernel)
private theorem p5549311661 : Nat.Prime 5549311661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (12063721, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p12063721 .nil)))) (by decide +kernel)
private theorem p11098623323 : Nat.Prime 11098623323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5549311661, 1)]) (.cons p2 (.cons p5549311661 .nil)) (by decide +kernel)
private theorem row26336 : Covered 26336 26337 :=
  one (certified_pair (j:=26336) (d:=825) p11098621673 p11098623323 (by decide +kernel))
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p28460167 : Nat.Prime 28460167 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (193, 1), (3511, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p193 (.cons p3511 .nil))))) (by decide +kernel)
private theorem p11099465131 : Nat.Prime 11099465131 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (28460167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p28460167 .nil))))) (by decide +kernel)
private theorem p10487 : Nat.Prime 10487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p524351 : Nat.Prime 524351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (10487, 1)]) (.cons p2 (.cons p5 (.cons p10487 .nil))) (by decide +kernel)
private theorem p3146107 : Nat.Prime 3146107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (524351, 1)]) (.cons p2 (.cons p3 (.cons p524351 .nil))) (by decide +kernel)
private theorem p11099465497 : Nat.Prime 11099465497 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (7, 2), (3146107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3146107 .nil)))) (by decide +kernel)
private theorem row26337 : Covered 26337 26338 :=
  one (certified_pair (j:=26337) (d:=183) p11099465131 p11099465497 (by decide +kernel))
private theorem p25227973 : Nat.Prime 25227973 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (19, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p479 .nil)))))) (by decide +kernel)
private theorem p5550154061 : Nat.Prime 5550154061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (25227973, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p25227973 .nil)))) (by decide +kernel)
private theorem p11100308123 : Nat.Prime 11100308123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5550154061, 1)]) (.cons p2 (.cons p5550154061 .nil)) (by decide +kernel)
private theorem p11100308201 : Nat.Prime 11100308201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (157, 1), (337, 1), (1049, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p337 (.cons p1049 .nil))))) (by decide +kernel)
private theorem row26338 : Covered 26338 26339 :=
  one (certified_pair (j:=26338) (d:=39) p11100308123 p11100308201 (by decide +kernel))
private theorem p643619 : Nat.Prime 643619 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (47, 1), (167, 1)]) (.cons p2 (.cons p41 (.cons p47 (.cons p167 .nil)))) (by decide +kernel)
private theorem p1287239 : Nat.Prime 1287239 :=
  certified_prime (a:=7) (f:=[(2, 1), (643619, 1)]) (.cons p2 (.cons p643619 .nil)) (by decide +kernel)
private theorem p18021347 : Nat.Prime 18021347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1287239, 1)]) (.cons p2 (.cons p7 (.cons p1287239 .nil))) (by decide +kernel)
private theorem p792939269 : Nat.Prime 792939269 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (18021347, 1)]) (.cons p2 (.cons p11 (.cons p18021347 .nil))) (by decide +kernel)
private theorem p11101149767 : Nat.Prime 11101149767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (792939269, 1)]) (.cons p2 (.cons p7 (.cons p792939269 .nil))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p75869 : Nat.Prime 75869 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1459, 1)]) (.cons p2 (.cons p13 (.cons p1459 .nil))) (by decide +kernel)
private theorem p47038781 : Nat.Prime 47038781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (75869, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p75869 .nil)))) (by decide +kernel)
private theorem p11101152317 : Nat.Prime 11101152317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (59, 1), (47038781, 1)]) (.cons p2 (.cons p59 (.cons p47038781 .nil))) (by decide +kernel)
private theorem row26339 : Covered 26339 26340 :=
  one (certified_pair (j:=26339) (d:=1275) p11101149767 p11101152317 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p400331 : Nat.Prime 400331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (19, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p43 .nil))))) (by decide +kernel)
private theorem p800663 : Nat.Prime 800663 :=
  certified_prime (a:=5) (f:=[(2, 1), (400331, 1)]) (.cons p2 (.cons p400331 .nil)) (by decide +kernel)
private theorem p11101993159 : Nat.Prime 11101993159 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 1), (3, 1), (2311, 1), (800663, 1)]) (.cons p2 (.cons p3 (.cons p2311 (.cons p800663 .nil)))) (by decide +kernel)
private theorem p2372221 : Nat.Prime 2372221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (23, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p191 .nil))))) (by decide +kernel)
private theorem p23722211 : Nat.Prime 23722211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2372221, 1)]) (.cons p2 (.cons p5 (.cons p2372221 .nil))) (by decide +kernel)
private theorem p11101994749 : Nat.Prime 11101994749 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (23722211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23722211 .nil)))) (by decide +kernel)
private theorem row26340 : Covered 26340 26341 :=
  one (certified_pair (j:=26340) (d:=795) p11101993159 p11101994749 (by decide +kernel))
private theorem p49477 : Nat.Prime 49477 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p56101 : Nat.Prime 56101 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p11102836709 : Nat.Prime 11102836709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (49477, 1), (56101, 1)]) (.cons p2 (.cons p49477 (.cons p56101 .nil))) (by decide +kernel)
private theorem p140617 : Nat.Prime 140617 :=
  certified_prime (a:=43) (f:=[(2, 3), (3, 4), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11102837087 : Nat.Prime 11102837087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (37, 1), (97, 1), (140617, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p97 (.cons p140617 .nil))))) (by decide +kernel)
private theorem row26341 : Covered 26341 26342 :=
  one (certified_pair (j:=26341) (d:=189) p11102836709 p11102837087 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p32573 : Nat.Prime 32573 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (479, 1)]) (.cons p2 (.cons p17 (.cons p479 .nil))) (by decide +kernel)
private theorem p11103679679 : Nat.Prime 11103679679 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (1873, 1), (32573, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1873 (.cons p32573 .nil))))) (by decide +kernel)
private theorem p6888139 : Nat.Prime 6888139 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (31, 1), (1277, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 (.cons p1277 .nil))))) (by decide +kernel)
private theorem p11103680069 : Nat.Prime 11103680069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (31, 1), (6888139, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p6888139 .nil)))) (by decide +kernel)
private theorem row26342 : Covered 26342 26343 :=
  one (certified_pair (j:=26342) (d:=195) p11103679679 p11103680069 (by decide +kernel))
private theorem p545141 : Nat.Prime 545141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (97, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p281 .nil)))) (by decide +kernel)
private theorem p11104522171 : Nat.Prime 11104522171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (97, 1), (545141, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p97 (.cons p545141 .nil)))))) (by decide +kernel)
private theorem p16879 : Nat.Prime 16879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p97 .nil)))) (by decide +kernel)
private theorem p371339 : Nat.Prime 371339 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (16879, 1)]) (.cons p2 (.cons p11 (.cons p16879 .nil))) (by decide +kernel)
private theorem p5198747 : Nat.Prime 5198747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (371339, 1)]) (.cons p2 (.cons p7 (.cons p371339 .nil))) (by decide +kernel)
private theorem p11104523593 : Nat.Prime 11104523593 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (89, 1), (5198747, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p5198747 .nil)))) (by decide +kernel)
private theorem row26343 : Covered 26343 26344 :=
  one (certified_pair (j:=26343) (d:=711) p11104522171 p11104523593 (by decide +kernel))
private theorem p778559 : Nat.Prime 778559 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (43, 1), (823, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p823 .nil)))) (by decide +kernel)
private theorem p11105365577 : Nat.Prime 11105365577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1783, 1), (778559, 1)]) (.cons p2 (.cons p1783 (.cons p778559 .nil))) (by decide +kernel)
private theorem p48677 : Nat.Prime 48677 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (283, 1)]) (.cons p2 (.cons p43 (.cons p283 .nil))) (by decide +kernel)
private theorem p14311039 : Nat.Prime 14311039 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (48677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p48677 .nil)))) (by decide +kernel)
private theorem p5552683133 : Nat.Prime 5552683133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (97, 1), (14311039, 1)]) (.cons p2 (.cons p97 (.cons p14311039 .nil))) (by decide +kernel)
private theorem p11105366267 : Nat.Prime 11105366267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5552683133, 1)]) (.cons p2 (.cons p5552683133 .nil)) (by decide +kernel)
private theorem row26344 : Covered 26344 26345 :=
  one (certified_pair (j:=26344) (d:=345) p11105365577 p11105366267 (by decide +kernel))
private theorem p12517 : Nat.Prime 12517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p88729 : Nat.Prime 88729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (3697, 1)]) (.cons p2 (.cons p3 (.cons p3697 .nil))) (by decide +kernel)
private theorem p11106208931 : Nat.Prime 11106208931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (12517, 1), (88729, 1)]) (.cons p2 (.cons p5 (.cons p12517 (.cons p88729 .nil)))) (by decide +kernel)
private theorem p98543 : Nat.Prime 98543 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1699, 1)]) (.cons p2 (.cons p29 (.cons p1699 .nil))) (by decide +kernel)
private theorem p591259 : Nat.Prime 591259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (98543, 1)]) (.cons p2 (.cons p3 (.cons p98543 .nil))) (by decide +kernel)
private theorem p11106209057 : Nat.Prime 11106209057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (587, 1), (591259, 1)]) (.cons p2 (.cons p587 (.cons p591259 .nil))) (by decide +kernel)
private theorem row26345 : Covered 26345 26346 :=
  one (certified_pair (j:=26345) (d:=63) p11106208931 p11106209057 (by decide +kernel))
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p308529217 : Nat.Prime 308529217 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (61, 1), (2927, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p2927 .nil)))) (by decide +kernel)
private theorem p1851175303 : Nat.Prime 1851175303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (308529217, 1)]) (.cons p2 (.cons p3 (.cons p308529217 .nil))) (by decide +kernel)
private theorem p11107051819 : Nat.Prime 11107051819 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1851175303, 1)]) (.cons p2 (.cons p3 (.cons p1851175303 .nil))) (by decide +kernel)
private theorem p3479653 : Nat.Prime 3479653 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (11, 1), (29, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p101 .nil))))) (by decide +kernel)
private theorem p11107052377 : Nat.Prime 11107052377 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (3479653, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p3479653 .nil))))) (by decide +kernel)
private theorem row26346 : Covered 26346 26347 :=
  one (certified_pair (j:=26346) (d:=279) p11107051819 p11107052377 (by decide +kernel))
private theorem p20341 : Nat.Prime 20341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p28192627 : Nat.Prime 28192627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (20341, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p20341 .nil))))) (by decide +kernel)
private theorem p11107895039 : Nat.Prime 11107895039 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (197, 1), (28192627, 1)]) (.cons p2 (.cons p197 (.cons p28192627 .nil))) (by decide +kernel)
private theorem p32713 : Nat.Prime 32713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p11107895429 : Nat.Prime 11107895429 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (67, 1), (181, 1), (32713, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p181 (.cons p32713 .nil))))) (by decide +kernel)
private theorem row26347 : Covered 26347 26348 :=
  one (certified_pair (j:=26347) (d:=195) p11107895039 p11107895429 (by decide +kernel))
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p1168357 : Nat.Prime 1168357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (1987, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1987 .nil)))) (by decide +kernel)
private theorem p11108738357 : Nat.Prime 11108738357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2377, 1), (1168357, 1)]) (.cons p2 (.cons p2377 (.cons p1168357 .nil))) (by decide +kernel)
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p78497 : Nat.Prime 78497 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (223, 1)]) (.cons p2 (.cons p11 (.cons p223 .nil))) (by decide +kernel)
private theorem p11108738447 : Nat.Prime 11108738447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (5443, 1), (78497, 1)]) (.cons p2 (.cons p13 (.cons p5443 (.cons p78497 .nil)))) (by decide +kernel)
private theorem row26348 : Covered 26348 26349 :=
  one (certified_pair (j:=26348) (d:=45) p11108738357 p11108738447 (by decide +kernel))
private theorem p9719 : Nat.Prime 9719 :=
  certified_prime (a:=17) (f:=[(2, 1), (43, 1), (113, 1)]) (.cons p2 (.cons p43 (.cons p113 .nil))) (by decide +kernel)
private theorem p174943 : Nat.Prime 174943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (9719, 1)]) (.cons p2 (.cons p3 (.cons p9719 .nil))) (by decide +kernel)
private theorem p462899179 : Nat.Prime 462899179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (174943, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p174943 .nil)))) (by decide +kernel)
private theorem p11109580297 : Nat.Prime 11109580297 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (462899179, 1)]) (.cons p2 (.cons p3 (.cons p462899179 .nil))) (by decide +kernel)
private theorem p1851597151 : Nat.Prime 1851597151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (613, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p613 (.cons p1549 .nil)))))) (by decide +kernel)
private theorem p11109582907 : Nat.Prime 11109582907 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1851597151, 1)]) (.cons p2 (.cons p3 (.cons p1851597151 .nil))) (by decide +kernel)
private theorem row26349 : Covered 26349 26350 :=
  one (certified_pair (j:=26349) (d:=1305) p11109580297 p11109582907 (by decide +kernel))
private theorem p6961 : Nat.Prime 6961 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p163388593 : Nat.Prime 163388593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (163, 1), (6961, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p6961 .nil)))) (by decide +kernel)
private theorem p5555212163 : Nat.Prime 5555212163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (163388593, 1)]) (.cons p2 (.cons p17 (.cons p163388593 .nil))) (by decide +kernel)
private theorem p11110424327 : Nat.Prime 11110424327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5555212163, 1)]) (.cons p2 (.cons p5555212163 .nil)) (by decide +kernel)
private theorem p12281 : Nat.Prime 12281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p307 .nil))) (by decide +kernel)
private theorem p221059 : Nat.Prime 221059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (12281, 1)]) (.cons p2 (.cons p3 (.cons p12281 .nil))) (by decide +kernel)
private theorem p11110425341 : Nat.Prime 11110425341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (359, 1), (221059, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p359 (.cons p221059 .nil))))) (by decide +kernel)
private theorem row26350 : Covered 26350 26351 :=
  one (certified_pair (j:=26350) (d:=507) p11110424327 p11110425341 (by decide +kernel))
private theorem p793661993 : Nat.Prime 793661993 :=
  certified_prime (a:=3) (f:=[(2, 3), (293, 1), (547, 1), (619, 1)]) (.cons p2 (.cons p293 (.cons p547 (.cons p619 .nil)))) (by decide +kernel)
private theorem p11111267903 : Nat.Prime 11111267903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (793661993, 1)]) (.cons p2 (.cons p7 (.cons p793661993 .nil))) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p737017 : Nat.Prime 737017 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (41, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p107 .nil))))) (by decide +kernel)
private theorem p11111268293 : Nat.Prime 11111268293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3769, 1), (737017, 1)]) (.cons p2 (.cons p3769 (.cons p737017 .nil))) (by decide +kernel)
private theorem row26351 : Covered 26351 26352 :=
  one (certified_pair (j:=26351) (d:=195) p11111267903 p11111268293 (by decide +kernel))
private theorem p12409 : Nat.Prime 12409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p17471873 : Nat.Prime 17471873 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (12409, 1)]) (.cons p2 (.cons p11 (.cons p12409 .nil))) (by decide +kernel)
private theorem p11112111229 : Nat.Prime 11112111229 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (53, 1), (17471873, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p17471873 .nil)))) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p125221 : Nat.Prime 125221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2087 .nil)))) (by decide +kernel)
private theorem p617339531 : Nat.Prime 617339531 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (29, 1), (125221, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 (.cons p125221 .nil))))) (by decide +kernel)
private theorem p11112111559 : Nat.Prime 11112111559 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (617339531, 1)]) (.cons p2 (.cons p3 (.cons p617339531 .nil))) (by decide +kernel)
private theorem row26352 : Covered 26352 26353 :=
  one (certified_pair (j:=26352) (d:=165) p11112111229 p11112111559 (by decide +kernel))
private theorem p7529 : Nat.Prime 7529 :=
  certified_prime (a:=3) (f:=[(2, 3), (941, 1)]) (.cons p2 (.cons p941 .nil)) (by decide +kernel)
private theorem p11112954581 : Nat.Prime 11112954581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (811, 1), (7529, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p811 (.cons p7529 .nil)))))) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4657567 : Nat.Prime 4657567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1), (3221, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p3221 .nil)))) (by decide +kernel)
private theorem p11112954863 : Nat.Prime 11112954863 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1193, 1), (4657567, 1)]) (.cons p2 (.cons p1193 (.cons p4657567 .nil))) (by decide +kernel)
private theorem row26353 : Covered 26353 26354 :=
  one (certified_pair (j:=26353) (d:=141) p11112954581 p11112954863 (by decide +kernel))
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p26437 : Nat.Prime 26437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p2203 .nil))) (by decide +kernel)
private theorem p105097 : Nat.Prime 105097 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (29, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p151 .nil)))) (by decide +kernel)
private theorem p11113797557 : Nat.Prime 11113797557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (26437, 1), (105097, 1)]) (.cons p2 (.cons p26437 (.cons p105097 .nil))) (by decide +kernel)
private theorem p5556899303 : Nat.Prime 5556899303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (757, 1), (44221, 1)]) (.cons p2 (.cons p83 (.cons p757 (.cons p44221 .nil)))) (by decide +kernel)
private theorem p11113798607 : Nat.Prime 11113798607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5556899303, 1)]) (.cons p2 (.cons p5556899303 .nil)) (by decide +kernel)
private theorem row26354 : Covered 26354 26355 :=
  one (certified_pair (j:=26354) (d:=525) p11113797557 p11113798607 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p11114641171 : Nat.Prime 11114641171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (379, 1), (499, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p379 (.cons p499 (.cons p653 .nil)))))) (by decide +kernel)
private theorem p65633 : Nat.Prime 65633 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p293 .nil))) (by decide +kernel)
private theorem p131267 : Nat.Prime 131267 :=
  certified_prime (a:=2) (f:=[(2, 1), (65633, 1)]) (.cons p2 (.cons p65633 .nil)) (by decide +kernel)
private theorem p4725613 : Nat.Prime 4725613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (131267, 1)]) (.cons p2 (.cons p3 (.cons p131267 .nil))) (by decide +kernel)
private theorem p11114641777 : Nat.Prime 11114641777 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 1), (7, 2), (4725613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4725613 .nil)))) (by decide +kernel)
private theorem row26355 : Covered 26355 26356 :=
  one (certified_pair (j:=26355) (d:=303) p11114641171 p11114641777 (by decide +kernel))
private theorem p6709 : Nat.Prime 6709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p118343 : Nat.Prime 118343 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (79, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p107 .nil)))) (by decide +kernel)
private theorem p11115484619 : Nat.Prime 11115484619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (6709, 1), (118343, 1)]) (.cons p2 (.cons p7 (.cons p6709 (.cons p118343 .nil)))) (by decide +kernel)
private theorem p64661 : Nat.Prime 64661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p61 .nil)))) (by decide +kernel)
private theorem p17587793 : Nat.Prime 17587793 :=
  certified_prime (a:=5) (f:=[(2, 4), (17, 1), (64661, 1)]) (.cons p2 (.cons p17 (.cons p64661 .nil))) (by decide +kernel)
private theorem p11115485177 : Nat.Prime 11115485177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (79, 1), (17587793, 1)]) (.cons p2 (.cons p79 (.cons p17587793 .nil))) (by decide +kernel)
private theorem row26356 : Covered 26356 26357 :=
  one (certified_pair (j:=26356) (d:=279) p11115484619 p11115485177 (by decide +kernel))
private theorem p11116328189 : Nat.Prime 11116328189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (593, 2), (1129, 1)]) (.cons p2 (.cons p7 (.cons p593 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p5281 : Nat.Prime 5281 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p31687 : Nat.Prime 31687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5281, 1)]) (.cons p2 (.cons p3 (.cons p5281 .nil))) (by decide +kernel)
private theorem p506993 : Nat.Prime 506993 :=
  certified_prime (a:=3) (f:=[(2, 4), (31687, 1)]) (.cons p2 (.cons p31687 .nil)) (by decide +kernel)
private theorem p11116328519 : Nat.Prime 11116328519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (19, 1), (577, 1), (506993, 1)]) (.cons p2 (.cons p19 (.cons p577 (.cons p506993 .nil)))) (by decide +kernel)
private theorem row26357 : Covered 26357 26358 :=
  one (certified_pair (j:=26357) (d:=165) p11116328189 p11116328519 (by decide +kernel))
private theorem p18289 : Nat.Prime 18289 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p548671 : Nat.Prime 548671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (18289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18289 .nil)))) (by decide +kernel)
private theorem p11117171803 : Nat.Prime 11117171803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (307, 1), (548671, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p307 (.cons p548671 .nil))))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p11117171881 : Nat.Prime 11117171881 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (53, 1), (137, 1), (4253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p137 (.cons p4253 .nil)))))) (by decide +kernel)
private theorem row26358 : Covered 26358 26359 :=
  one (certified_pair (j:=26358) (d:=39) p11117171803 p11117171881 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p11118015071 : Nat.Prime 11118015071 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (43, 1), (907, 1), (983, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p43 (.cons p907 (.cons p983 .nil)))))) (by decide +kernel)
private theorem p26879 : Nat.Prime 26879 :=
  certified_prime (a:=13) (f:=[(2, 1), (89, 1), (151, 1)]) (.cons p2 (.cons p89 (.cons p151 .nil))) (by decide +kernel)
private theorem p9891473 : Nat.Prime 9891473 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (26879, 1)]) (.cons p2 (.cons p23 (.cons p26879 .nil))) (by decide +kernel)
private theorem p11118015653 : Nat.Prime 11118015653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (281, 1), (9891473, 1)]) (.cons p2 (.cons p281 (.cons p9891473 .nil))) (by decide +kernel)
private theorem row26359 : Covered 26359 26360 :=
  one (certified_pair (j:=26359) (d:=291) p11118015071 p11118015653 (by decide +kernel))
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p10601 : Nat.Prime 10601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p11118858851 : Nat.Prime 11118858851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (1907, 1), (10601, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1907 (.cons p10601 .nil))))) (by decide +kernel)
private theorem p20297 : Nat.Prime 20297 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (59, 1)]) (.cons p2 (.cons p43 (.cons p59 .nil))) (by decide +kernel)
private theorem p11118858977 : Nat.Prime 11118858977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (17, 1), (19, 1), (53, 1), (20297, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p53 (.cons p20297 .nil))))) (by decide +kernel)
private theorem row26360 : Covered 26360 26361 :=
  one (certified_pair (j:=26360) (d:=63) p11118858851 p11118858977 (by decide +kernel))
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p30649 : Nat.Prime 30649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1277, 1)]) (.cons p2 (.cons p3 (.cons p1277 .nil))) (by decide +kernel)
private theorem p11119702393 : Nat.Prime 11119702393 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (5039, 1), (30649, 1)]) (.cons p2 (.cons p3 (.cons p5039 (.cons p30649 .nil)))) (by decide +kernel)
private theorem p27254173 : Nat.Prime 27254173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1), (47, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p47 (.cons p191 .nil)))))) (by decide +kernel)
private theorem p926641883 : Nat.Prime 926641883 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (27254173, 1)]) (.cons p2 (.cons p17 (.cons p27254173 .nil))) (by decide +kernel)
private theorem p1853283767 : Nat.Prime 1853283767 :=
  certified_prime (a:=5) (f:=[(2, 1), (926641883, 1)]) (.cons p2 (.cons p926641883 .nil)) (by decide +kernel)
private theorem p11119702603 : Nat.Prime 11119702603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1853283767, 1)]) (.cons p2 (.cons p3 (.cons p1853283767 .nil))) (by decide +kernel)
private theorem row26361 : Covered 26361 26362 :=
  one (certified_pair (j:=26361) (d:=105) p11119702393 p11119702603 (by decide +kernel))
private theorem p9257 : Nat.Prime 9257 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (89, 1)]) (.cons p2 (.cons p13 (.cons p89 .nil))) (by decide +kernel)
private theorem p44840909 : Nat.Prime 44840909 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (173, 1), (9257, 1)]) (.cons p2 (.cons p7 (.cons p173 (.cons p9257 .nil)))) (by decide +kernel)
private theorem p89681819 : Nat.Prime 89681819 :=
  certified_prime (a:=2) (f:=[(2, 1), (44840909, 1)]) (.cons p2 (.cons p44840909 .nil)) (by decide +kernel)
private theorem p5560272779 : Nat.Prime 5560272779 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (89681819, 1)]) (.cons p2 (.cons p31 (.cons p89681819 .nil))) (by decide +kernel)
private theorem p11120545559 : Nat.Prime 11120545559 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5560272779, 1)]) (.cons p2 (.cons p5560272779 .nil)) (by decide +kernel)
private theorem p303409 : Nat.Prime 303409 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (7, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p11120546669 : Nat.Prime 11120546669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (17, 1), (303409, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p303409 .nil))))) (by decide +kernel)
private theorem row26362 : Covered 26362 26363 :=
  one (certified_pair (j:=26362) (d:=555) p11120545559 p11120546669 (by decide +kernel))
private theorem p579239 : Nat.Prime 579239 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (113, 1), (233, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p233 .nil)))) (by decide +kernel)
private theorem p13901737 : Nat.Prime 13901737 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (579239, 1)]) (.cons p2 (.cons p3 (.cons p579239 .nil))) (by decide +kernel)
private theorem p5560694801 : Nat.Prime 5560694801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (13901737, 1)]) (.cons p2 (.cons p5 (.cons p13901737 .nil))) (by decide +kernel)
private theorem p11121389603 : Nat.Prime 11121389603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5560694801, 1)]) (.cons p2 (.cons p5560694801 .nil)) (by decide +kernel)
private theorem p5273 : Nat.Prime 5273 :=
  certified_prime (a:=3) (f:=[(2, 3), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p69508687 : Nat.Prime 69508687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 3), (5273, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5273 .nil)))) (by decide +kernel)
private theorem p11121389921 : Nat.Prime 11121389921 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 1), (69508687, 1)]) (.cons p2 (.cons p5 (.cons p69508687 .nil))) (by decide +kernel)
private theorem row26363 : Covered 26363 26364 :=
  one (certified_pair (j:=26363) (d:=159) p11121389603 p11121389921 (by decide +kernel))
private theorem p6199 : Nat.Prime 6199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p42719 : Nat.Prime 42719 :=
  certified_prime (a:=19) (f:=[(2, 1), (13, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p11122233403 : Nat.Prime 11122233403 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (6199, 1), (42719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6199 (.cons p42719 .nil))))) (by decide +kernel)
private theorem p30895093 : Nat.Prime 30895093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (29, 1), (101, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p101 (.cons p293 .nil))))) (by decide +kernel)
private theorem p11122233481 : Nat.Prime 11122233481 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (30895093, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p30895093 .nil)))) (by decide +kernel)
private theorem row26364 : Covered 26364 26365 :=
  one (certified_pair (j:=26364) (d:=39) p11122233403 p11122233481 (by decide +kernel))
private theorem p631993 : Nat.Prime 631993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p556153841 : Nat.Prime 556153841 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (631993, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p631993 .nil)))) (by decide +kernel)
private theorem p11123076821 : Nat.Prime 11123076821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (556153841, 1)]) (.cons p2 (.cons p5 (.cons p556153841 .nil))) (by decide +kernel)
private theorem p14551 : Nat.Prime 14551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p5383871 : Nat.Prime 5383871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (37, 1), (14551, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p14551 .nil)))) (by decide +kernel)
private theorem p11123077487 : Nat.Prime 11123077487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1033, 1), (5383871, 1)]) (.cons p2 (.cons p1033 (.cons p5383871 .nil))) (by decide +kernel)
private theorem row26365 : Covered 26365 26366 :=
  one (certified_pair (j:=26365) (d:=333) p11123076821 p11123077487 (by decide +kernel))
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p98143 : Nat.Prime 98143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1487 .nil)))) (by decide +kernel)
private theorem p60456089 : Nat.Prime 60456089 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (11, 1), (98143, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p98143 .nil)))) (by decide +kernel)
private theorem p120912179 : Nat.Prime 120912179 :=
  certified_prime (a:=2) (f:=[(2, 1), (60456089, 1)]) (.cons p2 (.cons p60456089 .nil)) (by decide +kernel)
private theorem p11123920469 : Nat.Prime 11123920469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (120912179, 1)]) (.cons p2 (.cons p23 (.cons p120912179 .nil))) (by decide +kernel)
private theorem p449161 : Nat.Prime 449161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p197 .nil))))) (by decide +kernel)
private theorem p11123921327 : Nat.Prime 11123921327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (61, 1), (449161, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p61 (.cons p449161 .nil))))) (by decide +kernel)
private theorem row26366 : Covered 26366 26367 :=
  one (certified_pair (j:=26366) (d:=429) p11123920469 p11123921327 (by decide +kernel))
private theorem p312353 : Nat.Prime 312353 :=
  certified_prime (a:=3) (f:=[(2, 5), (43, 1), (227, 1)]) (.cons p2 (.cons p43 (.cons p227 .nil))) (by decide +kernel)
private theorem p11124764449 : Nat.Prime 11124764449 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (53, 1), (312353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p312353 .nil))))) (by decide +kernel)
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p59107 : Nat.Prime 59107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9851, 1)]) (.cons p2 (.cons p3 (.cons p9851 .nil))) (by decide +kernel)
private theorem p11124764899 : Nat.Prime 11124764899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (127, 1), (59107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p127 (.cons p59107 .nil)))))) (by decide +kernel)
private theorem row26367 : Covered 26367 26368 :=
  one (certified_pair (j:=26367) (d:=225) p11124764449 p11124764899 (by decide +kernel))
private theorem p13187 : Nat.Prime 13187 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p19 (.cons p347 .nil))) (by decide +kernel)
private theorem p11125608161 : Nat.Prime 11125608161 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 1), (5273, 1), (13187, 1)]) (.cons p2 (.cons p5 (.cons p5273 (.cons p13187 .nil)))) (by decide +kernel)
private theorem p16319 : Nat.Prime 16319 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (199, 1)]) (.cons p2 (.cons p41 (.cons p199 .nil))) (by decide +kernel)
private theorem p11125608803 : Nat.Prime 11125608803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (19, 1), (233, 1), (16319, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p233 (.cons p16319 .nil)))))) (by decide +kernel)
private theorem row26368 : Covered 26368 26369 :=
  one (certified_pair (j:=26368) (d:=321) p11125608161 p11125608803 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9829021 : Nat.Prime 9829021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (107, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p1531 .nil))))) (by decide +kernel)
private theorem p11126451773 : Nat.Prime 11126451773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (283, 1), (9829021, 1)]) (.cons p2 (.cons p283 (.cons p9829021 .nil))) (by decide +kernel)
private theorem p85588099 : Nat.Prime 85588099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (317, 1), (2647, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p317 (.cons p2647 .nil))))) (by decide +kernel)
private theorem p11126452871 : Nat.Prime 11126452871 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (85588099, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p85588099 .nil)))) (by decide +kernel)
private theorem row26369 : Covered 26369 26370 :=
  one (certified_pair (j:=26369) (d:=549) p11126451773 p11126452871 (by decide +kernel))
private theorem p19141 : Nat.Prime 19141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p114847 : Nat.Prime 114847 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19141, 1)]) (.cons p2 (.cons p3 (.cons p19141 .nil))) (by decide +kernel)
private theorem p11127296137 : Nat.Prime 11127296137 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (367, 1), (114847, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p367 (.cons p114847 .nil))))) (by decide +kernel)
private theorem p11127296251 : Nat.Prime 11127296251 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 4), (7, 1), (101, 1), (1399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 (.cons p1399 .nil)))))) (by decide +kernel)
private theorem row26370 : Covered 26370 26371 :=
  one (certified_pair (j:=26370) (d:=57) p11127296137 p11127296251 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p10909 : Nat.Prime 10909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p11128139993 : Nat.Prime 11128139993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (47, 1), (2713, 1), (10909, 1)]) (.cons p2 (.cons p47 (.cons p2713 (.cons p10909 .nil)))) (by decide +kernel)
private theorem p11128140203 : Nat.Prime 11128140203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (223, 1), (571, 1), (1181, 1)]) (.cons p2 (.cons p37 (.cons p223 (.cons p571 (.cons p1181 .nil))))) (by decide +kernel)
private theorem row26371 : Covered 26371 26372 :=
  one (certified_pair (j:=26371) (d:=105) p11128139993 p11128140203 (by decide +kernel))
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p68281 : Nat.Prime 68281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p569 .nil)))) (by decide +kernel)
private theorem p11128983629 : Nat.Prime 11128983629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (5821, 1), (68281, 1)]) (.cons p2 (.cons p7 (.cons p5821 (.cons p68281 .nil)))) (by decide +kernel)
private theorem p114113 : Nat.Prime 114113 :=
  certified_prime (a:=3) (f:=[(2, 6), (1783, 1)]) (.cons p2 (.cons p1783 .nil)) (by decide +kernel)
private theorem p11128984439 : Nat.Prime 11128984439 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 2), (13, 1), (31, 1), (114113, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p31 (.cons p114113 .nil))))) (by decide +kernel)
private theorem row26372 : Covered 26372 26373 :=
  one (certified_pair (j:=26372) (d:=405) p11128983629 p11128984439 (by decide +kernel))
private theorem p10631 : Nat.Prime 10631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p1063 .nil))) (by decide +kernel)
private theorem p174487 : Nat.Prime 174487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p11129827783 : Nat.Prime 11129827783 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (3, 1), (10631, 1), (174487, 1)]) (.cons p2 (.cons p3 (.cons p10631 (.cons p174487 .nil)))) (by decide +kernel)
private theorem p101531 : Nat.Prime 101531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p71 .nil))))) (by decide +kernel)
private theorem p11129828221 : Nat.Prime 11129828221 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (29, 1), (101531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p101531 .nil)))))) (by decide +kernel)
private theorem row26373 : Covered 26373 26374 :=
  one (certified_pair (j:=26373) (d:=219) p11129827783 p11129828221 (by decide +kernel))
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2417609 : Nat.Prime 2417609 :=
  certified_prime (a:=3) (f:=[(2, 3), (233, 1), (1297, 1)]) (.cons p2 (.cons p233 (.cons p1297 .nil))) (by decide +kernel)
private theorem p11130671837 : Nat.Prime 11130671837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1151, 1), (2417609, 1)]) (.cons p2 (.cons p1151 (.cons p2417609 .nil))) (by decide +kernel)
private theorem p17881 : Nat.Prime 17881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p11130672167 : Nat.Prime 11130672167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (547, 1), (569, 1), (17881, 1)]) (.cons p2 (.cons p547 (.cons p569 (.cons p17881 .nil)))) (by decide +kernel)
private theorem row26374 : Covered 26374 26375 :=
  one (certified_pair (j:=26374) (d:=165) p11130671837 p11130672167 (by decide +kernel))
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5623 : Nat.Prime 5623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p42813523 : Nat.Prime 42813523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (47, 1), (5623, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p5623 .nil)))) (by decide +kernel)
private theorem p428135231 : Nat.Prime 428135231 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (42813523, 1)]) (.cons p2 (.cons p5 (.cons p42813523 .nil))) (by decide +kernel)
private theorem p11131516007 : Nat.Prime 11131516007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (428135231, 1)]) (.cons p2 (.cons p13 (.cons p428135231 .nil))) (by decide +kernel)
private theorem p19877707 : Nat.Prime 19877707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (293, 1), (3769, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p3769 .nil)))) (by decide +kernel)
private theorem p79510829 : Nat.Prime 79510829 :=
  certified_prime (a:=2) (f:=[(2, 2), (19877707, 1)]) (.cons p2 (.cons p19877707 .nil)) (by decide +kernel)
private theorem p11131516061 : Nat.Prime 11131516061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (79510829, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79510829 .nil)))) (by decide +kernel)
private theorem row26375 : Covered 26375 26376 :=
  one (certified_pair (j:=26375) (d:=27) p11131516007 p11131516061 (by decide +kernel))
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p11132360017 : Nat.Prime 11132360017 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (41, 1), (1259, 1), (4493, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1259 (.cons p4493 .nil))))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p67993 : Nat.Prime 67993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p2833 .nil))) (by decide +kernel)
private theorem p4895497 : Nat.Prime 4895497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (67993, 1)]) (.cons p2 (.cons p3 (.cons p67993 .nil))) (by decide +kernel)
private theorem p11132360179 : Nat.Prime 11132360179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (379, 1), (4895497, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p4895497 .nil)))) (by decide +kernel)
private theorem row26376 : Covered 26376 26377 :=
  one (certified_pair (j:=26376) (d:=81) p11132360017 p11132360179 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p269543 : Nat.Prime 269543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (1481, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1481 .nil)))) (by decide +kernel)
private theorem p2783301019 : Nat.Prime 2783301019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1721, 1), (269543, 1)]) (.cons p2 (.cons p3 (.cons p1721 (.cons p269543 .nil)))) (by decide +kernel)
private theorem p11133204077 : Nat.Prime 11133204077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2783301019, 1)]) (.cons p2 (.cons p2783301019 .nil)) (by decide +kernel)
private theorem p8101 : Nat.Prime 8101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1113320431 : Nat.Prime 1113320431 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (509, 1), (8101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p509 (.cons p8101 .nil))))) (by decide +kernel)
private theorem p11133204311 : Nat.Prime 11133204311 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1113320431, 1)]) (.cons p2 (.cons p5 (.cons p1113320431 .nil))) (by decide +kernel)
private theorem row26377 : Covered 26377 26378 :=
  one (certified_pair (j:=26377) (d:=117) p11133204077 p11133204311 (by decide +kernel))
private theorem p11134048091 : Nat.Prime 11134048091 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (127, 1), (227, 1), (3511, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p127 (.cons p227 (.cons p3511 .nil)))))) (by decide +kernel)
private theorem p14143 : Nat.Prime 14143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p2357 .nil))) (by decide +kernel)
private theorem p126523279 : Nat.Prime 126523279 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (71, 1), (14143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p14143 .nil))))) (by decide +kernel)
private theorem p11134048553 : Nat.Prime 11134048553 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (126523279, 1)]) (.cons p2 (.cons p11 (.cons p126523279 .nil))) (by decide +kernel)
private theorem row26378 : Covered 26378 26379 :=
  one (certified_pair (j:=26378) (d:=231) p11134048091 p11134048553 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p201107 : Nat.Prime 201107 :=
  certified_prime (a:=2) (f:=[(2, 1), (193, 1), (521, 1)]) (.cons p2 (.cons p193 (.cons p521 .nil))) (by decide +kernel)
private theorem p1855815397 : Nat.Prime 1855815397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (769, 1), (201107, 1)]) (.cons p2 (.cons p3 (.cons p769 (.cons p201107 .nil)))) (by decide +kernel)
private theorem p11134892383 : Nat.Prime 11134892383 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1855815397, 1)]) (.cons p2 (.cons p3 (.cons p1855815397 .nil))) (by decide +kernel)
private theorem p11134892581 : Nat.Prime 11134892581 :=
  certified_prime_with_fuel (fuel:=34) (a:=39) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (131, 1), (439, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 (.cons p439 (.cons p461 .nil))))))) (by decide +kernel)
private theorem row26379 : Covered 26379 26380 :=
  one (certified_pair (j:=26379) (d:=99) p11134892383 p11134892581 (by decide +kernel))
private theorem p8310251 : Nat.Prime 8310251 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 3), (13, 1), (2557, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2557 .nil)))) (by decide +kernel)
private theorem p11135736341 : Nat.Prime 11135736341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (8310251, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p8310251 .nil)))) (by decide +kernel)
private theorem p245681 : Nat.Prime 245681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p83 .nil)))) (by decide +kernel)
private theorem p11135737007 : Nat.Prime 11135737007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (131, 1), (173, 1), (245681, 1)]) (.cons p2 (.cons p131 (.cons p173 (.cons p245681 .nil)))) (by decide +kernel)
private theorem row26380 : Covered 26380 26381 :=
  one (certified_pair (j:=26380) (d:=333) p11135736341 p11135737007 (by decide +kernel))
private theorem p972967 : Nat.Prime 972967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (5231, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p5231 .nil)))) (by decide +kernel)
private theorem p11136580283 : Nat.Prime 11136580283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (59, 1), (97, 1), (972967, 1)]) (.cons p2 (.cons p59 (.cons p97 (.cons p972967 .nil)))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p41621 : Nat.Prime 41621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (2081, 1)]) (.cons p2 (.cons p5 (.cons p2081 .nil))) (by decide +kernel)
private theorem p83243 : Nat.Prime 83243 :=
  certified_prime (a:=2) (f:=[(2, 1), (41621, 1)]) (.cons p2 (.cons p41621 .nil)) (by decide +kernel)
private theorem p11136581513 : Nat.Prime 11136581513 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (2389, 1), (83243, 1)]) (.cons p2 (.cons p7 (.cons p2389 (.cons p83243 .nil)))) (by decide +kernel)
private theorem row26381 : Covered 26381 26382 :=
  one (certified_pair (j:=26381) (d:=615) p11136580283 p11136581513 (by decide +kernel))
private theorem p4397 : Nat.Prime 4397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p1856237521 : Nat.Prime 1856237521 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (1759, 1), (4397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1759 (.cons p4397 .nil))))) (by decide +kernel)
private theorem p11137425127 : Nat.Prime 11137425127 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1856237521, 1)]) (.cons p2 (.cons p3 (.cons p1856237521 .nil))) (by decide +kernel)
private theorem p11137425181 : Nat.Prime 11137425181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (31, 1), (149, 1), (5741, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p149 (.cons p5741 .nil))))))) (by decide +kernel)
private theorem row26382 : Covered 26382 26383 :=
  one (certified_pair (j:=26382) (d:=27) p11137425127 p11137425181 (by decide +kernel))
private theorem p8237 : Nat.Prime 8237 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (71, 1)]) (.cons p2 (.cons p29 (.cons p71 .nil))) (by decide +kernel)
private theorem p42257 : Nat.Prime 42257 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (139, 1)]) (.cons p2 (.cons p19 (.cons p139 .nil))) (by decide +kernel)
private theorem p1392283637 : Nat.Prime 1392283637 :=
  certified_prime (a:=2) (f:=[(2, 2), (8237, 1), (42257, 1)]) (.cons p2 (.cons p8237 (.cons p42257 .nil))) (by decide +kernel)
private theorem p11138269097 : Nat.Prime 11138269097 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1392283637, 1)]) (.cons p2 (.cons p1392283637 .nil)) (by decide +kernel)
private theorem p81649 : Nat.Prime 81649 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 6), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p326597 : Nat.Prime 326597 :=
  certified_prime (a:=2) (f:=[(2, 2), (81649, 1)]) (.cons p2 (.cons p81649 .nil)) (by decide +kernel)
private theorem p1959583 : Nat.Prime 1959583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (326597, 1)]) (.cons p2 (.cons p3 (.cons p326597 .nil))) (by decide +kernel)
private theorem p795590699 : Nat.Prime 795590699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (1959583, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1959583 .nil)))) (by decide +kernel)
private theorem p11138269787 : Nat.Prime 11138269787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (795590699, 1)]) (.cons p2 (.cons p7 (.cons p795590699 .nil))) (by decide +kernel)
private theorem row26383 : Covered 26383 26384 :=
  one (certified_pair (j:=26383) (d:=345) p11138269097 p11138269787 (by decide +kernel))
private theorem p359419 : Nat.Prime 359419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (1619, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1619 .nil)))) (by decide +kernel)
private theorem p107106863 : Nat.Prime 107106863 :=
  certified_prime (a:=5) (f:=[(2, 1), (149, 1), (359419, 1)]) (.cons p2 (.cons p149 (.cons p359419 .nil))) (by decide +kernel)
private theorem p11139113753 : Nat.Prime 11139113753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (107106863, 1)]) (.cons p2 (.cons p13 (.cons p107106863 .nil))) (by decide +kernel)
private theorem p13420619 : Nat.Prime 13420619 :=
  certified_prime (a:=2) (f:=[(2, 1), (2441, 1), (2749, 1)]) (.cons p2 (.cons p2441 (.cons p2749 .nil))) (by decide +kernel)
private theorem p11139113771 : Nat.Prime 11139113771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (83, 1), (13420619, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p13420619 .nil)))) (by decide +kernel)
private theorem row26384 : Covered 26384 26385 :=
  one (certified_pair (j:=26384) (d:=9) p11139113753 p11139113771 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p11139958057 : Nat.Prime 11139958057 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (43, 1), (1663, 1), (6491, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1663 (.cons p6491 .nil))))) (by decide +kernel)
private theorem p19301 : Nat.Prime 19301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p11139958171 : Nat.Prime 11139958171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 2), (53, 1), (19301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 (.cons p19301 .nil)))))) (by decide +kernel)
private theorem row26385 : Covered 26385 26386 :=
  one (certified_pair (j:=26385) (d:=57) p11139958057 p11139958171 (by decide +kernel))
private theorem p60101 : Nat.Prime 60101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p163835327 : Nat.Prime 163835327 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (47, 1), (60101, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p60101 .nil)))) (by decide +kernel)
private theorem p11140802237 : Nat.Prime 11140802237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (163835327, 1)]) (.cons p2 (.cons p17 (.cons p163835327 .nil))) (by decide +kernel)
private theorem p9619 : Nat.Prime 9619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p18097 : Nat.Prime 18097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2785200689 : Nat.Prime 2785200689 :=
  certified_prime (a:=3) (f:=[(2, 4), (9619, 1), (18097, 1)]) (.cons p2 (.cons p9619 (.cons p18097 .nil))) (by decide +kernel)
private theorem p5570401379 : Nat.Prime 5570401379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2785200689, 1)]) (.cons p2 (.cons p2785200689 .nil)) (by decide +kernel)
private theorem p11140802759 : Nat.Prime 11140802759 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5570401379, 1)]) (.cons p2 (.cons p5570401379 .nil)) (by decide +kernel)
private theorem row26386 : Covered 26386 26387 :=
  one (certified_pair (j:=26386) (d:=261) p11140802237 p11140802759 (by decide +kernel))
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p192097351 : Nat.Prime 192097351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (157, 1), (2719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p2719 .nil))))) (by decide +kernel)
private theorem p11141646359 : Nat.Prime 11141646359 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (29, 1), (192097351, 1)]) (.cons p2 (.cons p29 (.cons p192097351 .nil))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p397915981 : Nat.Prime 397915981 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (43, 1), (2003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p43 (.cons p2003 .nil))))))) (by decide +kernel)
private theorem p11141647469 : Nat.Prime 11141647469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (397915981, 1)]) (.cons p2 (.cons p7 (.cons p397915981 .nil))) (by decide +kernel)
private theorem row26387 : Covered 26387 26388 :=
  one (certified_pair (j:=26387) (d:=555) p11141646359 p11141647469 (by decide +kernel))
private theorem p123805457 : Nat.Prime 123805457 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (83, 1), (1759, 1)]) (.cons p2 (.cons p53 (.cons p83 (.cons p1759 .nil)))) (by decide +kernel)
private theorem p11142491131 : Nat.Prime 11142491131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (123805457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p123805457 .nil)))) (by decide +kernel)
private theorem p32941 : Nat.Prime 32941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p16009327 : Nat.Prime 16009327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (32941, 1)]) (.cons p2 (.cons p3 (.cons p32941 .nil))) (by decide +kernel)
private theorem p11142491593 : Nat.Prime 11142491593 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (16009327, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p16009327 .nil)))) (by decide +kernel)
private theorem row26388 : Covered 26388 26389 :=
  one (certified_pair (j:=26388) (d:=231) p11142491131 p11142491593 (by decide +kernel))
private theorem p127033 : Nat.Prime 127033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (67, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p79 .nil)))) (by decide +kernel)
private theorem p64786831 : Nat.Prime 64786831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (127033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p127033 .nil))))) (by decide +kernel)
private theorem p11143334933 : Nat.Prime 11143334933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43, 1), (64786831, 1)]) (.cons p2 (.cons p43 (.cons p64786831 .nil))) (by decide +kernel)
private theorem p6803 : Nat.Prime 6803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p19 (.cons p179 .nil))) (by decide +kernel)
private theorem p489817 : Nat.Prime 489817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (6803, 1)]) (.cons p2 (.cons p3 (.cons p6803 .nil))) (by decide +kernel)
private theorem p11143336751 : Nat.Prime 11143336751 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 1), (5, 3), (7, 1), (13, 1), (489817, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p489817 .nil))))) (by decide +kernel)
private theorem row26389 : Covered 26389 26390 :=
  one (certified_pair (j:=26389) (d:=909) p11143334933 p11143336751 (by decide +kernel))
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p52177 : Nat.Prime 52177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p1087 .nil))) (by decide +kernel)
private theorem p1460957 : Nat.Prime 1460957 :=
  certified_prime (a:=14) (f:=[(2, 2), (7, 1), (52177, 1)]) (.cons p2 (.cons p7 (.cons p52177 .nil))) (by decide +kernel)
private theorem p11144179997 : Nat.Prime 11144179997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1907, 1), (1460957, 1)]) (.cons p2 (.cons p1907 (.cons p1460957 .nil))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p11144180711 : Nat.Prime 11144180711 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (109, 1), (419, 1), (1877, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p109 (.cons p419 (.cons p1877 .nil)))))) (by decide +kernel)
private theorem row26390 : Covered 26390 26391 :=
  one (certified_pair (j:=26390) (d:=357) p11144179997 p11144180711 (by decide +kernel))
private theorem p29437 : Nat.Prime 29437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p223 .nil)))) (by decide +kernel)
private theorem p11145024823 : Nat.Prime 11145024823 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (709, 1), (29437, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p709 (.cons p29437 .nil))))) (by decide +kernel)
private theorem p295123 : Nat.Prime 295123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p487 .nil)))) (by decide +kernel)
private theorem p11145024973 : Nat.Prime 11145024973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (1049, 1), (295123, 1)]) (.cons p2 (.cons p3 (.cons p1049 (.cons p295123 .nil)))) (by decide +kernel)
private theorem row26391 : Covered 26391 26392 :=
  one (certified_pair (j:=26391) (d:=75) p11145024823 p11145024973 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p11145869261 : Nat.Prime 11145869261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (1847, 1), (5693, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1847 (.cons p5693 .nil))))) (by decide +kernel)
private theorem p25117 : Nat.Prime 25117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p11145869687 : Nat.Prime 11145869687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (1093, 1), (25117, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1093 (.cons p25117 .nil))))) (by decide +kernel)
private theorem row26392 : Covered 26392 26393 :=
  one (certified_pair (j:=26392) (d:=213) p11145869261 p11145869687 (by decide +kernel))
private theorem p36493 : Nat.Prime 36493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3041, 1)]) (.cons p2 (.cons p3 (.cons p3041 .nil))) (by decide +kernel)
private theorem p214359883 : Nat.Prime 214359883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (89, 1), (36493, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p36493 .nil))))) (by decide +kernel)
private theorem p11146713917 : Nat.Prime 11146713917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (214359883, 1)]) (.cons p2 (.cons p13 (.cons p214359883 .nil))) (by decide +kernel)
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p11171 : Nat.Prime 11171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1117, 1)]) (.cons p2 (.cons p5 (.cons p1117 .nil))) (by decide +kernel)
private theorem p11146714247 : Nat.Prime 11146714247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (83, 1), (6011, 1), (11171, 1)]) (.cons p2 (.cons p83 (.cons p6011 (.cons p11171 .nil)))) (by decide +kernel)
private theorem row26393 : Covered 26393 26394 :=
  one (certified_pair (j:=26393) (d:=165) p11146713917 p11146714247 (by decide +kernel))
private theorem p197651 : Nat.Prime 197651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (59, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p67 .nil)))) (by decide +kernel)
private theorem p395303 : Nat.Prime 395303 :=
  certified_prime (a:=5) (f:=[(2, 1), (197651, 1)]) (.cons p2 (.cons p197651 .nil)) (by decide +kernel)
private theorem p790607 : Nat.Prime 790607 :=
  certified_prime (a:=5) (f:=[(2, 1), (395303, 1)]) (.cons p2 (.cons p395303 .nil)) (by decide +kernel)
private theorem p11147558701 : Nat.Prime 11147558701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (47, 1), (790607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p790607 .nil))))) (by decide +kernel)
private theorem p11147558743 : Nat.Prime 11147558743 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (3, 4), (19, 1), (97, 1), (37337, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 (.cons p37337 .nil))))) (by decide +kernel)
private theorem row26394 : Covered 26394 26395 :=
  one (certified_pair (j:=26394) (d:=21) p11147558701 p11147558743 (by decide +kernel))
private theorem p28729 : Nat.Prime 28729 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 3), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p13859 : Nat.Prime 13859 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (41, 1)]) (.cons p2 (.cons p13 (.cons p41 .nil))) (by decide +kernel)
private theorem p194027 : Nat.Prime 194027 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13859, 1)]) (.cons p2 (.cons p7 (.cons p13859 .nil))) (by decide +kernel)
private theorem p11148403367 : Nat.Prime 11148403367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (28729, 1), (194027, 1)]) (.cons p2 (.cons p28729 (.cons p194027 .nil))) (by decide +kernel)
private theorem p26713 : Nat.Prime 26713 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p11148403421 : Nat.Prime 11148403421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (271, 1), (26713, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p271 (.cons p26713 .nil)))))) (by decide +kernel)
private theorem row26395 : Covered 26395 26396 :=
  one (certified_pair (j:=26395) (d:=27) p11148403367 p11148403421 (by decide +kernel))
private theorem p7681 : Nat.Prime 7681 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11149248017 : Nat.Prime 11149248017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (257, 1), (353, 1), (7681, 1)]) (.cons p2 (.cons p257 (.cons p353 (.cons p7681 .nil)))) (by decide +kernel)
private theorem p3726353 : Nat.Prime 3726353 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 4), (97, 1)]) (.cons p2 (.cons p7 (.cons p97 .nil))) (by decide +kernel)
private theorem p5574624089 : Nat.Prime 5574624089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (3726353, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p3726353 .nil)))) (by decide +kernel)
private theorem p11149248179 : Nat.Prime 11149248179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5574624089, 1)]) (.cons p2 (.cons p5574624089 .nil)) (by decide +kernel)
private theorem row26396 : Covered 26396 26397 :=
  one (certified_pair (j:=26396) (d:=81) p11149248017 p11149248179 (by decide +kernel))
private theorem p7589 : Nat.Prime 7589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p271 .nil))) (by decide +kernel)
private theorem p17491 : Nat.Prime 17491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p11150092717 : Nat.Prime 11150092717 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 2), (3, 1), (7, 1), (7589, 1), (17491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7589 (.cons p17491 .nil))))) (by decide +kernel)
private theorem p16921 : Nat.Prime 16921 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p11150092951 : Nat.Prime 11150092951 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (23, 1), (191, 1), (16921, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p191 (.cons p16921 .nil)))))) (by decide +kernel)
private theorem row26397 : Covered 26397 26398 :=
  one (certified_pair (j:=26397) (d:=117) p11150092717 p11150092951 (by decide +kernel))
private theorem p221047 : Nat.Prime 221047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p277 .nil))))) (by decide +kernel)
private theorem p11150936963 : Nat.Prime 11150936963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (2293, 1), (221047, 1)]) (.cons p2 (.cons p11 (.cons p2293 (.cons p221047 .nil)))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p11150938241 : Nat.Prime 11150938241 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 7), (5, 1), (13, 1), (887, 1), (1511, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p887 (.cons p1511 .nil))))) (by decide +kernel)
private theorem row26398 : Covered 26398 26399 :=
  one (certified_pair (j:=26398) (d:=639) p11150936963 p11150938241 (by decide +kernel))
private theorem p2489237 : Nat.Prime 2489237 :=
  certified_prime (a:=2) (f:=[(2, 2), (653, 1), (953, 1)]) (.cons p2 (.cons p653 (.cons p953 .nil))) (by decide +kernel)
private theorem p19913897 : Nat.Prime 19913897 :=
  certified_prime (a:=3) (f:=[(2, 3), (2489237, 1)]) (.cons p2 (.cons p2489237 .nil)) (by decide +kernel)
private theorem p398277941 : Nat.Prime 398277941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19913897, 1)]) (.cons p2 (.cons p5 (.cons p19913897 .nil))) (by decide +kernel)
private theorem p796555883 : Nat.Prime 796555883 :=
  certified_prime (a:=2) (f:=[(2, 1), (398277941, 1)]) (.cons p2 (.cons p398277941 .nil)) (by decide +kernel)
private theorem p11151782363 : Nat.Prime 11151782363 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (796555883, 1)]) (.cons p2 (.cons p7 (.cons p796555883 .nil))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p278794561 : Nat.Prime 278794561 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 1), (11, 1), (17, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p1553 .nil)))))) (by decide +kernel)
private theorem p11151782441 : Nat.Prime 11151782441 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (278794561, 1)]) (.cons p2 (.cons p5 (.cons p278794561 .nil))) (by decide +kernel)
private theorem row26399 : Covered 26399 26400 :=
  one (certified_pair (j:=26399) (d:=39) p11151782363 p11151782441 (by decide +kernel))
private theorem p613861 : Nat.Prime 613861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p787 .nil))))) (by decide +kernel)
private theorem p11152626649 : Nat.Prime 11152626649 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (757, 1), (613861, 1)]) (.cons p2 (.cons p3 (.cons p757 (.cons p613861 .nil)))) (by decide +kernel)
private theorem p29611 : Nat.Prime 29611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p62773 : Nat.Prime 62773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (5231, 1)]) (.cons p2 (.cons p3 (.cons p5231 .nil))) (by decide +kernel)
private theorem p11152627819 : Nat.Prime 11152627819 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (29611, 1), (62773, 1)]) (.cons p2 (.cons p3 (.cons p29611 (.cons p62773 .nil)))) (by decide +kernel)
private theorem row26400 : Covered 26400 26401 :=
  one (certified_pair (j:=26400) (d:=585) p11152626649 p11152627819 (by decide +kernel))
private theorem p5393 : Nat.Prime 5393 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p194149 : Nat.Prime 194149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5393, 1)]) (.cons p2 (.cons p3 (.cons p5393 .nil))) (by decide +kernel)
private theorem p11153471753 : Nat.Prime 11153471753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (43, 1), (167, 1), (194149, 1)]) (.cons p2 (.cons p43 (.cons p167 (.cons p194149 .nil)))) (by decide +kernel)
private theorem p27471607 : Nat.Prime 27471607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (397, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p397 (.cons p607 .nil))))) (by decide +kernel)
private theorem p11153472443 : Nat.Prime 11153472443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (27471607, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p27471607 .nil)))) (by decide +kernel)
private theorem row26401 : Covered 26401 26402 :=
  one (certified_pair (j:=26401) (d:=345) p11153471753 p11153472443 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p29353463 : Nat.Prime 29353463 :=
  certified_prime (a:=5) (f:=[(2, 1), (1607, 1), (9133, 1)]) (.cons p2 (.cons p1607 (.cons p9133 .nil))) (by decide +kernel)
private theorem p11154315941 : Nat.Prime 11154315941 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (29353463, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29353463 .nil)))) (by decide +kernel)
private theorem p11154318047 : Nat.Prime 11154318047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (131, 1), (3557, 1), (11969, 1)]) (.cons p2 (.cons p131 (.cons p3557 (.cons p11969 .nil)))) (by decide +kernel)
private theorem row26402 : Covered 26402 26403 :=
  one (certified_pair (j:=26402) (d:=1053) p11154315941 p11154318047 (by decide +kernel))
private theorem p929596753 : Nat.Prime 929596753 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (7, 1), (31, 1), (71, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p71 (.cons p419 .nil)))))) (by decide +kernel)
private theorem p11155161037 : Nat.Prime 11155161037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (929596753, 1)]) (.cons p2 (.cons p3 (.cons p929596753 .nil))) (by decide +kernel)
private theorem p1930627 : Nat.Prime 1930627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (283, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p379 .nil)))) (by decide +kernel)
private theorem p11155162807 : Nat.Prime 11155162807 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (107, 1), (1930627, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p1930627 .nil)))) (by decide +kernel)
private theorem row26403 : Covered 26403 26404 :=
  one (certified_pair (j:=26403) (d:=885) p11155161037 p11155162807 (by decide +kernel))
private theorem p99607201 : Nat.Prime 99607201 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 2), (7, 3), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p11156006513 : Nat.Prime 11156006513 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (99607201, 1)]) (.cons p2 (.cons p7 (.cons p99607201 .nil))) (by decide +kernel)
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p11156007251 : Nat.Prime 11156007251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 3), (103, 1), (107, 1), (4049, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p107 (.cons p4049 .nil))))) (by decide +kernel)
private theorem row26404 : Covered 26404 26405 :=
  one (certified_pair (j:=26404) (d:=369) p11156006513 p11156007251 (by decide +kernel))
private theorem p20201 : Nat.Prime 20201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p22584719 : Nat.Prime 22584719 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (43, 1), (20201, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p20201 .nil)))) (by decide +kernel)
private theorem p11156851187 : Nat.Prime 11156851187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (22584719, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p22584719 .nil)))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p145423 : Nat.Prime 145423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (2693, 1)]) (.cons p2 (.cons p3 (.cons p2693 .nil))) (by decide +kernel)
private theorem p11156852561 : Nat.Prime 11156852561 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (5, 1), (7, 1), (137, 1), (145423, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137 (.cons p145423 .nil))))) (by decide +kernel)
private theorem row26405 : Covered 26405 26406 :=
  one (certified_pair (j:=26405) (d:=687) p11156851187 p11156852561 (by decide +kernel))
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p134921 : Nat.Prime 134921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3373, 1)]) (.cons p2 (.cons p5 (.cons p3373 .nil))) (by decide +kernel)
private theorem p11157696859 : Nat.Prime 11157696859 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (179, 1), (134921, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p179 (.cons p134921 .nil)))))) (by decide +kernel)
private theorem p8803 : Nat.Prime 8803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p154968013 : Nat.Prime 154968013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (163, 1), (8803, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p8803 .nil)))) (by decide +kernel)
private theorem p11157696937 : Nat.Prime 11157696937 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 2), (154968013, 1)]) (.cons p2 (.cons p3 (.cons p154968013 .nil))) (by decide +kernel)
private theorem row26406 : Covered 26406 26407 :=
  one (certified_pair (j:=26406) (d:=39) p11157696859 p11157696937 (by decide +kernel))
private theorem p192601 : Nat.Prime 192601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1155607 : Nat.Prime 1155607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (192601, 1)]) (.cons p2 (.cons p3 (.cons p192601 .nil))) (by decide +kernel)
private theorem p39290639 : Nat.Prime 39290639 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (1155607, 1)]) (.cons p2 (.cons p17 (.cons p1155607 .nil))) (by decide +kernel)
private theorem p11158541477 : Nat.Prime 11158541477 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (71, 1), (39290639, 1)]) (.cons p2 (.cons p71 (.cons p39290639 .nil))) (by decide +kernel)
private theorem p11158542431 : Nat.Prime 11158542431 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1597, 1), (99817, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1597 (.cons p99817 .nil))))) (by decide +kernel)
private theorem row26407 : Covered 26407 26408 :=
  one (certified_pair (j:=26407) (d:=477) p11158541477 p11158542431 (by decide +kernel))
private theorem p91243 : Nat.Prime 91243 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (37, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p137 .nil)))) (by decide +kernel)
private theorem p3832207 : Nat.Prime 3832207 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (91243, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p91243 .nil)))) (by decide +kernel)
private theorem p61315313 : Nat.Prime 61315313 :=
  certified_prime (a:=3) (f:=[(2, 4), (3832207, 1)]) (.cons p2 (.cons p3832207 .nil)) (by decide +kernel)
private theorem p11159386967 : Nat.Prime 11159386967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (61315313, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p61315313 .nil)))) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p11159387117 : Nat.Prime 11159387117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (97, 1), (491, 1), (3083, 1)]) (.cons p2 (.cons p19 (.cons p97 (.cons p491 (.cons p3083 .nil))))) (by decide +kernel)
private theorem row26408 : Covered 26408 26409 :=
  one (certified_pair (j:=26408) (d:=75) p11159386967 p11159387117 (by decide +kernel))
private theorem p34721 : Nat.Prime 34721 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11160232147 : Nat.Prime 11160232147 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (2551, 1), (34721, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2551 (.cons p34721 .nil))))) (by decide +kernel)
private theorem p232504837 : Nat.Prime 232504837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (71, 1), (8803, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p71 (.cons p8803 .nil))))) (by decide +kernel)
private theorem p11160232177 : Nat.Prime 11160232177 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (232504837, 1)]) (.cons p2 (.cons p3 (.cons p232504837 .nil))) (by decide +kernel)
private theorem row26409 : Covered 26409 26410 :=
  one (certified_pair (j:=26409) (d:=15) p11160232147 p11160232177 (by decide +kernel))
private theorem p48526421 : Nat.Prime 48526421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (787, 1), (3083, 1)]) (.cons p2 (.cons p5 (.cons p787 (.cons p3083 .nil)))) (by decide +kernel)
private theorem p11161076831 : Nat.Prime 11161076831 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (48526421, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p48526421 .nil)))) (by decide +kernel)
private theorem p11161077797 : Nat.Prime 11161077797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (23, 1), (757, 1), (857, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p23 (.cons p757 (.cons p857 .nil)))))) (by decide +kernel)
private theorem row26410 : Covered 26410 26411 :=
  one (certified_pair (j:=26410) (d:=483) p11161076831 p11161077797 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1395240311 : Nat.Prime 1395240311 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (181, 1), (421, 1), (1831, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p421 (.cons p1831 .nil))))) (by decide +kernel)
private theorem p11161922489 : Nat.Prime 11161922489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1395240311, 1)]) (.cons p2 (.cons p1395240311 .nil)) (by decide +kernel)
private theorem p797280179 : Nat.Prime 797280179 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (41, 1), (431, 1), (1327, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p431 (.cons p1327 .nil))))) (by decide +kernel)
private theorem p11161922507 : Nat.Prime 11161922507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (797280179, 1)]) (.cons p2 (.cons p7 (.cons p797280179 .nil))) (by decide +kernel)
private theorem row26411 : Covered 26411 26412 :=
  one (certified_pair (j:=26411) (d:=9) p11161922489 p11161922507 (by decide +kernel))
private theorem p1900369 : Nat.Prime 1900369 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 3), (53, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p83 .nil)))) (by decide +kernel)
private theorem p11162767507 : Nat.Prime 11162767507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (89, 1), (1900369, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p1900369 .nil))))) (by decide +kernel)
private theorem p134039 : Nat.Prime 134039 :=
  certified_prime (a:=11) (f:=[(2, 1), (29, 1), (2311, 1)]) (.cons p2 (.cons p29 (.cons p2311 .nil))) (by decide +kernel)
private theorem p11162767921 : Nat.Prime 11162767921 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (347, 1), (134039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p347 (.cons p134039 .nil))))) (by decide +kernel)
private theorem row26412 : Covered 26412 26413 :=
  one (certified_pair (j:=26412) (d:=207) p11162767507 p11162767921 (by decide +kernel))
private theorem p25301 : Nat.Prime 25301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5515619 : Nat.Prime 5515619 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (25301, 1)]) (.cons p2 (.cons p109 (.cons p25301 .nil))) (by decide +kernel)
private theorem p11163612857 : Nat.Prime 11163612857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (5515619, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p5515619 .nil)))) (by decide +kernel)
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p8269 : Nat.Prime 8269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p5581806533 : Nat.Prime 5581806533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (4561, 1), (8269, 1)]) (.cons p2 (.cons p37 (.cons p4561 (.cons p8269 .nil)))) (by decide +kernel)
private theorem p11163613067 : Nat.Prime 11163613067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5581806533, 1)]) (.cons p2 (.cons p5581806533 .nil)) (by decide +kernel)
private theorem row26413 : Covered 26413 26414 :=
  one (certified_pair (j:=26413) (d:=105) p11163612857 p11163613067 (by decide +kernel))
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p52817 : Nat.Prime 52817 :=
  certified_prime (a:=3) (f:=[(2, 4), (3301, 1)]) (.cons p2 (.cons p3301 .nil)) (by decide +kernel)
private theorem p1116445747 : Nat.Prime 1116445747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (271, 1), (52817, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p271 (.cons p52817 .nil))))) (by decide +kernel)
private theorem p11164457471 : Nat.Prime 11164457471 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (1116445747, 1)]) (.cons p2 (.cons p5 (.cons p1116445747 .nil))) (by decide +kernel)
private theorem p108233 : Nat.Prime 108233 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (163, 1)]) (.cons p2 (.cons p83 (.cons p163 .nil))) (by decide +kernel)
private theorem p1298797 : Nat.Prime 1298797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (108233, 1)]) (.cons p2 (.cons p3 (.cons p108233 .nil))) (by decide +kernel)
private theorem p11164459013 : Nat.Prime 11164459013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (307, 1), (1298797, 1)]) (.cons p2 (.cons p7 (.cons p307 (.cons p1298797 .nil)))) (by decide +kernel)
private theorem row26414 : Covered 26414 26415 :=
  one (certified_pair (j:=26414) (d:=771) p11164457471 p11164459013 (by decide +kernel))
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p20063 : Nat.Prime 20063 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1433, 1)]) (.cons p2 (.cons p7 (.cons p1433 .nil))) (by decide +kernel)
private theorem p3531089 : Nat.Prime 3531089 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (20063, 1)]) (.cons p2 (.cons p11 (.cons p20063 .nil))) (by decide +kernel)
private theorem p11165303419 : Nat.Prime 11165303419 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1), (3531089, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p3531089 .nil))))) (by decide +kernel)
private theorem p11165303689 : Nat.Prime 11165303689 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (29, 1), (157, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p157 (.cons p1327 .nil))))))) (by decide +kernel)
private theorem row26415 : Covered 26415 26416 :=
  one (certified_pair (j:=26415) (d:=135) p11165303419 p11165303689 (by decide +kernel))
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p53777 : Nat.Prime 53777 :=
  certified_prime (a:=3) (f:=[(2, 4), (3361, 1)]) (.cons p2 (.cons p3361 .nil)) (by decide +kernel)
private theorem p11166148727 : Nat.Prime 11166148727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (31, 1), (197, 1), (53777, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p197 (.cons p53777 .nil))))) (by decide +kernel)
private theorem p153719 : Nat.Prime 153719 :=
  certified_prime (a:=11) (f:=[(2, 1), (151, 1), (509, 1)]) (.cons p2 (.cons p151 (.cons p509 .nil))) (by decide +kernel)
private theorem p12297521 : Nat.Prime 12297521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (153719, 1)]) (.cons p2 (.cons p5 (.cons p153719 .nil))) (by decide +kernel)
private theorem p11166149069 : Nat.Prime 11166149069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (227, 1), (12297521, 1)]) (.cons p2 (.cons p227 (.cons p12297521 .nil))) (by decide +kernel)
private theorem row26416 : Covered 26416 26417 :=
  one (certified_pair (j:=26416) (d:=171) p11166148727 p11166149069 (by decide +kernel))
private theorem p8233 : Nat.Prime 8233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p135637 : Nat.Prime 135637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p127 .nil)))) (by decide +kernel)
private theorem p11166994211 : Nat.Prime 11166994211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (8233, 1), (135637, 1)]) (.cons p2 (.cons p5 (.cons p8233 (.cons p135637 .nil)))) (by decide +kernel)
private theorem p12277 : Nat.Prime 12277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p49109 : Nat.Prime 49109 :=
  certified_prime (a:=2) (f:=[(2, 2), (12277, 1)]) (.cons p2 (.cons p12277 .nil)) (by decide +kernel)
private theorem p18366767 : Nat.Prime 18366767 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (49109, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p49109 .nil)))) (by decide +kernel)
private theorem p11166994337 : Nat.Prime 11166994337 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (19, 1), (18366767, 1)]) (.cons p2 (.cons p19 (.cons p18366767 .nil))) (by decide +kernel)
private theorem row26417 : Covered 26417 26418 :=
  one (certified_pair (j:=26417) (d:=63) p11166994211 p11166994337 (by decide +kernel))
private theorem p11167839493 : Nat.Prime 11167839493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (359, 1), (1489, 1), (1741, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p1489 (.cons p1741 .nil))))) (by decide +kernel)
private theorem p152441 : Nat.Prime 152441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p103 .nil)))) (by decide +kernel)
private theorem p914647 : Nat.Prime 914647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (152441, 1)]) (.cons p2 (.cons p3 (.cons p152441 .nil))) (by decide +kernel)
private theorem p11167839871 : Nat.Prime 11167839871 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (37, 1), (914647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p914647 .nil)))))) (by decide +kernel)
private theorem row26418 : Covered 26418 26419 :=
  one (certified_pair (j:=26418) (d:=189) p11167839493 p11167839871 (by decide +kernel))
private theorem p22343 : Nat.Prime 22343 :=
  certified_prime (a:=5) (f:=[(2, 1), (11171, 1)]) (.cons p2 (.cons p11171 .nil)) (by decide +kernel)
private theorem p11168684783 : Nat.Prime 11168684783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (109, 1), (2293, 1), (22343, 1)]) (.cons p2 (.cons p109 (.cons p2293 (.cons p22343 .nil)))) (by decide +kernel)
private theorem p9631 : Nat.Prime 9631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p11168685461 : Nat.Prime 11168685461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (2521, 1), (9631, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p2521 (.cons p9631 .nil))))) (by decide +kernel)
private theorem row26419 : Covered 26419 26420 :=
  one (certified_pair (j:=26419) (d:=339) p11168684783 p11168685461 (by decide +kernel))
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11169529901 : Nat.Prime 11169529901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (4447, 1), (25117, 1)]) (.cons p2 (.cons p5 (.cons p4447 (.cons p25117 .nil)))) (by decide +kernel)
private theorem p17987 : Nat.Prime 17987 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 2)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p310489 : Nat.Prime 310489 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (17, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p761 .nil)))) (by decide +kernel)
private theorem p11169531287 : Nat.Prime 11169531287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17987, 1), (310489, 1)]) (.cons p2 (.cons p17987 (.cons p310489 .nil))) (by decide +kernel)
private theorem row26420 : Covered 26420 26421 :=
  one (certified_pair (j:=26420) (d:=693) p11169529901 p11169531287 (by decide +kernel))
private theorem p7297 : Nat.Prime 7297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p992393 : Nat.Prime 992393 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (7297, 1)]) (.cons p2 (.cons p17 (.cons p7297 .nil))) (by decide +kernel)
private theorem p11170375609 : Nat.Prime 11170375609 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (67, 1), (992393, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p992393 .nil))))) (by decide +kernel)
private theorem p17929 : Nat.Prime 17929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p34613 : Nat.Prime 34613 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (509, 1)]) (.cons p2 (.cons p17 (.cons p509 .nil))) (by decide +kernel)
private theorem p11170376587 : Nat.Prime 11170376587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (17929, 1), (34613, 1)]) (.cons p2 (.cons p3 (.cons p17929 (.cons p34613 .nil)))) (by decide +kernel)
private theorem row26421 : Covered 26421 26422 :=
  one (certified_pair (j:=26421) (d:=489) p11170375609 p11170376587 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p28498013 : Nat.Prime 28498013 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (157, 1), (1973, 1)]) (.cons p2 (.cons p23 (.cons p157 (.cons p1973 .nil)))) (by decide +kernel)
private theorem p11171221097 : Nat.Prime 11171221097 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 2), (28498013, 1)]) (.cons p2 (.cons p7 (.cons p28498013 .nil))) (by decide +kernel)
private theorem p65837 : Nat.Prime 65837 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (151, 1)]) (.cons p2 (.cons p109 (.cons p151 .nil))) (by decide +kernel)
private theorem p1117122217 : Nat.Prime 1117122217 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (101, 1), (65837, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p65837 .nil))))) (by decide +kernel)
private theorem p11171222171 : Nat.Prime 11171222171 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (1117122217, 1)]) (.cons p2 (.cons p5 (.cons p1117122217 .nil))) (by decide +kernel)
private theorem row26422 : Covered 26422 26423 :=
  one (certified_pair (j:=26422) (d:=537) p11171221097 p11171222171 (by decide +kernel))
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p199601 : Nat.Prime 199601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (499, 1)]) (.cons p2 (.cons p5 (.cons p499 .nil))) (by decide +kernel)
private theorem p798004799 : Nat.Prime 798004799 :=
  certified_prime (a:=7) (f:=[(2, 1), (1999, 1), (199601, 1)]) (.cons p2 (.cons p1999 (.cons p199601 .nil))) (by decide +kernel)
private theorem p11172067187 : Nat.Prime 11172067187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (798004799, 1)]) (.cons p2 (.cons p7 (.cons p798004799 .nil))) (by decide +kernel)
private theorem p11172067217 : Nat.Prime 11172067217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (103, 1), (613, 1), (11059, 1)]) (.cons p2 (.cons p103 (.cons p613 (.cons p11059 .nil)))) (by decide +kernel)
private theorem row26423 : Covered 26423 26424 :=
  one (certified_pair (j:=26423) (d:=15) p11172067187 p11172067217 (by decide +kernel))
private theorem p372430423 : Nat.Prime 372430423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (271, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p271 (.cons p839 .nil)))))) (by decide +kernel)
private theorem p11172912691 : Nat.Prime 11172912691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (372430423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p372430423 .nil)))) (by decide +kernel)
private theorem p13567 : Nat.Prime 13567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p11172912913 : Nat.Prime 11172912913 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (19, 1), (43, 1), (13567, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p43 (.cons p13567 .nil)))))) (by decide +kernel)
private theorem row26424 : Covered 26424 26425 :=
  one (certified_pair (j:=26424) (d:=111) p11172912691 p11172912913 (by decide +kernel))
private theorem p1628353 : Nat.Prime 1628353 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (11, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p257 .nil)))) (by decide +kernel)
private theorem p11173758287 : Nat.Prime 11173758287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (47, 1), (73, 1), (1628353, 1)]) (.cons p2 (.cons p47 (.cons p73 (.cons p1628353 .nil)))) (by decide +kernel)
private theorem p64217 : Nat.Prime 64217 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (349, 1)]) (.cons p2 (.cons p23 (.cons p349 .nil))) (by decide +kernel)
private theorem p19265101 : Nat.Prime 19265101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (64217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p64217 .nil)))) (by decide +kernel)
private theorem p11173758581 : Nat.Prime 11173758581 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (29, 1), (19265101, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p19265101 .nil)))) (by decide +kernel)
private theorem row26425 : Covered 26425 26426 :=
  one (certified_pair (j:=26425) (d:=147) p11173758287 p11173758581 (by decide +kernel))
private theorem p48313 : Nat.Prime 48313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p107448113 : Nat.Prime 107448113 :=
  certified_prime (a:=3) (f:=[(2, 4), (139, 1), (48313, 1)]) (.cons p2 (.cons p139 (.cons p48313 .nil))) (by decide +kernel)
private theorem p11174603753 : Nat.Prime 11174603753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (107448113, 1)]) (.cons p2 (.cons p13 (.cons p107448113 .nil))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p117331 : Nat.Prime 117331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3911 .nil)))) (by decide +kernel)
private theorem p5587302221 : Nat.Prime 5587302221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (2381, 1), (117331, 1)]) (.cons p2 (.cons p5 (.cons p2381 (.cons p117331 .nil)))) (by decide +kernel)
private theorem p11174604443 : Nat.Prime 11174604443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5587302221, 1)]) (.cons p2 (.cons p5587302221 .nil)) (by decide +kernel)
private theorem row26426 : Covered 26426 26427 :=
  one (certified_pair (j:=26426) (d:=345) p11174603753 p11174604443 (by decide +kernel))
private theorem p11175449347 : Nat.Prime 11175449347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (31, 1), (47, 1), (97, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p47 (.cons p97 (.cons p191 .nil))))))) (by decide +kernel)
private theorem p7177 : Nat.Prime 7177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11175450241 : Nat.Prime 11175450241 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 7), (3, 1), (5, 1), (811, 1), (7177, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p811 (.cons p7177 .nil))))) (by decide +kernel)
private theorem row26427 : Covered 26427 26428 :=
  one (certified_pair (j:=26427) (d:=447) p11175449347 p11175450241 (by decide +kernel))
private theorem p90131413 : Nat.Prime 90131413 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (683, 1), (1571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p683 (.cons p1571 .nil))))) (by decide +kernel)
private theorem p11176295213 : Nat.Prime 11176295213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (90131413, 1)]) (.cons p2 (.cons p31 (.cons p90131413 .nil))) (by decide +kernel)
private theorem p12457 : Nat.Prime 12457 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p11176295831 : Nat.Prime 11176295831 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (1831, 1), (12457, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1831 (.cons p12457 .nil))))) (by decide +kernel)
private theorem row26428 : Covered 26428 26429 :=
  one (certified_pair (j:=26428) (d:=309) p11176295213 p11176295831 (by decide +kernel))
private theorem p48817 : Nat.Prime 48817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p279428509 : Nat.Prime 279428509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (53, 1), (48817, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p48817 .nil)))) (by decide +kernel)
private theorem p11177140361 : Nat.Prime 11177140361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (279428509, 1)]) (.cons p2 (.cons p5 (.cons p279428509 .nil))) (by decide +kernel)
private theorem p7983673 : Nat.Prime 7983673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (151, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p2203 .nil)))) (by decide +kernel)
private theorem p5588571101 : Nat.Prime 5588571101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (7983673, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7983673 .nil)))) (by decide +kernel)
private theorem p11177142203 : Nat.Prime 11177142203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5588571101, 1)]) (.cons p2 (.cons p5588571101 .nil)) (by decide +kernel)
private theorem row26429 : Covered 26429 26430 :=
  one (certified_pair (j:=26429) (d:=921) p11177140361 p11177142203 (by decide +kernel))
private theorem p140593 : Nat.Prime 140593 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (29, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p101 .nil)))) (by decide +kernel)
private theorem p11177987059 : Nat.Prime 11177987059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (631, 1), (140593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p631 (.cons p140593 .nil))))) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p840703 : Nat.Prime 840703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (2297, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p2297 .nil)))) (by decide +kernel)
private theorem p11177987089 : Nat.Prime 11177987089 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 1), (277, 1), (840703, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p840703 .nil)))) (by decide +kernel)
private theorem row26430 : Covered 26430 26431 :=
  one (certified_pair (j:=26430) (d:=15) p11177987059 p11177987089 (by decide +kernel))
private theorem p2091847 : Nat.Prime 2091847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (443, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p787 .nil)))) (by decide +kernel)
private theorem p8367389 : Nat.Prime 8367389 :=
  certified_prime (a:=2) (f:=[(2, 2), (2091847, 1)]) (.cons p2 (.cons p2091847 .nil)) (by decide +kernel)
private theorem p16734779 : Nat.Prime 16734779 :=
  certified_prime (a:=2) (f:=[(2, 1), (8367389, 1)]) (.cons p2 (.cons p8367389 .nil)) (by decide +kernel)
private theorem p11178832373 : Nat.Prime 11178832373 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (167, 1), (16734779, 1)]) (.cons p2 (.cons p167 (.cons p16734779 .nil))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p17972401 : Nat.Prime 17972401 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (17, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p881 .nil))))) (by decide +kernel)
private theorem p11178833423 : Nat.Prime 11178833423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (311, 1), (17972401, 1)]) (.cons p2 (.cons p311 (.cons p17972401 .nil))) (by decide +kernel)
private theorem row26431 : Covered 26431 26432 :=
  one (certified_pair (j:=26431) (d:=525) p11178832373 p11178833423 (by decide +kernel))
private theorem p17183 : Nat.Prime 17183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (71, 1)]) (.cons p2 (.cons p11 (.cons p71 .nil))) (by decide +kernel)
private theorem p1787033 : Nat.Prime 1787033 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (17183, 1)]) (.cons p2 (.cons p13 (.cons p17183 .nil))) (by decide +kernel)
private theorem p1397459807 : Nat.Prime 1397459807 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (23, 1), (1787033, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p1787033 .nil)))) (by decide +kernel)
private theorem p11179678457 : Nat.Prime 11179678457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1397459807, 1)]) (.cons p2 (.cons p1397459807 .nil)) (by decide +kernel)
private theorem p69439 : Nat.Prime 69439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p163 .nil)))) (by decide +kernel)
private theorem p223593581 : Nat.Prime 223593581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (23, 1), (69439, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p69439 .nil))))) (by decide +kernel)
private theorem p11179679051 : Nat.Prime 11179679051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (223593581, 1)]) (.cons p2 (.cons p5 (.cons p223593581 .nil))) (by decide +kernel)
private theorem row26432 : Covered 26432 26433 :=
  one (certified_pair (j:=26432) (d:=297) p11179678457 p11179679051 (by decide +kernel))
private theorem p93171037 : Nat.Prime 93171037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (881, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p881 (.cons p1259 .nil))))) (by decide +kernel)
private theorem p11180524441 : Nat.Prime 11180524441 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (93171037, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p93171037 .nil)))) (by decide +kernel)
private theorem p1056361 : Nat.Prime 1056361 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (8803, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8803 .nil)))) (by decide +kernel)
private theorem p621140269 : Nat.Prime 621140269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (1056361, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1056361 .nil)))) (by decide +kernel)
private theorem p11180524843 : Nat.Prime 11180524843 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 2), (621140269, 1)]) (.cons p2 (.cons p3 (.cons p621140269 .nil))) (by decide +kernel)
private theorem row26433 : Covered 26433 26434 :=
  one (certified_pair (j:=26433) (d:=201) p11180524441 p11180524843 (by decide +kernel))
private theorem p115553 : Nat.Prime 115553 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (157, 1)]) (.cons p2 (.cons p23 (.cons p157 .nil))) (by decide +kernel)
private theorem p11181370493 : Nat.Prime 11181370493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (1423, 1), (115553, 1)]) (.cons p2 (.cons p17 (.cons p1423 (.cons p115553 .nil)))) (by decide +kernel)
private theorem p18617 : Nat.Prime 18617 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (179, 1)]) (.cons p2 (.cons p13 (.cons p179 .nil))) (by decide +kernel)
private theorem p26622311 : Nat.Prime 26622311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (18617, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p18617 .nil))))) (by decide +kernel)
private theorem p1118137063 : Nat.Prime 1118137063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (26622311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p26622311 .nil)))) (by decide +kernel)
private theorem p11181370631 : Nat.Prime 11181370631 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1118137063, 1)]) (.cons p2 (.cons p5 (.cons p1118137063 .nil))) (by decide +kernel)
private theorem row26434 : Covered 26434 26435 :=
  one (certified_pair (j:=26434) (d:=69) p11181370493 p11181370631 (by decide +kernel))
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p54251 : Nat.Prime 54251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11182216121 : Nat.Prime 11182216121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (5153, 1), (54251, 1)]) (.cons p2 (.cons p5 (.cons p5153 (.cons p54251 .nil)))) (by decide +kernel)
private theorem p14407 : Nat.Prime 14407 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (7, 4)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p144071 : Nat.Prime 144071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (14407, 1)]) (.cons p2 (.cons p5 (.cons p14407 .nil))) (by decide +kernel)
private theorem p5186557 : Nat.Prime 5186557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (144071, 1)]) (.cons p2 (.cons p3 (.cons p144071 .nil))) (by decide +kernel)
private theorem p798729779 : Nat.Prime 798729779 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (5186557, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p5186557 .nil)))) (by decide +kernel)
private theorem p11182216907 : Nat.Prime 11182216907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (798729779, 1)]) (.cons p2 (.cons p7 (.cons p798729779 .nil))) (by decide +kernel)
private theorem row26435 : Covered 26435 26436 :=
  one (certified_pair (j:=26435) (d:=393) p11182216121 p11182216907 (by decide +kernel))
private theorem p30241 : Nat.Prime 30241 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p11183061319 : Nat.Prime 11183061319 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (431, 1), (30241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p431 (.cons p30241 .nil)))))) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p13591 : Nat.Prime 13591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p81547 : Nat.Prime 81547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13591, 1)]) (.cons p2 (.cons p3 (.cons p13591 .nil))) (by decide +kernel)
private theorem p326189 : Nat.Prime 326189 :=
  certified_prime (a:=2) (f:=[(2, 2), (81547, 1)]) (.cons p2 (.cons p81547 .nil)) (by decide +kernel)
private theorem p11183063677 : Nat.Prime 11183063677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (2857, 1), (326189, 1)]) (.cons p2 (.cons p3 (.cons p2857 (.cons p326189 .nil)))) (by decide +kernel)
private theorem row26436 : Covered 26436 26437 :=
  one (certified_pair (j:=26436) (d:=1179) p11183061319 p11183063677 (by decide +kernel))
private theorem p5527 : Nat.Prime 5527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p6886643 : Nat.Prime 6886643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (89, 1), (5527, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p5527 .nil)))) (by decide +kernel)
private theorem p96413003 : Nat.Prime 96413003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (6886643, 1)]) (.cons p2 (.cons p7 (.cons p6886643 .nil))) (by decide +kernel)
private theorem p11183908349 : Nat.Prime 11183908349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (96413003, 1)]) (.cons p2 (.cons p29 (.cons p96413003 .nil))) (by decide +kernel)
private theorem p53419 : Nat.Prime 53419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p307 .nil)))) (by decide +kernel)
private theorem p104681 : Nat.Prime 104681 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (2617, 1)]) (.cons p2 (.cons p5 (.cons p2617 .nil))) (by decide +kernel)
private theorem p11183908679 : Nat.Prime 11183908679 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (53419, 1), (104681, 1)]) (.cons p2 (.cons p53419 (.cons p104681 .nil))) (by decide +kernel)
private theorem row26437 : Covered 26437 26438 :=
  one (certified_pair (j:=26437) (d:=165) p11183908349 p11183908679 (by decide +kernel))
private theorem p24314683 : Nat.Prime 24314683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (191, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p191 (.cons p433 .nil))))) (by decide +kernel)
private theorem p11184754181 : Nat.Prime 11184754181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (24314683, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p24314683 .nil)))) (by decide +kernel)
private theorem p38971 : Nat.Prime 38971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p433 .nil)))) (by decide +kernel)
private theorem p143501 : Nat.Prime 143501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11184754943 : Nat.Prime 11184754943 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (38971, 1), (143501, 1)]) (.cons p2 (.cons p38971 (.cons p143501 .nil))) (by decide +kernel)
private theorem row26438 : Covered 26438 26439 :=
  one (certified_pair (j:=26438) (d:=381) p11184754181 p11184754943 (by decide +kernel))
private theorem p18793 : Nat.Prime 18793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1879301 : Nat.Prime 1879301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (18793, 1)]) (.cons p2 (.cons p5 (.cons p18793 .nil))) (by decide +kernel)
private theorem p11185599553 : Nat.Prime 11185599553 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 6), (3, 1), (31, 1), (1879301, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1879301 .nil)))) (by decide +kernel)
private theorem p4657 : Nat.Prime 4657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p11185601731 : Nat.Prime 11185601731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (59, 2), (4657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p59 (.cons p4657 .nil)))))) (by decide +kernel)
private theorem row26439 : Covered 26439 26440 :=
  one (certified_pair (j:=26439) (d:=1089) p11185599553 p11185601731 (by decide +kernel))
private theorem p2796611569 : Nat.Prime 2796611569 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (53, 1), (499, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p499 (.cons p2203 .nil))))) (by decide +kernel)
private theorem p11186446277 : Nat.Prime 11186446277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2796611569, 1)]) (.cons p2 (.cons p2796611569 .nil)) (by decide +kernel)
private theorem p26423 : Nat.Prime 26423 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1201, 1)]) (.cons p2 (.cons p11 (.cons p1201 .nil))) (by decide +kernel)
private theorem p1902457 : Nat.Prime 1902457 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (26423, 1)]) (.cons p2 (.cons p3 (.cons p26423 .nil))) (by decide +kernel)
private theorem p159806389 : Nat.Prime 159806389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1902457, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1902457 .nil)))) (by decide +kernel)
private theorem p11186447231 : Nat.Prime 11186447231 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (159806389, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p159806389 .nil)))) (by decide +kernel)
private theorem row26440 : Covered 26440 26441 :=
  one (certified_pair (j:=26440) (d:=477) p11186446277 p11186447231 (by decide +kernel))
private theorem p1054609 : Nat.Prime 1054609 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (127, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p173 .nil)))) (by decide +kernel)
private theorem p82259503 : Nat.Prime 82259503 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (1054609, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1054609 .nil)))) (by decide +kernel)
private theorem p11187292409 : Nat.Prime 11187292409 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (82259503, 1)]) (.cons p2 (.cons p17 (.cons p82259503 .nil))) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p362941 : Nat.Prime 362941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p263 .nil))))) (by decide +kernel)
private theorem p5593646693 : Nat.Prime 5593646693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3853, 1), (362941, 1)]) (.cons p2 (.cons p3853 (.cons p362941 .nil))) (by decide +kernel)
private theorem p11187293387 : Nat.Prime 11187293387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5593646693, 1)]) (.cons p2 (.cons p5593646693 .nil)) (by decide +kernel)
private theorem row26441 : Covered 26441 26442 :=
  one (certified_pair (j:=26441) (d:=489) p11187292409 p11187293387 (by decide +kernel))
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p34679 : Nat.Prime 34679 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2477, 1)]) (.cons p2 (.cons p7 (.cons p2477 .nil))) (by decide +kernel)
private theorem p11188138981 : Nat.Prime 11188138981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (283, 1), (34679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p283 (.cons p34679 .nil)))))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p530797 : Nat.Prime 530797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (71, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p89 .nil))))) (by decide +kernel)
private theorem p11188139167 : Nat.Prime 11188139167 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (1171, 1), (530797, 1)]) (.cons p2 (.cons p3 (.cons p1171 (.cons p530797 .nil)))) (by decide +kernel)
private theorem row26442 : Covered 26442 26443 :=
  one (certified_pair (j:=26442) (d:=93) p11188138981 p11188139167 (by decide +kernel))
private theorem p424243 : Nat.Prime 424243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p11188984883 : Nat.Prime 11188984883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13187, 1), (424243, 1)]) (.cons p2 (.cons p13187 (.cons p424243 .nil))) (by decide +kernel)
private theorem p58741 : Nat.Prime 58741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p89 .nil))))) (by decide +kernel)
private theorem p11188985681 : Nat.Prime 11188985681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (2381, 1), (58741, 1)]) (.cons p2 (.cons p5 (.cons p2381 (.cons p58741 .nil)))) (by decide +kernel)
private theorem row26443 : Covered 26443 26444 :=
  one (certified_pair (j:=26443) (d:=399) p11188984883 p11188985681 (by decide +kernel))
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p33311 : Nat.Prime 33311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (3331, 1)]) (.cons p2 (.cons p5 (.cons p3331 .nil))) (by decide +kernel)
private theorem p5594915561 : Nat.Prime 5594915561 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 3), (5, 1), (13, 1), (17, 1), (19, 1), (33311, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p19 (.cons p33311 .nil)))))) (by decide +kernel)
private theorem p11189831123 : Nat.Prime 11189831123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5594915561, 1)]) (.cons p2 (.cons p5594915561 .nil)) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p11189831921 : Nat.Prime 11189831921 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (31, 1), (2017, 1), (2237, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p2017 (.cons p2237 .nil))))) (by decide +kernel)
private theorem row26444 : Covered 26444 26445 :=
  one (certified_pair (j:=26444) (d:=399) p11189831123 p11189831921 (by decide +kernel))
private theorem p8093 : Nat.Prime 8093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p16218373 : Nat.Prime 16218373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (167, 1), (8093, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p8093 .nil)))) (by decide +kernel)
private theorem p11190677371 : Nat.Prime 11190677371 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (16218373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p16218373 .nil))))) (by decide +kernel)
private theorem p6911 : Nat.Prime 6911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p691 .nil))) (by decide +kernel)
private theorem p11190678217 : Nat.Prime 11190678217 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (53, 1), (67, 1), (6911, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 (.cons p67 (.cons p6911 .nil)))))) (by decide +kernel)
private theorem row26445 : Covered 26445 26446 :=
  one (certified_pair (j:=26445) (d:=423) p11190677371 p11190678217 (by decide +kernel))
private theorem p2059537 : Nat.Prime 2059537 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (107, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p401 .nil)))) (by decide +kernel)
private theorem p11191524059 : Nat.Prime 11191524059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (19, 1), (2059537, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p2059537 .nil))))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p227989 : Nat.Prime 227989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (2111, 1)]) (.cons p2 (.cons p3 (.cons p2111 .nil))) (by decide +kernel)
private theorem p107610809 : Nat.Prime 107610809 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (227989, 1)]) (.cons p2 (.cons p59 (.cons p227989 .nil))) (by decide +kernel)
private theorem p11191524137 : Nat.Prime 11191524137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (107610809, 1)]) (.cons p2 (.cons p13 (.cons p107610809 .nil))) (by decide +kernel)
private theorem row26446 : Covered 26446 26447 :=
  one (certified_pair (j:=26446) (d:=39) p11191524059 p11191524137 (by decide +kernel))
private theorem p11192370401 : Nat.Prime 11192370401 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 5), (5, 2), (23, 2), (53, 1), (499, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p53 (.cons p499 .nil))))) (by decide +kernel)
private theorem p24481 : Nat.Prime 24481 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p228593 : Nat.Prime 228593 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p157 .nil)))) (by decide +kernel)
private theorem p11192370467 : Nat.Prime 11192370467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (24481, 1), (228593, 1)]) (.cons p2 (.cons p24481 (.cons p228593 .nil))) (by decide +kernel)
private theorem row26447 : Covered 26447 26448 :=
  one (certified_pair (j:=26447) (d:=33) p11192370401 p11192370467 (by decide +kernel))
private theorem p7402921 : Nat.Prime 7402921 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (1259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1259 .nil))))) (by decide +kernel)
private theorem p11193216553 : Nat.Prime 11193216553 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (7, 1), (7402921, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7402921 .nil)))) (by decide +kernel)
private theorem p84509 : Nat.Prime 84509 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (571, 1)]) (.cons p2 (.cons p37 (.cons p571 .nil))) (by decide +kernel)
private theorem p11193217051 : Nat.Prime 11193217051 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (5, 2), (883, 1), (84509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p883 (.cons p84509 .nil))))) (by decide +kernel)
private theorem row26448 : Covered 26448 26449 :=
  one (certified_pair (j:=26448) (d:=249) p11193216553 p11193217051 (by decide +kernel))
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p46641929 : Nat.Prime 46641929 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (43, 1), (3307, 1)]) (.cons p2 (.cons p41 (.cons p43 (.cons p3307 .nil)))) (by decide +kernel)
private theorem p559703149 : Nat.Prime 559703149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (46641929, 1)]) (.cons p2 (.cons p3 (.cons p46641929 .nil))) (by decide +kernel)
private theorem p5597031491 : Nat.Prime 5597031491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (559703149, 1)]) (.cons p2 (.cons p5 (.cons p559703149 .nil))) (by decide +kernel)
private theorem p11194062983 : Nat.Prime 11194062983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5597031491, 1)]) (.cons p2 (.cons p5597031491 .nil)) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p47513 : Nat.Prime 47513 :=
  certified_prime (a:=3) (f:=[(2, 3), (5939, 1)]) (.cons p2 (.cons p5939 .nil)) (by decide +kernel)
private theorem p18054941 : Nat.Prime 18054941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (47513, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47513 .nil)))) (by decide +kernel)
private theorem p11194063421 : Nat.Prime 11194063421 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (31, 1), (18054941, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p18054941 .nil)))) (by decide +kernel)
private theorem row26449 : Covered 26449 26450 :=
  one (certified_pair (j:=26449) (d:=219) p11194062983 p11194063421 (by decide +kernel))
private theorem p9043 : Nat.Prime 9043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 .nil)))) (by decide +kernel)
private theorem p42086123 : Nat.Prime 42086123 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (179, 1), (9043, 1)]) (.cons p2 (.cons p13 (.cons p179 (.cons p9043 .nil)))) (by decide +kernel)
private theorem p11194908719 : Nat.Prime 11194908719 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (42086123, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p42086123 .nil)))) (by decide +kernel)
private theorem p177889 : Nat.Prime 177889 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p11194910549 : Nat.Prime 11194910549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (15733, 1), (177889, 1)]) (.cons p2 (.cons p15733 (.cons p177889 .nil))) (by decide +kernel)
private theorem row26450 : Covered 26450 26451 :=
  one (certified_pair (j:=26450) (d:=915) p11194908719 p11194910549 (by decide +kernel))
private theorem p16660351 : Nat.Prime 16660351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (7, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p11195755873 : Nat.Prime 11195755873 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (16660351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p16660351 .nil)))) (by decide +kernel)
private theorem p104953 : Nat.Prime 104953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4373, 1)]) (.cons p2 (.cons p3 (.cons p4373 .nil))) (by decide +kernel)
private theorem p11195756323 : Nat.Prime 11195756323 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (773, 1), (104953, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p773 (.cons p104953 .nil))))) (by decide +kernel)
private theorem row26451 : Covered 26451 26452 :=
  one (certified_pair (j:=26451) (d:=225) p11195755873 p11195756323 (by decide +kernel))
private theorem p11196601151 : Nat.Prime 11196601151 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 2), (7, 1), (67, 1), (367, 1), (1301, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p367 (.cons p1301 .nil)))))) (by decide +kernel)
private theorem p15881 : Nat.Prime 15881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p397 .nil))) (by decide +kernel)
private theorem p95287 : Nat.Prime 95287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (15881, 1)]) (.cons p2 (.cons p3 (.cons p15881 .nil))) (by decide +kernel)
private theorem p29157823 : Nat.Prime 29157823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (95287, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p95287 .nil)))) (by decide +kernel)
private theorem p2799151009 : Nat.Prime 2799151009 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (29157823, 1)]) (.cons p2 (.cons p3 (.cons p29157823 .nil))) (by decide +kernel)
private theorem p11196604037 : Nat.Prime 11196604037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2799151009, 1)]) (.cons p2 (.cons p2799151009 .nil)) (by decide +kernel)
private theorem row26452 : Covered 26452 26453 :=
  one (certified_pair (j:=26452) (d:=1443) p11196601151 p11196604037 (by decide +kernel))
private theorem p42071 : Nat.Prime 42071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p601 .nil)))) (by decide +kernel)
private theorem p11197449077 : Nat.Prime 11197449077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (263, 1), (42071, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p263 (.cons p42071 .nil))))) (by decide +kernel)
private theorem p35461 : Nat.Prime 35461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p94893637 : Nat.Prime 94893637 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (223, 1), (35461, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p35461 .nil)))) (by decide +kernel)
private theorem p11197449167 : Nat.Prime 11197449167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 1), (94893637, 1)]) (.cons p2 (.cons p59 (.cons p94893637 .nil))) (by decide +kernel)
private theorem row26453 : Covered 26453 26454 :=
  one (certified_pair (j:=26453) (d:=45) p11197449077 p11197449167 (by decide +kernel))
private theorem p28477 : Nat.Prime 28477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 .nil)))) (by decide +kernel)
private theorem p11198295481 : Nat.Prime 11198295481 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (113, 1), (28477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p113 (.cons p28477 .nil)))))) (by decide +kernel)
private theorem p26249 : Nat.Prime 26249 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p193 .nil))) (by decide +kernel)
private theorem p11198295883 : Nat.Prime 11198295883 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (137, 1), (173, 1), (26249, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p173 (.cons p26249 .nil))))) (by decide +kernel)
private theorem row26454 : Covered 26454 26455 :=
  one (certified_pair (j:=26454) (d:=201) p11198295481 p11198295883 (by decide +kernel))
private theorem p728921 : Nat.Prime 728921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (18223, 1)]) (.cons p2 (.cons p5 (.cons p18223 .nil))) (by decide +kernel)
private theorem p5599571123 : Nat.Prime 5599571123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (167, 1), (728921, 1)]) (.cons p2 (.cons p23 (.cons p167 (.cons p728921 .nil)))) (by decide +kernel)
private theorem p11199142247 : Nat.Prime 11199142247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5599571123, 1)]) (.cons p2 (.cons p5599571123 .nil)) (by decide +kernel)
private theorem p75011 : Nat.Prime 75011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (577, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p577 .nil)))) (by decide +kernel)
private theorem p11199142301 : Nat.Prime 11199142301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (1493, 1), (75011, 1)]) (.cons p2 (.cons p5 (.cons p1493 (.cons p75011 .nil)))) (by decide +kernel)
private theorem row26455 : Covered 26455 26456 :=
  one (certified_pair (j:=26455) (d:=27) p11199142247 p11199142301 (by decide +kernel))
private theorem p12343 : Nat.Prime 12343 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p11199988829 : Nat.Prime 11199988829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (1409, 1), (12343, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p1409 (.cons p12343 .nil))))) (by decide +kernel)
private theorem p4057967 : Nat.Prime 4057967 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (139, 1), (1327, 1)]) (.cons p2 (.cons p11 (.cons p139 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p243478021 : Nat.Prime 243478021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (4057967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4057967 .nil)))) (by decide +kernel)
private theorem p11199988967 : Nat.Prime 11199988967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (243478021, 1)]) (.cons p2 (.cons p23 (.cons p243478021 .nil))) (by decide +kernel)
private theorem row26456 : Covered 26456 26457 :=
  one (certified_pair (j:=26456) (d:=69) p11199988829 p11199988967 (by decide +kernel))
private theorem p39439 : Nat.Prime 39439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p12699359 : Nat.Prime 12699359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (39439, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p39439 .nil)))) (by decide +kernel)
private theorem p11200834639 : Nat.Prime 11200834639 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (12699359, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12699359 .nil)))) (by decide +kernel)
private theorem p22751 : Nat.Prime 22751 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p45503 : Nat.Prime 45503 :=
  certified_prime (a:=5) (f:=[(2, 1), (22751, 1)]) (.cons p2 (.cons p22751 .nil)) (by decide +kernel)
private theorem p11200836469 : Nat.Prime 11200836469 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (73, 1), (281, 1), (45503, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p281 (.cons p45503 .nil))))) (by decide +kernel)
private theorem row26457 : Covered 26457 26458 :=
  one (certified_pair (j:=26457) (d:=915) p11200834639 p11200836469 (by decide +kernel))
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p31183 : Nat.Prime 31183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5197, 1)]) (.cons p2 (.cons p3 (.cons p5197 .nil))) (by decide +kernel)
private theorem p11201681993 : Nat.Prime 11201681993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (83, 1), (541, 1), (31183, 1)]) (.cons p2 (.cons p83 (.cons p541 (.cons p31183 .nil)))) (by decide +kernel)
private theorem p23929 : Nat.Prime 23929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p997 .nil))) (by decide +kernel)
private theorem p287149 : Nat.Prime 287149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (23929, 1)]) (.cons p2 (.cons p3 (.cons p23929 .nil))) (by decide +kernel)
private theorem p11201682491 : Nat.Prime 11201682491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (83, 1), (287149, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p83 (.cons p287149 .nil))))) (by decide +kernel)
private theorem row26458 : Covered 26458 26459 :=
  one (certified_pair (j:=26458) (d:=249) p11201681993 p11201682491 (by decide +kernel))
private theorem p160036117 : Nat.Prime 160036117 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (23, 1), (101, 1), (5741, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p101 (.cons p5741 .nil))))) (by decide +kernel)
private theorem p11202528191 : Nat.Prime 11202528191 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (160036117, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p160036117 .nil)))) (by decide +kernel)
private theorem p416389 : Nat.Prime 416389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (4957, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4957 .nil)))) (by decide +kernel)
private theorem p147401707 : Nat.Prime 147401707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (416389, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p416389 .nil)))) (by decide +kernel)
private theorem p11202529733 : Nat.Prime 11202529733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (147401707, 1)]) (.cons p2 (.cons p19 (.cons p147401707 .nil))) (by decide +kernel)
private theorem row26459 : Covered 26459 26460 :=
  one (certified_pair (j:=26459) (d:=771) p11202528191 p11202529733 (by decide +kernel))
private theorem p8969 : Nat.Prime 8969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p29741 : Nat.Prime 29741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1487, 1)]) (.cons p2 (.cons p5 (.cons p1487 .nil))) (by decide +kernel)
private theorem p11203375219 : Nat.Prime 11203375219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (8969, 1), (29741, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8969 (.cons p29741 .nil))))) (by decide +kernel)
private theorem p233403671 : Nat.Prime 233403671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (227, 1), (229, 1), (449, 1)]) (.cons p2 (.cons p5 (.cons p227 (.cons p229 (.cons p449 .nil))))) (by decide +kernel)
private theorem p11203376209 : Nat.Prime 11203376209 :=
  certified_prime_with_fuel (fuel:=34) (a:=31) (f:=[(2, 4), (3, 1), (233403671, 1)]) (.cons p2 (.cons p3 (.cons p233403671 .nil))) (by decide +kernel)
private theorem row26460 : Covered 26460 26461 :=
  one (certified_pair (j:=26460) (d:=495) p11203375219 p11203376209 (by decide +kernel))
private theorem p72221 : Nat.Prime 72221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p157 .nil)))) (by decide +kernel)
private theorem p77569 : Nat.Prime 77569 :=
  certified_prime (a:=13) (f:=[(2, 8), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p11204221499 : Nat.Prime 11204221499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (72221, 1), (77569, 1)]) (.cons p2 (.cons p72221 (.cons p77569 .nil))) (by decide +kernel)
private theorem p318809 : Nat.Prime 318809 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (5693, 1)]) (.cons p2 (.cons p7 (.cons p5693 .nil))) (by decide +kernel)
private theorem p11204223497 : Nat.Prime 11204223497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (191, 1), (318809, 1)]) (.cons p2 (.cons p23 (.cons p191 (.cons p318809 .nil)))) (by decide +kernel)
private theorem row26461 : Covered 26461 26462 :=
  one (certified_pair (j:=26461) (d:=999) p11204221499 p11204223497 (by decide +kernel))
private theorem p12101 : Nat.Prime 12101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p24203 : Nat.Prime 24203 :=
  certified_prime (a:=2) (f:=[(2, 1), (12101, 1)]) (.cons p2 (.cons p12101 .nil)) (by decide +kernel)
private theorem p231481 : Nat.Prime 231481 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p643 .nil)))) (by decide +kernel)
private theorem p11205069287 : Nat.Prime 11205069287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (24203, 1), (231481, 1)]) (.cons p2 (.cons p24203 (.cons p231481 .nil))) (by decide +kernel)
private theorem p13619 : Nat.Prime 13619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p11 (.cons p619 .nil))) (by decide +kernel)
private theorem p27239 : Nat.Prime 27239 :=
  certified_prime (a:=7) (f:=[(2, 1), (13619, 1)]) (.cons p2 (.cons p13619 .nil)) (by decide +kernel)
private theorem p326869 : Nat.Prime 326869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (27239, 1)]) (.cons p2 (.cons p3 (.cons p27239 .nil))) (by decide +kernel)
private theorem p560253467 : Nat.Prime 560253467 :=
  certified_prime (a:=2) (f:=[(2, 1), (857, 1), (326869, 1)]) (.cons p2 (.cons p857 (.cons p326869 .nil))) (by decide +kernel)
private theorem p11205069341 : Nat.Prime 11205069341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (560253467, 1)]) (.cons p2 (.cons p5 (.cons p560253467 .nil))) (by decide +kernel)
private theorem row26462 : Covered 26462 26463 :=
  one (certified_pair (j:=26462) (d:=27) p11205069287 p11205069341 (by decide +kernel))
private theorem p8999 : Nat.Prime 8999 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (409, 1)]) (.cons p2 (.cons p11 (.cons p409 .nil))) (by decide +kernel)
private theorem p11205914761 : Nat.Prime 11205914761 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 3), (5, 1), (1153, 1), (8999, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1153 (.cons p8999 .nil))))) (by decide +kernel)
private theorem p6204827 : Nat.Prime 6204827 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (191, 1), (439, 1)]) (.cons p2 (.cons p37 (.cons p191 (.cons p439 .nil)))) (by decide +kernel)
private theorem p11205917563 : Nat.Prime 11205917563 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (6204827, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p6204827 .nil))))) (by decide +kernel)
private theorem row26463 : Covered 26463 26464 :=
  one (certified_pair (j:=26463) (d:=1401) p11205914761 p11205917563 (by decide +kernel))
private theorem p1734793 : Nat.Prime 1734793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (41, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p11206762781 : Nat.Prime 11206762781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (19, 1), (1734793, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p1734793 .nil))))) (by decide +kernel)
private theorem p187379 : Nat.Prime 187379 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (4931, 1)]) (.cons p2 (.cons p19 (.cons p4931 .nil))) (by decide +kernel)
private theorem p200120773 : Nat.Prime 200120773 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (89, 1), (187379, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p187379 .nil)))) (by decide +kernel)
private theorem p800483093 : Nat.Prime 800483093 :=
  certified_prime (a:=2) (f:=[(2, 2), (200120773, 1)]) (.cons p2 (.cons p200120773 .nil)) (by decide +kernel)
private theorem p11206763303 : Nat.Prime 11206763303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (800483093, 1)]) (.cons p2 (.cons p7 (.cons p800483093 .nil))) (by decide +kernel)
private theorem row26464 : Covered 26464 26465 :=
  one (certified_pair (j:=26464) (d:=261) p11206762781 p11206763303 (by decide +kernel))
private theorem p81517 : Nat.Prime 81517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6793, 1)]) (.cons p2 (.cons p3 (.cons p6793 .nil))) (by decide +kernel)
private theorem p11207609297 : Nat.Prime 11207609297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (13, 1), (661, 1), (81517, 1)]) (.cons p2 (.cons p13 (.cons p661 (.cons p81517 .nil)))) (by decide +kernel)
private theorem p7103 : Nat.Prime 7103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p22541 : Nat.Prime 22541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11207610611 : Nat.Prime 11207610611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (7103, 1), (22541, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7103 (.cons p22541 .nil))))) (by decide +kernel)
private theorem row26465 : Covered 26465 26466 :=
  one (certified_pair (j:=26465) (d:=657) p11207609297 p11207610611 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p196681 : Nat.Prime 196681 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p149 .nil))))) (by decide +kernel)
private theorem p11208456829 : Nat.Prime 11208456829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (1583, 1), (196681, 1)]) (.cons p2 (.cons p3 (.cons p1583 (.cons p196681 .nil)))) (by decide +kernel)
private theorem p11208456967 : Nat.Prime 11208456967 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (2389, 1), (6571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p2389 (.cons p6571 .nil)))))) (by decide +kernel)
private theorem row26466 : Covered 26466 26467 :=
  one (certified_pair (j:=26466) (d:=69) p11208456829 p11208456967 (by decide +kernel))
private theorem p29209 : Nat.Prime 29209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p1217 .nil))) (by decide +kernel)
private theorem p292091 : Nat.Prime 292091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29209, 1)]) (.cons p2 (.cons p5 (.cons p29209 .nil))) (by decide +kernel)
private theorem p584183 : Nat.Prime 584183 :=
  certified_prime (a:=5) (f:=[(2, 1), (292091, 1)]) (.cons p2 (.cons p292091 .nil)) (by decide +kernel)
private theorem p136698823 : Nat.Prime 136698823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (584183, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p584183 .nil)))) (by decide +kernel)
private theorem p11209303487 : Nat.Prime 11209303487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (136698823, 1)]) (.cons p2 (.cons p41 (.cons p136698823 .nil))) (by decide +kernel)
private theorem p39133 : Nat.Prime 39133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (1087, 1)]) (.cons p2 (.cons p3 (.cons p1087 .nil))) (by decide +kernel)
private theorem p234799 : Nat.Prime 234799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (39133, 1)]) (.cons p2 (.cons p3 (.cons p39133 .nil))) (by decide +kernel)
private theorem p11209304261 : Nat.Prime 11209304261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (31, 1), (234799, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p234799 .nil)))))) (by decide +kernel)
private theorem row26467 : Covered 26467 26468 :=
  one (certified_pair (j:=26467) (d:=387) p11209303487 p11209304261 (by decide +kernel))
private theorem p3340331 : Nat.Prime 3340331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (17, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p401 .nil))))) (by decide +kernel)
private theorem p11210150837 : Nat.Prime 11210150837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (839, 1), (3340331, 1)]) (.cons p2 (.cons p839 (.cons p3340331 .nil))) (by decide +kernel)
private theorem p271853 : Nat.Prime 271853 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (19, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p73 .nil)))) (by decide +kernel)
private theorem p543707 : Nat.Prime 543707 :=
  certified_prime (a:=2) (f:=[(2, 1), (271853, 1)]) (.cons p2 (.cons p271853 .nil)) (by decide +kernel)
private theorem p11210150927 : Nat.Prime 11210150927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 2), (61, 1), (543707, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p543707 .nil)))) (by decide +kernel)
private theorem row26468 : Covered 26468 26469 :=
  one (certified_pair (j:=26468) (d:=45) p11210150837 p11210150927 (by decide +kernel))
private theorem p9938827 : Nat.Prime 9938827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (571, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p571 (.cons p967 .nil)))) (by decide +kernel)
private theorem p11210996857 : Nat.Prime 11210996857 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (9938827, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p9938827 .nil)))) (by decide +kernel)
private theorem p280303 : Nat.Prime 280303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p137 .nil))))) (by decide +kernel)
private theorem p56621207 : Nat.Prime 56621207 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (280303, 1)]) (.cons p2 (.cons p101 (.cons p280303 .nil))) (by decide +kernel)
private theorem p11210998987 : Nat.Prime 11210998987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (56621207, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p56621207 .nil)))) (by decide +kernel)
private theorem row26469 : Covered 26469 26470 :=
  one (certified_pair (j:=26469) (d:=1065) p11210996857 p11210998987 (by decide +kernel))
private theorem p11211844961 : Nat.Prime 11211844961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (23, 1), (1151, 1), (2647, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1151 (.cons p2647 .nil))))) (by decide +kernel)
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p130370291 : Nat.Prime 130370291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2341, 1), (5569, 1)]) (.cons p2 (.cons p5 (.cons p2341 (.cons p5569 .nil)))) (by decide +kernel)
private theorem p11211845027 : Nat.Prime 11211845027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (130370291, 1)]) (.cons p2 (.cons p43 (.cons p130370291 .nil))) (by decide +kernel)
private theorem row26470 : Covered 26470 26471 :=
  one (certified_pair (j:=26470) (d:=33) p11211844961 p11211845027 (by decide +kernel))
private theorem p54011 : Nat.Prime 54011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (491, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p491 .nil)))) (by decide +kernel)
private theorem p1620331 : Nat.Prime 1620331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (54011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p54011 .nil)))) (by decide +kernel)
private theorem p16203311 : Nat.Prime 16203311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1620331, 1)]) (.cons p2 (.cons p5 (.cons p1620331 .nil))) (by decide +kernel)
private theorem p11212691213 : Nat.Prime 11212691213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (173, 1), (16203311, 1)]) (.cons p2 (.cons p173 (.cons p16203311 .nil))) (by decide +kernel)
private theorem p11212692983 : Nat.Prime 11212692983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (73, 1), (281, 1), (337, 1), (811, 1)]) (.cons p2 (.cons p73 (.cons p281 (.cons p337 (.cons p811 .nil))))) (by decide +kernel)
private theorem row26471 : Covered 26471 26472 :=
  one (certified_pair (j:=26471) (d:=885) p11212691213 p11212692983 (by decide +kernel))
private theorem p5881 : Nat.Prime 5881 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p56634031 : Nat.Prime 56634031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (107, 1), (5881, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p5881 .nil))))) (by decide +kernel)
private theorem p11213538139 : Nat.Prime 11213538139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (56634031, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p56634031 .nil)))) (by decide +kernel)
private theorem p120049 : Nat.Prime 120049 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3361373 : Nat.Prime 3361373 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (120049, 1)]) (.cons p2 (.cons p7 (.cons p120049 .nil))) (by decide +kernel)
private theorem p11213540329 : Nat.Prime 11213540329 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (139, 1), (3361373, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p3361373 .nil)))) (by decide +kernel)
private theorem row26472 : Covered 26472 26473 :=
  one (certified_pair (j:=26472) (d:=1095) p11213538139 p11213540329 (by decide +kernel))
private theorem p17577407 : Nat.Prime 17577407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (157, 1), (727, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p157 (.cons p727 .nil))))) (by decide +kernel)
private theorem p11214385667 : Nat.Prime 11214385667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (17577407, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p17577407 .nil)))) (by decide +kernel)
private theorem p1734899 : Nat.Prime 1734899 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (67, 1), (107, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p107 .nil)))) (by decide +kernel)
private theorem p11214387137 : Nat.Prime 11214387137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (101, 1), (1734899, 1)]) (.cons p2 (.cons p101 (.cons p1734899 .nil))) (by decide +kernel)
private theorem row26473 : Covered 26473 26474 :=
  one (certified_pair (j:=26473) (d:=735) p11214385667 p11214387137 (by decide +kernel))
private theorem p2104961 : Nat.Prime 2104961 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 1), (11, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p2803808053 : Nat.Prime 2803808053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (37, 1), (2104961, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p2104961 .nil)))) (by decide +kernel)
private theorem p11215232213 : Nat.Prime 11215232213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2803808053, 1)]) (.cons p2 (.cons p2803808053 .nil)) (by decide +kernel)
private theorem p26161 : Nat.Prime 26161 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p784831 : Nat.Prime 784831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (26161, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p26161 .nil)))) (by decide +kernel)
private theorem p11215234991 : Nat.Prime 11215234991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1429, 1), (784831, 1)]) (.cons p2 (.cons p5 (.cons p1429 (.cons p784831 .nil)))) (by decide +kernel)
private theorem row26474 : Covered 26474 26475 :=
  one (certified_pair (j:=26474) (d:=1389) p11215232213 p11215234991 (by decide +kernel))
private theorem p83071 : Nat.Prime 83071 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p71 .nil))))) (by decide +kernel)
private theorem p11216080279 : Nat.Prime 11216080279 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (577, 1), (83071, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p577 (.cons p83071 .nil))))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p5596847 : Nat.Prime 5596847 :=
  certified_prime (a:=5) (f:=[(2, 1), (709, 1), (3947, 1)]) (.cons p2 (.cons p709 (.cons p3947 .nil))) (by decide +kernel)
private theorem p11216081389 : Nat.Prime 11216081389 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (167, 1), (5596847, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p5596847 .nil)))) (by decide +kernel)
private theorem row26475 : Covered 26475 26476 :=
  one (certified_pair (j:=26475) (d:=555) p11216080279 p11216081389 (by decide +kernel))
private theorem p329909647 : Nat.Prime 329909647 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (11, 3), (109, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 (.cons p379 .nil))))) (by decide +kernel)
private theorem p11216927999 : Nat.Prime 11216927999 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (17, 1), (329909647, 1)]) (.cons p2 (.cons p17 (.cons p329909647 .nil))) (by decide +kernel)
private theorem p124699 : Nat.Prime 124699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2969, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2969 .nil)))) (by decide +kernel)
private theorem p2992777 : Nat.Prime 2992777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (124699, 1)]) (.cons p2 (.cons p3 (.cons p124699 .nil))) (by decide +kernel)
private theorem p11216928197 : Nat.Prime 11216928197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (937, 1), (2992777, 1)]) (.cons p2 (.cons p937 (.cons p2992777 .nil))) (by decide +kernel)
private theorem row26476 : Covered 26476 26477 :=
  one (certified_pair (j:=26476) (d:=99) p11216927999 p11216928197 (by decide +kernel))
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p38609 : Nat.Prime 38609 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (127, 1)]) (.cons p2 (.cons p19 (.cons p127 .nil))) (by decide +kernel)
private theorem p1467143 : Nat.Prime 1467143 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (38609, 1)]) (.cons p2 (.cons p19 (.cons p38609 .nil))) (by decide +kernel)
private theorem p11217775379 : Nat.Prime 11217775379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3823, 1), (1467143, 1)]) (.cons p2 (.cons p3823 (.cons p1467143 .nil))) (by decide +kernel)
private theorem p11217775409 : Nat.Prime 11217775409 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (7, 2), (19, 1), (379, 1), (1987, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p379 (.cons p1987 .nil))))) (by decide +kernel)
private theorem row26477 : Covered 26477 26478 :=
  one (certified_pair (j:=26477) (d:=15) p11217775379 p11217775409 (by decide +kernel))
private theorem p121327 : Nat.Prime 121327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p277 .nil)))) (by decide +kernel)
private theorem p11218622383 : Nat.Prime 11218622383 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (467, 1), (121327, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p467 (.cons p121327 .nil))))) (by decide +kernel)
private theorem p13709 : Nat.Prime 13709 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (149, 1)]) (.cons p2 (.cons p23 (.cons p149 .nil))) (by decide +kernel)
private theorem p11218623061 : Nat.Prime 11218623061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (593, 1), (13709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p593 (.cons p13709 .nil)))))) (by decide +kernel)
private theorem row26478 : Covered 26478 26479 :=
  one (certified_pair (j:=26478) (d:=339) p11218622383 p11218623061 (by decide +kernel))
private theorem p272423 : Nat.Prime 272423 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (67, 1), (107, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p107 .nil)))) (by decide +kernel)
private theorem p2804867209 : Nat.Prime 2804867209 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (11, 1), (13, 1), (272423, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p272423 .nil))))) (by decide +kernel)
private theorem p11219468837 : Nat.Prime 11219468837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2804867209, 1)]) (.cons p2 (.cons p2804867209 .nil)) (by decide +kernel)
private theorem p410759 : Nat.Prime 410759 :=
  certified_prime (a:=13) (f:=[(2, 1), (59, 3)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p11219471327 : Nat.Prime 11219471327 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (7, 1), (1951, 1), (410759, 1)]) (.cons p2 (.cons p7 (.cons p1951 (.cons p410759 .nil)))) (by decide +kernel)
private theorem row26479 : Covered 26479 26480 :=
  one (certified_pair (j:=26479) (d:=1245) p11219468837 p11219471327 (by decide +kernel))
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p934403 : Nat.Prime 934403 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (2153, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p2153 .nil)))) (by decide +kernel)
private theorem p1868807 : Nat.Prime 1868807 :=
  certified_prime (a:=5) (f:=[(2, 1), (934403, 1)]) (.cons p2 (.cons p934403 .nil)) (by decide +kernel)
private theorem p71014667 : Nat.Prime 71014667 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1868807, 1)]) (.cons p2 (.cons p19 (.cons p1868807 .nil))) (by decide +kernel)
private theorem p11220317387 : Nat.Prime 11220317387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (79, 1), (71014667, 1)]) (.cons p2 (.cons p79 (.cons p71014667 .nil))) (by decide +kernel)
private theorem p16500467 : Nat.Prime 16500467 :=
  certified_prime (a:=2) (f:=[(2, 1), (2713, 1), (3041, 1)]) (.cons p2 (.cons p2713 (.cons p3041 .nil))) (by decide +kernel)
private theorem p11220317561 : Nat.Prime 11220317561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (16500467, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p16500467 .nil)))) (by decide +kernel)
private theorem row26480 : Covered 26480 26481 :=
  one (certified_pair (j:=26480) (d:=87) p11220317387 p11220317561 (by decide +kernel))
private theorem p4832543 : Nat.Prime 4832543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (61, 1), (277, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p61 (.cons p277 .nil))))) (by decide +kernel)
private theorem p11221164847 : Nat.Prime 11221164847 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (43, 1), (4832543, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p4832543 .nil)))) (by decide +kernel)
private theorem p173713 : Nat.Prime 173713 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p11221164949 : Nat.Prime 11221164949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (769, 1), (173713, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p769 (.cons p173713 .nil))))) (by decide +kernel)
private theorem row26481 : Covered 26481 26482 :=
  one (certified_pair (j:=26481) (d:=51) p11221164847 p11221164949 (by decide +kernel))
private theorem p12983 : Nat.Prime 12983 :=
  certified_prime (a:=5) (f:=[(2, 1), (6491, 1)]) (.cons p2 (.cons p6491 .nil)) (by decide +kernel)
private theorem p11222011847 : Nat.Prime 11222011847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (83, 1), (127, 1), (12983, 1)]) (.cons p2 (.cons p41 (.cons p83 (.cons p127 (.cons p12983 .nil))))) (by decide +kernel)
private theorem p2471809 : Nat.Prime 2471809 :=
  certified_prime (a:=22) (f:=[(2, 7), (3, 1), (41, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p157 .nil)))) (by decide +kernel)
private theorem p11222012861 : Nat.Prime 11222012861 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (227, 1), (2471809, 1)]) (.cons p2 (.cons p5 (.cons p227 (.cons p2471809 .nil)))) (by decide +kernel)
private theorem row26482 : Covered 26482 26483 :=
  one (certified_pair (j:=26482) (d:=507) p11222011847 p11222012861 (by decide +kernel))
private theorem p1122285949 : Nat.Prime 1122285949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (41, 1), (229, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p229 (.cons p1423 .nil)))))) (by decide +kernel)
private theorem p11222859491 : Nat.Prime 11222859491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1122285949, 1)]) (.cons p2 (.cons p5 (.cons p1122285949 .nil))) (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2617271 : Nat.Prime 2617271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (79, 1), (3313, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p3313 .nil)))) (by decide +kernel)
private theorem p5234543 : Nat.Prime 5234543 :=
  certified_prime (a:=5) (f:=[(2, 1), (2617271, 1)]) (.cons p2 (.cons p2617271 .nil)) (by decide +kernel)
private theorem p11222860193 : Nat.Prime 11222860193 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (67, 1), (5234543, 1)]) (.cons p2 (.cons p67 (.cons p5234543 .nil))) (by decide +kernel)
private theorem row26483 : Covered 26483 26484 :=
  one (certified_pair (j:=26483) (d:=351) p11222859491 p11222860193 (by decide +kernel))
private theorem p8599 : Nat.Prime 8599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p1433 .nil))) (by decide +kernel)
private theorem p11223707167 : Nat.Prime 11223707167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 4), (7, 1), (1151, 1), (8599, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1151 (.cons p8599 .nil))))) (by decide +kernel)
private theorem p21157 : Nat.Prime 21157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3046609 : Nat.Prime 3046609 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (21157, 1)]) (.cons p2 (.cons p3 (.cons p21157 .nil))) (by decide +kernel)
private theorem p11223707557 : Nat.Prime 11223707557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (307, 1), (3046609, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p3046609 .nil)))) (by decide +kernel)
private theorem row26484 : Covered 26484 26485 :=
  one (certified_pair (j:=26484) (d:=195) p11223707167 p11223707557 (by decide +kernel))
private theorem p11224554881 : Nat.Prime 11224554881 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (5, 1), (7, 1), (11, 1), (43, 1), (5297, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p43 (.cons p5297 .nil)))))) (by decide +kernel)
private theorem p11224554947 : Nat.Prime 11224554947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (47, 1), (59, 1), (79, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p47 (.cons p59 (.cons p79 (.cons p137 .nil))))))) (by decide +kernel)
private theorem row26485 : Covered 26485 26486 :=
  one (certified_pair (j:=26485) (d:=33) p11224554881 p11224554947 (by decide +kernel))
private theorem p9677071 : Nat.Prime 9677071 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (13, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p919 .nil))))) (by decide +kernel)
private theorem p96770711 : Nat.Prime 96770711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (9677071, 1)]) (.cons p2 (.cons p5 (.cons p9677071 .nil))) (by decide +kernel)
private theorem p11225402477 : Nat.Prime 11225402477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (96770711, 1)]) (.cons p2 (.cons p29 (.cons p96770711 .nil))) (by decide +kernel)
private theorem p9721 : Nat.Prime 9721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p52489 : Nat.Prime 52489 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 8)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11225402519 : Nat.Prime 11225402519 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (11, 1), (9721, 1), (52489, 1)]) (.cons p2 (.cons p11 (.cons p9721 (.cons p52489 .nil)))) (by decide +kernel)
private theorem row26486 : Covered 26486 26487 :=
  one (certified_pair (j:=26486) (d:=21) p11225402477 p11225402519 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p5330603 : Nat.Prime 5330603 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (151, 1), (929, 1)]) (.cons p2 (.cons p19 (.cons p151 (.cons p929 .nil)))) (by decide +kernel)
private theorem p11226249919 : Nat.Prime 11226249919 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 4), (13, 1), (5330603, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5330603 .nil)))) (by decide +kernel)
private theorem p10069 : Nat.Prime 10069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p839 .nil))) (by decide +kernel)
private theorem p11226250309 : Nat.Prime 11226250309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (1021, 1), (10069, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1021 (.cons p10069 .nil)))))) (by decide +kernel)
private theorem row26487 : Covered 26487 26488 :=
  one (certified_pair (j:=26487) (d:=195) p11226249919 p11226250309 (by decide +kernel))
private theorem p11227097657 : Nat.Prime 11227097657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (71, 1), (191, 1), (239, 1), (433, 1)]) (.cons p2 (.cons p71 (.cons p191 (.cons p239 (.cons p433 .nil))))) (by decide +kernel)
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p11657 : Nat.Prime 11657 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (47, 1)]) (.cons p2 (.cons p31 (.cons p47 .nil))) (by decide +kernel)
private theorem p1398841 : Nat.Prime 1398841 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (11657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11657 .nil)))) (by decide +kernel)
private theorem p11227097867 : Nat.Prime 11227097867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4013, 1), (1398841, 1)]) (.cons p2 (.cons p4013 (.cons p1398841 .nil))) (by decide +kernel)
private theorem row26488 : Covered 26488 26489 :=
  one (certified_pair (j:=26488) (d:=105) p11227097657 p11227097867 (by decide +kernel))
private theorem p35087329 : Nat.Prime 35087329 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (23, 1), (5297, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p5297 .nil)))) (by decide +kernel)
private theorem p140349317 : Nat.Prime 140349317 :=
  certified_prime (a:=2) (f:=[(2, 2), (35087329, 1)]) (.cons p2 (.cons p35087329 .nil)) (by decide +kernel)
private theorem p11227945361 : Nat.Prime 11227945361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (140349317, 1)]) (.cons p2 (.cons p5 (.cons p140349317 .nil))) (by decide +kernel)
private theorem p28793 : Nat.Prime 28793 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (61, 1)]) (.cons p2 (.cons p59 (.cons p61 .nil))) (by decide +kernel)
private theorem p194977 : Nat.Prime 194977 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p11227945523 : Nat.Prime 11227945523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (28793, 1), (194977, 1)]) (.cons p2 (.cons p28793 (.cons p194977 .nil))) (by decide +kernel)
private theorem row26489 : Covered 26489 26490 :=
  one (certified_pair (j:=26489) (d:=81) p11227945361 p11227945523 (by decide +kernel))
private theorem p29537 : Nat.Prime 29537 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p2362961 : Nat.Prime 2362961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (29537, 1)]) (.cons p2 (.cons p5 (.cons p29537 .nil))) (by decide +kernel)
private theorem p4725923 : Nat.Prime 4725923 :=
  certified_prime (a:=2) (f:=[(2, 1), (2362961, 1)]) (.cons p2 (.cons p2362961 .nil)) (by decide +kernel)
private theorem p623821837 : Nat.Prime 623821837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (4725923, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4725923 .nil)))) (by decide +kernel)
private theorem p11228793067 : Nat.Prime 11228793067 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (623821837, 1)]) (.cons p2 (.cons p3 (.cons p623821837 .nil))) (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p13367611 : Nat.Prime 13367611 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (8737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p8737 .nil))))) (by decide +kernel)
private theorem p11228793241 : Nat.Prime 11228793241 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (13367611, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13367611 .nil))))) (by decide +kernel)
private theorem row26490 : Covered 26490 26491 :=
  one (certified_pair (j:=26490) (d:=87) p11228793067 p11228793241 (by decide +kernel))
private theorem p303553 : Nat.Prime 303553 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11229639683 : Nat.Prime 11229639683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (53, 1), (349, 1), (303553, 1)]) (.cons p2 (.cons p53 (.cons p349 (.cons p303553 .nil)))) (by decide +kernel)
private theorem p3374291 : Nat.Prime 3374291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (263, 1), (1283, 1)]) (.cons p2 (.cons p5 (.cons p263 (.cons p1283 .nil)))) (by decide +kernel)
private theorem p6748583 : Nat.Prime 6748583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3374291, 1)]) (.cons p2 (.cons p3374291 .nil)) (by decide +kernel)
private theorem p11229642113 : Nat.Prime 11229642113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (13, 1), (6748583, 1)]) (.cons p2 (.cons p13 (.cons p6748583 .nil))) (by decide +kernel)
private theorem row26491 : Covered 26491 26492 :=
  one (certified_pair (j:=26491) (d:=1215) p11229639683 p11229642113 (by decide +kernel))
private theorem p29021 : Nat.Prime 29021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p1451 .nil))) (by decide +kernel)
private theorem p11230488539 : Nat.Prime 11230488539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (181, 1), (1069, 1), (29021, 1)]) (.cons p2 (.cons p181 (.cons p1069 (.cons p29021 .nil)))) (by decide +kernel)
private theorem p18231313 : Nat.Prime 18231313 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (11, 2), (43, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p73 .nil))))) (by decide +kernel)
private theorem p11230488809 : Nat.Prime 11230488809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (18231313, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p18231313 .nil)))) (by decide +kernel)
private theorem row26492 : Covered 26492 26493 :=
  one (certified_pair (j:=26492) (d:=135) p11230488539 p11230488809 (by decide +kernel))
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p6018937 : Nat.Prime 6018937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (3257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p3257 .nil))))) (by decide +kernel)
private theorem p11231336443 : Nat.Prime 11231336443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (311, 1), (6018937, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p6018937 .nil)))) (by decide +kernel)
private theorem p89393 : Nat.Prime 89393 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (151, 1)]) (.cons p2 (.cons p37 (.cons p151 .nil))) (by decide +kernel)
private theorem p11231336521 : Nat.Prime 11231336521 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (349, 1), (89393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 (.cons p89393 .nil))))) (by decide +kernel)
private theorem row26493 : Covered 26493 26494 :=
  one (certified_pair (j:=26493) (d:=39) p11231336443 p11231336521 (by decide +kernel))
private theorem p9551177 : Nat.Prime 9551177 :=
  certified_prime (a:=3) (f:=[(2, 3), (839, 1), (1423, 1)]) (.cons p2 (.cons p839 (.cons p1423 .nil))) (by decide +kernel)
private theorem p2808046039 : Nat.Prime 2808046039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (9551177, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9551177 .nil)))) (by decide +kernel)
private theorem p11232184157 : Nat.Prime 11232184157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2808046039, 1)]) (.cons p2 (.cons p2808046039 .nil)) (by decide +kernel)
private theorem p122081 : Nat.Prime 122081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p11232184487 : Nat.Prime 11232184487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (179, 1), (257, 1), (122081, 1)]) (.cons p2 (.cons p179 (.cons p257 (.cons p122081 .nil)))) (by decide +kernel)
private theorem row26494 : Covered 26494 26495 :=
  one (certified_pair (j:=26494) (d:=165) p11232184157 p11232184487 (by decide +kernel))
private theorem p16061 : Nat.Prime 16061 :=
  certified_prime (a:=12) (f:=[(2, 2), (5, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p49957 : Nat.Prime 49957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p181 .nil)))) (by decide +kernel)
private theorem p11233031279 : Nat.Prime 11233031279 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (16061, 1), (49957, 1)]) (.cons p2 (.cons p7 (.cons p16061 (.cons p49957 .nil)))) (by decide +kernel)
private theorem p8933 : Nat.Prime 8933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p28579 : Nat.Prime 28579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p433 .nil)))) (by decide +kernel)
private theorem p11233033109 : Nat.Prime 11233033109 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (8933, 1), (28579, 1)]) (.cons p2 (.cons p11 (.cons p8933 (.cons p28579 .nil)))) (by decide +kernel)
private theorem row26495 : Covered 26495 26496 :=
  one (certified_pair (j:=26495) (d:=915) p11233031279 p11233033109 (by decide +kernel))
private theorem p1334507 : Nat.Prime 1334507 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1), (433, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p433 .nil)))) (by decide +kernel)
private theorem p11233879927 : Nat.Prime 11233879927 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (61, 1), (1334507, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 (.cons p1334507 .nil))))) (by decide +kernel)
private theorem p72012053 : Nat.Prime 72012053 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (19, 1), (223, 1), (607, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p223 (.cons p607 .nil))))) (by decide +kernel)
private theorem p11233880269 : Nat.Prime 11233880269 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (72012053, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p72012053 .nil)))) (by decide +kernel)
private theorem row26496 : Covered 26496 26497 :=
  one (certified_pair (j:=26496) (d:=171) p11233879927 p11233880269 (by decide +kernel))
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p56173639 : Nat.Prime 56173639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (71, 1), (4547, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p71 (.cons p4547 .nil))))) (by decide +kernel)
private theorem p224694557 : Nat.Prime 224694557 :=
  certified_prime (a:=2) (f:=[(2, 2), (56173639, 1)]) (.cons p2 (.cons p56173639 .nil)) (by decide +kernel)
private theorem p11234727851 : Nat.Prime 11234727851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (224694557, 1)]) (.cons p2 (.cons p5 (.cons p224694557 .nil))) (by decide +kernel)
private theorem p205253 : Nat.Prime 205253 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 2), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p1404341027 : Nat.Prime 1404341027 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (311, 1), (205253, 1)]) (.cons p2 (.cons p11 (.cons p311 (.cons p205253 .nil)))) (by decide +kernel)
private theorem p11234728217 : Nat.Prime 11234728217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1404341027, 1)]) (.cons p2 (.cons p1404341027 .nil)) (by decide +kernel)
private theorem row26497 : Covered 26497 26498 :=
  one (certified_pair (j:=26497) (d:=183) p11234727851 p11234728217 (by decide +kernel))
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2109571 : Nat.Prime 2109571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (3701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p3701 .nil))))) (by decide +kernel)
private theorem p11235575147 : Nat.Prime 11235575147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2663, 1), (2109571, 1)]) (.cons p2 (.cons p2663 (.cons p2109571 .nil))) (by decide +kernel)
private theorem p13933 : Nat.Prime 13933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p2006353 : Nat.Prime 2006353 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13933, 1)]) (.cons p2 (.cons p3 (.cons p13933 .nil))) (by decide +kernel)
private theorem p200635301 : Nat.Prime 200635301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (2006353, 1)]) (.cons p2 (.cons p5 (.cons p2006353 .nil))) (by decide +kernel)
private theorem p11235576857 : Nat.Prime 11235576857 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (7, 1), (200635301, 1)]) (.cons p2 (.cons p7 (.cons p200635301 .nil))) (by decide +kernel)
private theorem row26498 : Covered 26498 26499 :=
  one (certified_pair (j:=26498) (d:=855) p11235575147 p11235576857 (by decide +kernel))
private theorem p11236423741 : Nat.Prime 11236423741 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (43, 1), (59, 1), (97, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p59 (.cons p97 (.cons p761 .nil))))))) (by decide +kernel)
private theorem p21169 : Nat.Prime 21169 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3005999 : Nat.Prime 3005999 :=
  certified_prime (a:=19) (f:=[(2, 1), (71, 1), (21169, 1)]) (.cons p2 (.cons p71 (.cons p21169 .nil))) (by decide +kernel)
private theorem p11236424263 : Nat.Prime 11236424263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (89, 1), (3005999, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p3005999 .nil))))) (by decide +kernel)
private theorem row26499 : Covered 26499 26500 :=
  one (certified_pair (j:=26499) (d:=261) p11236423741 p11236424263 (by decide +kernel))
private theorem p9364393 : Nat.Prime 9364393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (83, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p1567 .nil)))) (by decide +kernel)
private theorem p37457573 : Nat.Prime 37457573 :=
  certified_prime (a:=2) (f:=[(2, 2), (9364393, 1)]) (.cons p2 (.cons p9364393 .nil)) (by decide +kernel)
private theorem p1123727191 : Nat.Prime 1123727191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37457573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37457573 .nil)))) (by decide +kernel)
private theorem p11237271911 : Nat.Prime 11237271911 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (1123727191, 1)]) (.cons p2 (.cons p5 (.cons p1123727191 .nil))) (by decide +kernel)
private theorem p1358471 : Nat.Prime 1358471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (61, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p61 (.cons p131 .nil))))) (by decide +kernel)
private theorem p255392549 : Nat.Prime 255392549 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (1358471, 1)]) (.cons p2 (.cons p47 (.cons p1358471 .nil))) (by decide +kernel)
private theorem p11237272157 : Nat.Prime 11237272157 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (11, 1), (255392549, 1)]) (.cons p2 (.cons p11 (.cons p255392549 .nil))) (by decide +kernel)
private theorem row26500 : Covered 26500 26501 :=
  one (certified_pair (j:=26500) (d:=123) p11237271911 p11237272157 (by decide +kernel))
private theorem p940271 : Nat.Prime 940271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (5531, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p5531 .nil)))) (by decide +kernel)
private theorem p16924879 : Nat.Prime 16924879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (940271, 1)]) (.cons p2 (.cons p3 (.cons p940271 .nil))) (by decide +kernel)
private theorem p11238119657 : Nat.Prime 11238119657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (83, 1), (16924879, 1)]) (.cons p2 (.cons p83 (.cons p16924879 .nil))) (by decide +kernel)
private theorem p11243 : Nat.Prime 11243 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p14699 : Nat.Prime 14699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7349, 1)]) (.cons p2 (.cons p7349 .nil)) (by decide +kernel)
private theorem p29399 : Nat.Prime 29399 :=
  certified_prime (a:=13) (f:=[(2, 1), (14699, 1)]) (.cons p2 (.cons p14699 .nil)) (by decide +kernel)
private theorem p11238120539 : Nat.Prime 11238120539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (11243, 1), (29399, 1)]) (.cons p2 (.cons p17 (.cons p11243 (.cons p29399 .nil)))) (by decide +kernel)
private theorem row26501 : Covered 26501 26502 :=
  one (certified_pair (j:=26501) (d:=441) p11238119657 p11238120539 (by decide +kernel))
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p540283 : Nat.Prime 540283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1699 .nil)))) (by decide +kernel)
private theorem p11238966967 : Nat.Prime 11238966967 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (3467, 1), (540283, 1)]) (.cons p2 (.cons p3 (.cons p3467 (.cons p540283 .nil)))) (by decide +kernel)
private theorem p8919817 : Nat.Prime 8919817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (31, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p631 .nil))))) (by decide +kernel)
private theorem p11238969421 : Nat.Prime 11238969421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (8919817, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p8919817 .nil))))) (by decide +kernel)
private theorem row26502 : Covered 26502 26503 :=
  one (certified_pair (j:=26502) (d:=1227) p11238966967 p11238969421 (by decide +kernel))
private theorem p702488519 : Nat.Prime 702488519 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (29, 1), (457, 1), (1559, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p457 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p5619908153 : Nat.Prime 5619908153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (702488519, 1)]) (.cons p2 (.cons p702488519 .nil)) (by decide +kernel)
private theorem p11239816307 : Nat.Prime 11239816307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5619908153, 1)]) (.cons p2 (.cons p5619908153 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p100355503 : Nat.Prime 100355503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (631, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p631 (.cons p2039 .nil))))) (by decide +kernel)
private theorem p11239816337 : Nat.Prime 11239816337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (100355503, 1)]) (.cons p2 (.cons p7 (.cons p100355503 .nil))) (by decide +kernel)
private theorem row26503 : Covered 26503 26504 :=
  one (certified_pair (j:=26503) (d:=15) p11239816307 p11239816337 (by decide +kernel))
private theorem p49531 : Nat.Prime 49531 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p127 .nil))))) (by decide +kernel)
private theorem p11240664203 : Nat.Prime 11240664203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (233, 1), (487, 1), (49531, 1)]) (.cons p2 (.cons p233 (.cons p487 (.cons p49531 .nil)))) (by decide +kernel)
private theorem p459929 : Nat.Prime 459929 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (43, 1), (191, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p191 .nil)))) (by decide +kernel)
private theorem p11240664761 : Nat.Prime 11240664761 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (47, 1), (459929, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p47 (.cons p459929 .nil))))) (by decide +kernel)
private theorem row26504 : Covered 26504 26505 :=
  one (certified_pair (j:=26504) (d:=279) p11240664203 p11240664761 (by decide +kernel))
private theorem p558113 : Nat.Prime 558113 :=
  certified_prime (a:=3) (f:=[(2, 5), (107, 1), (163, 1)]) (.cons p2 (.cons p107 (.cons p163 .nil))) (by decide +kernel)
private theorem p11241512047 : Nat.Prime 11241512047 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (373, 1), (558113, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p558113 .nil)))) (by decide +kernel)
private theorem p4337 : Nat.Prime 4337 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1)]) (.cons p2 (.cons p271 .nil)) (by decide +kernel)
private theorem p1249057 : Nat.Prime 1249057 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (4337, 1)]) (.cons p2 (.cons p3 (.cons p4337 .nil))) (by decide +kernel)
private theorem p37471711 : Nat.Prime 37471711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1249057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1249057 .nil)))) (by decide +kernel)
private theorem p11241513301 : Nat.Prime 11241513301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (37471711, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37471711 .nil)))) (by decide +kernel)
private theorem row26505 : Covered 26505 26506 :=
  one (certified_pair (j:=26505) (d:=627) p11241512047 p11241513301 (by decide +kernel))
private theorem p127754101 : Nat.Prime 127754101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (19, 1), (31, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p31 (.cons p241 .nil)))))) (by decide +kernel)
private theorem p11242360889 : Nat.Prime 11242360889 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 3), (11, 1), (127754101, 1)]) (.cons p2 (.cons p11 (.cons p127754101 .nil))) (by decide +kernel)
private theorem p9181 : Nat.Prime 9181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1854563 : Nat.Prime 1854563 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (9181, 1)]) (.cons p2 (.cons p101 (.cons p9181 .nil))) (by decide +kernel)
private theorem p11242360907 : Nat.Prime 11242360907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (433, 1), (1854563, 1)]) (.cons p2 (.cons p7 (.cons p433 (.cons p1854563 .nil)))) (by decide +kernel)
private theorem row26506 : Covered 26506 26507 :=
  one (certified_pair (j:=26506) (d:=9) p11242360889 p11242360907 (by decide +kernel))
private theorem p26497 : Nat.Prime 26497 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p5511377 : Nat.Prime 5511377 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (26497, 1)]) (.cons p2 (.cons p13 (.cons p26497 .nil))) (by decide +kernel)
private theorem p1124320909 : Nat.Prime 1124320909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (5511377, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5511377 .nil)))) (by decide +kernel)
private theorem p11243209091 : Nat.Prime 11243209091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1124320909, 1)]) (.cons p2 (.cons p5 (.cons p1124320909 .nil))) (by decide +kernel)
private theorem p11243209217 : Nat.Prime 11243209217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 9), (17, 1), (79, 1), (83, 1), (197, 1)]) (.cons p2 (.cons p17 (.cons p79 (.cons p83 (.cons p197 .nil))))) (by decide +kernel)
private theorem row26507 : Covered 26507 26508 :=
  one (certified_pair (j:=26507) (d:=63) p11243209091 p11243209217 (by decide +kernel))
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p156167449 : Nat.Prime 156167449 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (1879, 1), (3463, 1)]) (.cons p2 (.cons p3 (.cons p1879 (.cons p3463 .nil)))) (by decide +kernel)
private theorem p624669797 : Nat.Prime 624669797 :=
  certified_prime (a:=2) (f:=[(2, 2), (156167449, 1)]) (.cons p2 (.cons p156167449 .nil)) (by decide +kernel)
private theorem p11244056347 : Nat.Prime 11244056347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (624669797, 1)]) (.cons p2 (.cons p3 (.cons p624669797 .nil))) (by decide +kernel)
private theorem p586361 : Nat.Prime 586361 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (107, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p137 .nil)))) (by decide +kernel)
private theorem p11244058537 : Nat.Prime 11244058537 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (47, 1), (586361, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p586361 .nil))))) (by decide +kernel)
private theorem row26508 : Covered 26508 26509 :=
  one (certified_pair (j:=26508) (d:=1095) p11244056347 p11244058537 (by decide +kernel))
private theorem p16141 : Nat.Prime 16141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 .nil)))) (by decide +kernel)
private theorem p96847 : Nat.Prime 96847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (16141, 1)]) (.cons p2 (.cons p3 (.cons p16141 .nil))) (by decide +kernel)
private theorem p11244905171 : Nat.Prime 11244905171 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 1), (17, 1), (683, 1), (96847, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p683 (.cons p96847 .nil))))) (by decide +kernel)
private theorem p9283 : Nat.Prime 9283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p75709 : Nat.Prime 75709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (701, 1)]) (.cons p2 (.cons p3 (.cons p701 .nil))) (by decide +kernel)
private theorem p11244906353 : Nat.Prime 11244906353 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (9283, 1), (75709, 1)]) (.cons p2 (.cons p9283 (.cons p75709 .nil))) (by decide +kernel)
private theorem row26509 : Covered 26509 26510 :=
  one (certified_pair (j:=26509) (d:=591) p11244905171 p11244906353 (by decide +kernel))
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p42967 : Nat.Prime 42967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p11245752911 : Nat.Prime 11245752911 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (3739, 1), (42967, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3739 (.cons p42967 .nil))))) (by decide +kernel)
private theorem p21799 : Nat.Prime 21799 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p128971 : Nat.Prime 128971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p11245755317 : Nat.Prime 11245755317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (21799, 1), (128971, 1)]) (.cons p2 (.cons p21799 (.cons p128971 .nil))) (by decide +kernel)
private theorem row26510 : Covered 26510 26511 :=
  one (certified_pair (j:=26510) (d:=1203) p11245752911 p11245755317 (by decide +kernel))
private theorem p11246602357 : Nat.Prime 11246602357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (43, 1), (137, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p137 (.cons p1607 .nil)))))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p1230751 : Nat.Prime 1230751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 3), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p547 .nil)))) (by decide +kernel)
private theorem p11246602639 : Nat.Prime 11246602639 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1523, 1), (1230751, 1)]) (.cons p2 (.cons p3 (.cons p1523 (.cons p1230751 .nil)))) (by decide +kernel)
private theorem row26511 : Covered 26511 26512 :=
  one (certified_pair (j:=26511) (d:=141) p11246602357 p11246602639 (by decide +kernel))
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p22391 : Nat.Prime 22391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2239, 1)]) (.cons p2 (.cons p5 (.cons p2239 .nil))) (by decide +kernel)
private theorem p3089959 : Nat.Prime 3089959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (22391, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p22391 .nil)))) (by decide +kernel)
private theorem p216297131 : Nat.Prime 216297131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (3089959, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3089959 .nil)))) (by decide +kernel)
private theorem p432594263 : Nat.Prime 432594263 :=
  certified_prime (a:=5) (f:=[(2, 1), (216297131, 1)]) (.cons p2 (.cons p216297131 .nil)) (by decide +kernel)
private theorem p11247450839 : Nat.Prime 11247450839 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (13, 1), (432594263, 1)]) (.cons p2 (.cons p13 (.cons p432594263 .nil))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p121531 : Nat.Prime 121531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (4051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4051 .nil)))) (by decide +kernel)
private theorem p11247450989 : Nat.Prime 11247450989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (1361, 1), (121531, 1)]) (.cons p2 (.cons p17 (.cons p1361 (.cons p121531 .nil)))) (by decide +kernel)
private theorem row26512 : Covered 26512 26513 :=
  one (certified_pair (j:=26512) (d:=75) p11247450839 p11247450989 (by decide +kernel))
private theorem p11248298783 : Nat.Prime 11248298783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 3), (47, 1), (179, 1), (1949, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p179 (.cons p1949 .nil))))) (by decide +kernel)
private theorem p983243 : Nat.Prime 983243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (2909, 1)]) (.cons p2 (.cons p13 (.cons p2909 .nil))) (by decide +kernel)
private theorem p562414997 : Nat.Prime 562414997 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (983243, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p983243 .nil)))) (by decide +kernel)
private theorem p11248299941 : Nat.Prime 11248299941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (562414997, 1)]) (.cons p2 (.cons p5 (.cons p562414997 .nil))) (by decide +kernel)
private theorem row26513 : Covered 26513 26514 :=
  one (certified_pair (j:=26513) (d:=579) p11248298783 p11248299941 (by decide +kernel))
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p11249147797 : Nat.Prime 11249147797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (239, 1), (743, 1), (5279, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p743 (.cons p5279 .nil))))) (by decide +kernel)
private theorem p14629 : Nat.Prime 14629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 .nil)))) (by decide +kernel)
private theorem p351097 : Nat.Prime 351097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (14629, 1)]) (.cons p2 (.cons p3 (.cons p14629 .nil))) (by decide +kernel)
private theorem p1874857981 : Nat.Prime 1874857981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (89, 1), (351097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p351097 .nil))))) (by decide +kernel)
private theorem p11249147887 : Nat.Prime 11249147887 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1874857981, 1)]) (.cons p2 (.cons p3 (.cons p1874857981 .nil))) (by decide +kernel)
private theorem row26514 : Covered 26514 26515 :=
  one (certified_pair (j:=26514) (d:=45) p11249147797 p11249147887 (by decide +kernel))
private theorem p11249996297 : Nat.Prime 11249996297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (11, 2), (17, 1), (127, 1), (769, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p127 (.cons p769 .nil)))))) (by decide +kernel)
private theorem p36290311 : Nat.Prime 36290311 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (59, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p59 (.cons p101 .nil))))))) (by decide +kernel)
private theorem p11249996411 : Nat.Prime 11249996411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (36290311, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p36290311 .nil)))) (by decide +kernel)
private theorem row26515 : Covered 26515 26516 :=
  one (certified_pair (j:=26515) (d:=57) p11249996297 p11249996411 (by decide +kernel))
private theorem p8575339 : Nat.Prime 8575339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 2), (647, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p647 .nil)))) (by decide +kernel)
private theorem p11250844769 : Nat.Prime 11250844769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (41, 1), (8575339, 1)]) (.cons p2 (.cons p41 (.cons p8575339 .nil))) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p19273 : Nat.Prime 19273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p11250845027 : Nat.Prime 11250845027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (71, 1), (4111, 1), (19273, 1)]) (.cons p2 (.cons p71 (.cons p4111 (.cons p19273 .nil)))) (by decide +kernel)
private theorem row26516 : Covered 26516 26517 :=
  one (certified_pair (j:=26516) (d:=129) p11250844769 p11250845027 (by decide +kernel))
private theorem p11987 : Nat.Prime 11987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (461, 1)]) (.cons p2 (.cons p13 (.cons p461 .nil))) (by decide +kernel)
private theorem p22349 : Nat.Prime 22349 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (151, 1)]) (.cons p2 (.cons p37 (.cons p151 .nil))) (by decide +kernel)
private theorem p11251693447 : Nat.Prime 11251693447 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (11987, 1), (22349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11987 (.cons p22349 .nil))))) (by decide +kernel)
private theorem p94951 : Nat.Prime 94951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 .nil)))) (by decide +kernel)
private theorem p11251693501 : Nat.Prime 11251693501 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (79, 1), (94951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p94951 .nil))))) (by decide +kernel)
private theorem row26517 : Covered 26517 26518 :=
  one (certified_pair (j:=26517) (d:=27) p11251693447 p11251693501 (by decide +kernel))
private theorem p65729 : Nat.Prime 65729 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (79, 1)]) (.cons p2 (.cons p13 (.cons p79 .nil))) (by decide +kernel)
private theorem p5626270943 : Nat.Prime 5626270943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (127, 1), (337, 1), (65729, 1)]) (.cons p2 (.cons p127 (.cons p337 (.cons p65729 .nil)))) (by decide +kernel)
private theorem p11252541887 : Nat.Prime 11252541887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5626270943, 1)]) (.cons p2 (.cons p5626270943 .nil)) (by decide +kernel)
private theorem p107581 : Nat.Prime 107581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p163 .nil))))) (by decide +kernel)
private theorem p11252542277 : Nat.Prime 11252542277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (79, 1), (331, 1), (107581, 1)]) (.cons p2 (.cons p79 (.cons p331 (.cons p107581 .nil)))) (by decide +kernel)
private theorem row26518 : Covered 26518 26519 :=
  one (certified_pair (j:=26518) (d:=195) p11252541887 p11252542277 (by decide +kernel))
private theorem p1125339067 : Nat.Prime 1125339067 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (71, 1), (83, 1), (103, 2)]) (.cons p2 (.cons p3 (.cons p71 (.cons p83 (.cons p103 .nil))))) (by decide +kernel)
private theorem p11253390671 : Nat.Prime 11253390671 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (5, 1), (1125339067, 1)]) (.cons p2 (.cons p5 (.cons p1125339067 .nil))) (by decide +kernel)
private theorem p11253390773 : Nat.Prime 11253390773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (307, 1), (541, 1), (1303, 1)]) (.cons p2 (.cons p13 (.cons p307 (.cons p541 (.cons p1303 .nil))))) (by decide +kernel)
private theorem row26519 : Covered 26519 26520 :=
  one (certified_pair (j:=26519) (d:=51) p11253390671 p11253390773 (by decide +kernel))
private theorem p66763 : Nat.Prime 66763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3709, 1)]) (.cons p2 (.cons p3 (.cons p3709 .nil))) (by decide +kernel)
private theorem p11254238911 : Nat.Prime 11254238911 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (1873, 1), (66763, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1873 (.cons p66763 .nil))))) (by decide +kernel)
private theorem p47419 : Nat.Prime 47419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p2750303 : Nat.Prime 2750303 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (47419, 1)]) (.cons p2 (.cons p29 (.cons p47419 .nil))) (by decide +kernel)
private theorem p11254239877 : Nat.Prime 11254239877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1), (2750303, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p2750303 .nil))))) (by decide +kernel)
private theorem row26520 : Covered 26520 26521 :=
  one (certified_pair (j:=26520) (d:=483) p11254238911 p11254239877 (by decide +kernel))
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p26489 : Nat.Prime 26489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p635737 : Nat.Prime 635737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (26489, 1)]) (.cons p2 (.cons p3 (.cons p26489 .nil))) (by decide +kernel)
private theorem p11255087849 : Nat.Prime 11255087849 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (2213, 1), (635737, 1)]) (.cons p2 (.cons p2213 (.cons p635737 .nil))) (by decide +kernel)
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p39749 : Nat.Prime 39749 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (523, 1)]) (.cons p2 (.cons p19 (.cons p523 .nil))) (by decide +kernel)
private theorem p11255088347 : Nat.Prime 11255088347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (4567, 1), (39749, 1)]) (.cons p2 (.cons p31 (.cons p4567 (.cons p39749 .nil)))) (by decide +kernel)
private theorem row26521 : Covered 26521 26522 :=
  one (certified_pair (j:=26521) (d:=249) p11255087849 p11255088347 (by decide +kernel))
private theorem p49783 : Nat.Prime 49783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8297, 1)]) (.cons p2 (.cons p3 (.cons p8297 .nil))) (by decide +kernel)
private theorem p42315551 : Nat.Prime 42315551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (17, 1), (49783, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p49783 .nil)))) (by decide +kernel)
private theorem p11255936567 : Nat.Prime 11255936567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (42315551, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p42315551 .nil)))) (by decide +kernel)
private theorem p16339 : Nat.Prime 16339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p389 .nil)))) (by decide +kernel)
private theorem p11255937101 : Nat.Prime 11255937101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (83, 2), (16339, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p16339 .nil)))) (by decide +kernel)
private theorem row26522 : Covered 26522 26523 :=
  one (certified_pair (j:=26522) (d:=267) p11255936567 p11255937101 (by decide +kernel))
private theorem p8263 : Nat.Prime 8263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p11256784057 : Nat.Prime 11256784057 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 3), (3, 3), (7, 1), (17, 1), (53, 1), (8263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p53 (.cons p8263 .nil)))))) (by decide +kernel)
private theorem p11256787147 : Nat.Prime 11256787147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (31, 1), (193, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p31 (.cons p193 (.cons p983 .nil))))))) (by decide +kernel)
private theorem row26523 : Covered 26523 26524 :=
  one (certified_pair (j:=26523) (d:=1545) p11256784057 p11256787147 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p8597 : Nat.Prime 8597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p307 .nil))) (by decide +kernel)
private theorem p326687 : Nat.Prime 326687 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (8597, 1)]) (.cons p2 (.cons p19 (.cons p8597 .nil))) (by decide +kernel)
private theorem p11257634021 : Nat.Prime 11257634021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (1723, 1), (326687, 1)]) (.cons p2 (.cons p5 (.cons p1723 (.cons p326687 .nil)))) (by decide +kernel)
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p11821 : Nat.Prime 11821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p11257634783 : Nat.Prime 11257634783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (83, 1), (5737, 1), (11821, 1)]) (.cons p2 (.cons p83 (.cons p5737 (.cons p11821 .nil)))) (by decide +kernel)
private theorem row26524 : Covered 26524 26525 :=
  one (certified_pair (j:=26524) (d:=381) p11257634021 p11257634783 (by decide +kernel))
private theorem p946091 : Nat.Prime 946091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (2557, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p2557 .nil)))) (by decide +kernel)
private theorem p11258482901 : Nat.Prime 11258482901 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 2), (7, 1), (17, 1), (946091, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p946091 .nil))))) (by decide +kernel)
private theorem p511749253 : Nat.Prime 511749253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 7), (7, 1), (61, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p137 .nil))))) (by decide +kernel)
private theorem p11258483567 : Nat.Prime 11258483567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (511749253, 1)]) (.cons p2 (.cons p11 (.cons p511749253 .nil))) (by decide +kernel)
private theorem row26525 : Covered 26525 26526 :=
  one (certified_pair (j:=26525) (d:=333) p11258482901 p11258483567 (by decide +kernel))
private theorem p469138811 : Nat.Prime 469138811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (41, 1), (5273, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p41 (.cons p5273 .nil)))))) (by decide +kernel)
private theorem p938277623 : Nat.Prime 938277623 :=
  certified_prime (a:=5) (f:=[(2, 1), (469138811, 1)]) (.cons p2 (.cons p469138811 .nil)) (by decide +kernel)
private theorem p11259331477 : Nat.Prime 11259331477 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (938277623, 1)]) (.cons p2 (.cons p3 (.cons p938277623 .nil))) (by decide +kernel)
private theorem p13907 : Nat.Prime 13907 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (409, 1)]) (.cons p2 (.cons p17 (.cons p409 .nil))) (by decide +kernel)
private theorem p5618429 : Nat.Prime 5618429 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (13907, 1)]) (.cons p2 (.cons p101 (.cons p13907 .nil))) (by decide +kernel)
private theorem p11236859 : Nat.Prime 11236859 :=
  certified_prime (a:=2) (f:=[(2, 1), (5618429, 1)]) (.cons p2 (.cons p5618429 .nil)) (by decide +kernel)
private theorem p11259332719 : Nat.Prime 11259332719 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 1), (167, 1), (11236859, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p11236859 .nil)))) (by decide +kernel)
private theorem row26526 : Covered 26526 26527 :=
  one (certified_pair (j:=26526) (d:=621) p11259331477 p11259332719 (by decide +kernel))
private theorem p11260180961 : Nat.Prime 11260180961 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (41, 1), (379, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p379 (.cons p647 .nil)))))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p193003 : Nat.Prime 193003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1693 .nil)))) (by decide +kernel)
private theorem p11260181027 : Nat.Prime 11260181027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (941, 1), (193003, 1)]) (.cons p2 (.cons p31 (.cons p941 (.cons p193003 .nil)))) (by decide +kernel)
private theorem row26527 : Covered 26527 26528 :=
  one (certified_pair (j:=26527) (d:=33) p11260180961 p11260181027 (by decide +kernel))
private theorem p703814341 : Nat.Prime 703814341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (29, 1), (61, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p61 (.cons p349 .nil))))))) (by decide +kernel)
private theorem p11261029457 : Nat.Prime 11261029457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (703814341, 1)]) (.cons p2 (.cons p703814341 .nil)) (by decide +kernel)
private theorem p26029 : Nat.Prime 26029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p216317 : Nat.Prime 216317 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (1319, 1)]) (.cons p2 (.cons p41 (.cons p1319 .nil))) (by decide +kernel)
private theorem p11261030387 : Nat.Prime 11261030387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (26029, 1), (216317, 1)]) (.cons p2 (.cons p26029 (.cons p216317 .nil))) (by decide +kernel)
private theorem row26528 : Covered 26528 26529 :=
  one (certified_pair (j:=26528) (d:=465) p11261029457 p11261030387 (by decide +kernel))
private theorem p10831 : Nat.Prime 10831 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p173297 : Nat.Prime 173297 :=
  certified_prime (a:=3) (f:=[(2, 4), (10831, 1)]) (.cons p2 (.cons p10831 .nil)) (by decide +kernel)
private theorem p11261878843 : Nat.Prime 11261878843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (10831, 1), (173297, 1)]) (.cons p2 (.cons p3 (.cons p10831 (.cons p173297 .nil)))) (by decide +kernel)
private theorem p209953 : Nat.Prime 209953 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 8)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11261878921 : Nat.Prime 11261878921 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (149, 1), (209953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p209953 .nil))))) (by decide +kernel)
private theorem row26529 : Covered 26529 26530 :=
  one (certified_pair (j:=26529) (d:=39) p11261878843 p11261878921 (by decide +kernel))
private theorem p11262727871 : Nat.Prime 11262727871 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (71, 1), (163, 1), (307, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p163 (.cons p307 (.cons p317 .nil)))))) (by decide +kernel)
private theorem p11262727877 : Nat.Prime 11262727877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47, 2), (1129, 2)]) (.cons p2 (.cons p47 (.cons p1129 .nil))) (by decide +kernel)
private theorem row26530 : Covered 26530 26531 :=
  one (certified_pair (j:=26530) (d:=3) p11262727871 p11262727877 (by decide +kernel))
private theorem p6967 : Nat.Prime 6967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p25261 : Nat.Prime 25261 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p421 .nil)))) (by decide +kernel)
private theorem p11263576769 : Nat.Prime 11263576769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (6967, 1), (25261, 1)]) (.cons p2 (.cons p6967 (.cons p25261 .nil))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p443413 : Nat.Prime 443413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (109, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p113 .nil)))) (by decide +kernel)
private theorem p11263577027 : Nat.Prime 11263577027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (977, 1), (443413, 1)]) (.cons p2 (.cons p13 (.cons p977 (.cons p443413 .nil)))) (by decide +kernel)
private theorem row26531 : Covered 26531 26532 :=
  one (certified_pair (j:=26531) (d:=129) p11263576769 p11263577027 (by decide +kernel))
private theorem p447001 : Nat.Prime 447001 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 3), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p17880041 : Nat.Prime 17880041 :=
  certified_prime (a:=19) (f:=[(2, 3), (5, 1), (447001, 1)]) (.cons p2 (.cons p5 (.cons p447001 .nil))) (by decide +kernel)
private theorem p11264425831 : Nat.Prime 11264425831 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (17880041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17880041 .nil))))) (by decide +kernel)
private theorem p25370329 : Nat.Prime 25370329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (239, 1), (4423, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p4423 .nil)))) (by decide +kernel)
private theorem p11264426077 : Nat.Prime 11264426077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (25370329, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p25370329 .nil)))) (by decide +kernel)
private theorem row26532 : Covered 26532 26533 :=
  one (certified_pair (j:=26532) (d:=123) p11264425831 p11264426077 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p11265274913 : Nat.Prime 11265274913 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (167, 1), (827, 1), (2549, 1)]) (.cons p2 (.cons p167 (.cons p827 (.cons p2549 .nil)))) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p383303 : Nat.Prime 383303 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (4457, 1)]) (.cons p2 (.cons p43 (.cons p4457 .nil))) (by decide +kernel)
private theorem p11265275171 : Nat.Prime 11265275171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (2939, 1), (383303, 1)]) (.cons p2 (.cons p5 (.cons p2939 (.cons p383303 .nil)))) (by decide +kernel)
private theorem row26533 : Covered 26533 26534 :=
  one (certified_pair (j:=26533) (d:=129) p11265274913 p11265275171 (by decide +kernel))
private theorem p677947 : Nat.Prime 677947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p1097 .nil)))) (by decide +kernel)
private theorem p11266123247 : Nat.Prime 11266123247 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (1187, 1), (677947, 1)]) (.cons p2 (.cons p7 (.cons p1187 (.cons p677947 .nil)))) (by decide +kernel)
private theorem p9931 : Nat.Prime 9931 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 .nil)))) (by decide +kernel)
private theorem p7845491 : Nat.Prime 7845491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (9931, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p9931 .nil)))) (by decide +kernel)
private theorem p11266125077 : Nat.Prime 11266125077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (359, 1), (7845491, 1)]) (.cons p2 (.cons p359 (.cons p7845491 .nil))) (by decide +kernel)
private theorem row26534 : Covered 26534 26535 :=
  one (certified_pair (j:=26534) (d:=915) p11266123247 p11266125077 (by decide +kernel))
private theorem p11266973257 : Nat.Prime 11266973257 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (1151, 1), (5297, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1151 (.cons p5297 .nil)))))) (by decide +kernel)
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p8311 : Nat.Prime 8311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p11266973371 : Nat.Prime 11266973371 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (5021, 1), (8311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5021 (.cons p8311 .nil))))) (by decide +kernel)
private theorem row26535 : Covered 26535 26536 :=
  one (certified_pair (j:=26535) (d:=57) p11266973257 p11266973371 (by decide +kernel))
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p57193 : Nat.Prime 57193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p2383 .nil))) (by decide +kernel)
private theorem p49253 : Nat.Prime 49253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1759, 1)]) (.cons p2 (.cons p7 (.cons p1759 .nil))) (by decide +kernel)
private theorem p98507 : Nat.Prime 98507 :=
  certified_prime (a:=2) (f:=[(2, 1), (49253, 1)]) (.cons p2 (.cons p49253 .nil)) (by decide +kernel)
private theorem p11267821703 : Nat.Prime 11267821703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (57193, 1), (98507, 1)]) (.cons p2 (.cons p57193 (.cons p98507 .nil))) (by decide +kernel)
private theorem p15217 : Nat.Prime 15217 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p16829 : Nat.Prime 16829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (601, 1)]) (.cons p2 (.cons p7 (.cons p601 .nil))) (by decide +kernel)
private theorem p11267823293 : Nat.Prime 11267823293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (15217, 1), (16829, 1)]) (.cons p2 (.cons p11 (.cons p15217 (.cons p16829 .nil)))) (by decide +kernel)
private theorem row26536 : Covered 26536 26537 :=
  one (certified_pair (j:=26536) (d:=795) p11267821703 p11267823293 (by decide +kernel))
private theorem p18329 : Nat.Prime 18329 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p9714371 : Nat.Prime 9714371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (53, 1), (18329, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p18329 .nil)))) (by decide +kernel)
private theorem p19428743 : Nat.Prime 19428743 :=
  certified_prime (a:=5) (f:=[(2, 1), (9714371, 1)]) (.cons p2 (.cons p9714371 .nil)) (by decide +kernel)
private theorem p38857487 : Nat.Prime 38857487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19428743, 1)]) (.cons p2 (.cons p19428743 .nil)) (by decide +kernel)
private theorem p11268671231 : Nat.Prime 11268671231 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (29, 1), (38857487, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p38857487 .nil)))) (by decide +kernel)
private theorem p1290503 : Nat.Prime 1290503 :=
  certified_prime (a:=5) (f:=[(2, 1), (271, 1), (2381, 1)]) (.cons p2 (.cons p271 (.cons p2381 .nil))) (by decide +kernel)
private theorem p11268672197 : Nat.Prime 11268672197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (59, 1), (1290503, 1)]) (.cons p2 (.cons p37 (.cons p59 (.cons p1290503 .nil)))) (by decide +kernel)
private theorem row26537 : Covered 26537 26538 :=
  one (certified_pair (j:=26537) (d:=483) p11268671231 p11268672197 (by decide +kernel))
private theorem p7963 : Nat.Prime 7963 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p414077 : Nat.Prime 414077 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (7963, 1)]) (.cons p2 (.cons p13 (.cons p7963 .nil))) (by decide +kernel)
private theorem p9937849 : Nat.Prime 9937849 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (414077, 1)]) (.cons p2 (.cons p3 (.cons p414077 .nil))) (by decide +kernel)
private theorem p11269520767 : Nat.Prime 11269520767 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 4), (7, 1), (9937849, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9937849 .nil)))) (by decide +kernel)
private theorem p9293 : Nat.Prime 9293 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (101, 1)]) (.cons p2 (.cons p23 (.cons p101 .nil))) (by decide +kernel)
private theorem p18587 : Nat.Prime 18587 :=
  certified_prime (a:=2) (f:=[(2, 1), (9293, 1)]) (.cons p2 (.cons p9293 .nil)) (by decide +kernel)
private theorem p939126763 : Nat.Prime 939126763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (401, 1), (18587, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p401 (.cons p18587 .nil))))) (by decide +kernel)
private theorem p11269521157 : Nat.Prime 11269521157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (939126763, 1)]) (.cons p2 (.cons p3 (.cons p939126763 .nil))) (by decide +kernel)
private theorem row26538 : Covered 26538 26539 :=
  one (certified_pair (j:=26538) (d:=195) p11269520767 p11269521157 (by decide +kernel))
private theorem p59791 : Nat.Prime 59791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1993 .nil)))) (by decide +kernel)
private theorem p2152477 : Nat.Prime 2152477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (59791, 1)]) (.cons p2 (.cons p3 (.cons p59791 .nil))) (by decide +kernel)
private theorem p11270369573 : Nat.Prime 11270369573 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (17, 1), (2152477, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p2152477 .nil))))) (by decide +kernel)
private theorem p6857 : Nat.Prime 6857 :=
  certified_prime (a:=3) (f:=[(2, 3), (857, 1)]) (.cons p2 (.cons p857 .nil)) (by decide +kernel)
private theorem p164363 : Nat.Prime 164363 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (241, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p241 .nil)))) (by decide +kernel)
private theorem p11270370911 : Nat.Prime 11270370911 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (6857, 1), (164363, 1)]) (.cons p2 (.cons p5 (.cons p6857 (.cons p164363 .nil)))) (by decide +kernel)
private theorem row26539 : Covered 26539 26540 :=
  one (certified_pair (j:=26539) (d:=669) p11270369573 p11270370911 (by decide +kernel))
private theorem p15413 : Nat.Prime 15413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3853, 1)]) (.cons p2 (.cons p3853 .nil)) (by decide +kernel)
private theorem p281780467 : Nat.Prime 281780467 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (277, 1), (15413, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p277 (.cons p15413 .nil))))) (by decide +kernel)
private theorem p11271218681 : Nat.Prime 11271218681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (281780467, 1)]) (.cons p2 (.cons p5 (.cons p281780467 .nil))) (by decide +kernel)
private theorem p388931 : Nat.Prime 388931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (23, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p89 .nil))))) (by decide +kernel)
private theorem p245026531 : Nat.Prime 245026531 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (388931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p388931 .nil))))) (by decide +kernel)
private theorem p11271220427 : Nat.Prime 11271220427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (245026531, 1)]) (.cons p2 (.cons p23 (.cons p245026531 .nil))) (by decide +kernel)
private theorem row26540 : Covered 26540 26541 :=
  one (certified_pair (j:=26540) (d:=873) p11271218681 p11271220427 (by decide +kernel))
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p11272067839 : Nat.Prime 11272067839 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (17, 1), (23, 1), (149, 1), (3583, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p149 (.cons p3583 .nil)))))) (by decide +kernel)
private theorem p26849 : Nat.Prime 26849 :=
  certified_prime (a:=3) (f:=[(2, 5), (839, 1)]) (.cons p2 (.cons p839 .nil)) (by decide +kernel)
private theorem p19170187 : Nat.Prime 19170187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (26849, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p26849 .nil))))) (by decide +kernel)
private theorem p11272069957 : Nat.Prime 11272069957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (19170187, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19170187 .nil)))) (by decide +kernel)
private theorem row26541 : Covered 26541 26542 :=
  one (certified_pair (j:=26541) (d:=1059) p11272067839 p11272069957 (by decide +kernel))
private theorem p3369073 : Nat.Prime 3369073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (37, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p271 .nil))))) (by decide +kernel)
private theorem p11272918259 : Nat.Prime 11272918259 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (239, 1), (3369073, 1)]) (.cons p2 (.cons p7 (.cons p239 (.cons p3369073 .nil)))) (by decide +kernel)
private theorem p11083 : Nat.Prime 11083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p1847 .nil))) (by decide +kernel)
private theorem p11272918289 : Nat.Prime 11272918289 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (151, 1), (421, 1), (11083, 1)]) (.cons p2 (.cons p151 (.cons p421 (.cons p11083 .nil)))) (by decide +kernel)
private theorem row26542 : Covered 26542 26543 :=
  one (certified_pair (j:=26542) (d:=15) p11272918259 p11272918289 (by decide +kernel))
private theorem p11273767541 : Nat.Prime 11273767541 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (37, 1), (41, 1), (109, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p41 (.cons p109 (.cons p487 .nil))))))) (by decide +kernel)
private theorem p5309 : Nat.Prime 5309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1327, 1)]) (.cons p2 (.cons p1327 .nil)) (by decide +kernel)
private theorem p80526913 : Nat.Prime 80526913 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (79, 1), (5309, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p5309 .nil)))) (by decide +kernel)
private theorem p5636883911 : Nat.Prime 5636883911 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (80526913, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p80526913 .nil)))) (by decide +kernel)
private theorem p11273767823 : Nat.Prime 11273767823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5636883911, 1)]) (.cons p2 (.cons p5636883911 .nil)) (by decide +kernel)
private theorem row26543 : Covered 26543 26544 :=
  one (certified_pair (j:=26543) (d:=141) p11273767541 p11273767823 (by decide +kernel))
private theorem p234887839 : Nat.Prime 234887839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (53, 1), (167, 1), (4423, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p167 (.cons p4423 .nil))))) (by decide +kernel)
private theorem p11274616273 : Nat.Prime 11274616273 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (234887839, 1)]) (.cons p2 (.cons p3 (.cons p234887839 .nil))) (by decide +kernel)
private theorem p11274617971 : Nat.Prime 11274617971 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (29, 1), (56101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p56101 .nil))))))) (by decide +kernel)
private theorem row26544 : Covered 26544 26545 :=
  one (certified_pair (j:=26544) (d:=849) p11274616273 p11274617971 (by decide +kernel))
private theorem p95554801 : Nat.Prime 95554801 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 2), (11, 1), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p11275466519 : Nat.Prime 11275466519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (59, 1), (95554801, 1)]) (.cons p2 (.cons p59 (.cons p95554801 .nil))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p16073 : Nat.Prime 16073 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p11275466669 : Nat.Prime 11275466669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (83, 1), (2113, 1), (16073, 1)]) (.cons p2 (.cons p83 (.cons p2113 (.cons p16073 .nil)))) (by decide +kernel)
private theorem row26545 : Covered 26545 26546 :=
  one (certified_pair (j:=26545) (d:=75) p11275466519 p11275466669 (by decide +kernel))
private theorem p506573 : Nat.Prime 506573 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (397, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p397 .nil)))) (by decide +kernel)
private theorem p15197191 : Nat.Prime 15197191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (506573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p506573 .nil)))) (by decide +kernel)
private theorem p11276315723 : Nat.Prime 11276315723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (15197191, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p15197191 .nil)))) (by decide +kernel)
private theorem p23890501 : Nat.Prime 23890501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 3), (5309, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5309 .nil)))) (by decide +kernel)
private theorem p11276316473 : Nat.Prime 11276316473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (59, 1), (23890501, 1)]) (.cons p2 (.cons p59 (.cons p23890501 .nil))) (by decide +kernel)
private theorem row26546 : Covered 26546 26547 :=
  one (certified_pair (j:=26546) (d:=375) p11276315723 p11276316473 (by decide +kernel))
private theorem p75641 : Nat.Prime 75641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p61 .nil)))) (by decide +kernel)
private theorem p11277165409 : Nat.Prime 11277165409 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 1), (1553, 1), (75641, 1)]) (.cons p2 (.cons p3 (.cons p1553 (.cons p75641 .nil)))) (by decide +kernel)
private theorem p88997 : Nat.Prime 88997 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1171, 1)]) (.cons p2 (.cons p19 (.cons p1171 .nil))) (by decide +kernel)
private theorem p11277165859 : Nat.Prime 11277165859 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (431, 1), (88997, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p431 (.cons p88997 .nil))))) (by decide +kernel)
private theorem row26547 : Covered 26547 26548 :=
  one (certified_pair (j:=26547) (d:=225) p11277165409 p11277165859 (by decide +kernel))
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p286987 : Nat.Prime 286987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (6833, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6833 .nil)))) (by decide +kernel)
private theorem p11278015127 : Nat.Prime 11278015127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (401, 1), (286987, 1)]) (.cons p2 (.cons p7 (.cons p401 (.cons p286987 .nil)))) (by decide +kernel)
private theorem p93139 : Nat.Prime 93139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p256318529 : Nat.Prime 256318529 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1), (93139, 1)]) (.cons p2 (.cons p43 (.cons p93139 .nil))) (by decide +kernel)
private theorem p11278015277 : Nat.Prime 11278015277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (256318529, 1)]) (.cons p2 (.cons p11 (.cons p256318529 .nil))) (by decide +kernel)
private theorem row26548 : Covered 26548 26549 :=
  one (certified_pair (j:=26548) (d:=75) p11278015127 p11278015277 (by decide +kernel))
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p11278864511 : Nat.Prime 11278864511 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (479, 1), (599, 1), (3931, 1)]) (.cons p2 (.cons p5 (.cons p479 (.cons p599 (.cons p3931 .nil))))) (by decide +kernel)
private theorem p522073 : Nat.Prime 522073 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p11278865093 : Nat.Prime 11278865093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (491, 1), (522073, 1)]) (.cons p2 (.cons p11 (.cons p491 (.cons p522073 .nil)))) (by decide +kernel)
private theorem row26549 : Covered 26549 26550 :=
  one (certified_pair (j:=26549) (d:=291) p11278864511 p11278865093 (by decide +kernel))
private theorem p12965189 : Nat.Prime 12965189 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 2), (1753, 1)]) (.cons p2 (.cons p43 (.cons p1753 .nil))) (by decide +kernel)
private theorem p11279714431 : Nat.Prime 11279714431 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (12965189, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p12965189 .nil))))) (by decide +kernel)
private theorem p11279714437 : Nat.Prime 11279714437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (31, 2), (571, 2)]) (.cons p2 (.cons p3 (.cons p31 (.cons p571 .nil)))) (by decide +kernel)
private theorem row26550 : Covered 26550 26551 :=
  one (certified_pair (j:=26550) (d:=3) p11279714431 p11279714437 (by decide +kernel))
private theorem p11280563837 : Nat.Prime 11280563837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (61, 1), (569, 1), (2621, 1)]) (.cons p2 (.cons p31 (.cons p61 (.cons p569 (.cons p2621 .nil))))) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p70979 : Nat.Prime 70979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1543, 1)]) (.cons p2 (.cons p23 (.cons p1543 .nil))) (by decide +kernel)
private theorem p851749 : Nat.Prime 851749 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (70979, 1)]) (.cons p2 (.cons p3 (.cons p70979 .nil))) (by decide +kernel)
private theorem p18738479 : Nat.Prime 18738479 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (851749, 1)]) (.cons p2 (.cons p11 (.cons p851749 .nil))) (by decide +kernel)
private theorem p11280564359 : Nat.Prime 11280564359 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (43, 1), (18738479, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p18738479 .nil)))) (by decide +kernel)
private theorem row26551 : Covered 26551 26552 :=
  one (certified_pair (j:=26551) (d:=261) p11280563837 p11280564359 (by decide +kernel))
private theorem p15269 : Nat.Prime 15269 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (347, 1)]) (.cons p2 (.cons p11 (.cons p347 .nil))) (by decide +kernel)
private theorem p30539 : Nat.Prime 30539 :=
  certified_prime (a:=2) (f:=[(2, 1), (15269, 1)]) (.cons p2 (.cons p15269 .nil)) (by decide +kernel)
private theorem p11281411991 : Nat.Prime 11281411991 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (41, 1), (53, 1), (30539, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p53 (.cons p30539 .nil)))))) (by decide +kernel)
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p8012369 : Nat.Prime 8012369 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (5503, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p5503 .nil)))) (by decide +kernel)
private theorem p256395809 : Nat.Prime 256395809 :=
  certified_prime (a:=3) (f:=[(2, 5), (8012369, 1)]) (.cons p2 (.cons p8012369 .nil)) (by decide +kernel)
private theorem p11281415597 : Nat.Prime 11281415597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (256395809, 1)]) (.cons p2 (.cons p11 (.cons p256395809 .nil))) (by decide +kernel)
private theorem row26552 : Covered 26552 26553 :=
  one (certified_pair (j:=26552) (d:=1803) p11281411991 p11281415597 (by decide +kernel))
private theorem p163853 : Nat.Prime 163853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (137, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p137 .nil)))) (by decide +kernel)
private theorem p49483607 : Nat.Prime 49483607 :=
  certified_prime (a:=5) (f:=[(2, 1), (151, 1), (163853, 1)]) (.cons p2 (.cons p151 (.cons p163853 .nil))) (by decide +kernel)
private theorem p1880377067 : Nat.Prime 1880377067 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (49483607, 1)]) (.cons p2 (.cons p19 (.cons p49483607 .nil))) (by decide +kernel)
private theorem p11282262403 : Nat.Prime 11282262403 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1880377067, 1)]) (.cons p2 (.cons p3 (.cons p1880377067 .nil))) (by decide +kernel)
private theorem p3917453 : Nat.Prime 3917453 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (11, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p79 .nil))))) (by decide +kernel)
private theorem p11282264641 : Nat.Prime 11282264641 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 6), (3, 2), (5, 1), (3917453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3917453 .nil)))) (by decide +kernel)
private theorem row26553 : Covered 26553 26554 :=
  one (certified_pair (j:=26553) (d:=1119) p11282262403 p11282264641 (by decide +kernel))
private theorem p8849 : Nat.Prime 8849 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p12158527 : Nat.Prime 12158527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (229, 1), (8849, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p8849 .nil)))) (by decide +kernel)
private theorem p11283113057 : Nat.Prime 11283113057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (29, 1), (12158527, 1)]) (.cons p2 (.cons p29 (.cons p12158527 .nil))) (by decide +kernel)
private theorem p11283113507 : Nat.Prime 11283113507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (113, 1), (149, 1), (151, 1), (317, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p149 (.cons p151 (.cons p317 .nil)))))) (by decide +kernel)
private theorem row26554 : Covered 26554 26555 :=
  one (certified_pair (j:=26554) (d:=225) p11283113057 p11283113507 (by decide +kernel))
private theorem p11283963011 : Nat.Prime 11283963011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (19, 1), (41, 1), (139, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p41 (.cons p139 (.cons p613 .nil))))))) (by decide +kernel)
private theorem p4801 : Nat.Prime 4801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11283963137 : Nat.Prime 11283963137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (4801, 1), (9181, 1)]) (.cons p2 (.cons p4801 (.cons p9181 .nil))) (by decide +kernel)
private theorem row26555 : Covered 26555 26556 :=
  one (certified_pair (j:=26555) (d:=63) p11283963011 p11283963137 (by decide +kernel))
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p935257 : Nat.Prime 935257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p293 .nil))))) (by decide +kernel)
private theorem p11284810963 : Nat.Prime 11284810963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2011, 1), (935257, 1)]) (.cons p2 (.cons p3 (.cons p2011 (.cons p935257 .nil)))) (by decide +kernel)
private theorem p3984751 : Nat.Prime 3984751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p11284814833 : Nat.Prime 11284814833 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (59, 1), (3984751, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p3984751 .nil)))) (by decide +kernel)
private theorem row26556 : Covered 26556 26557 :=
  one (certified_pair (j:=26556) (d:=1935) p11284810963 p11284814833 (by decide +kernel))
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p8039 : Nat.Prime 8039 :=
  certified_prime (a:=11) (f:=[(2, 1), (4019, 1)]) (.cons p2 (.cons p4019 .nil)) (by decide +kernel)
private theorem p11285662697 : Nat.Prime 11285662697 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (7, 1), (11, 1), (43, 1), (53, 1), (8039, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 (.cons p53 (.cons p8039 .nil)))))) (by decide +kernel)
private theorem p1128566281 : Nat.Prime 1128566281 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (89, 1), (251, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p251 (.cons p421 .nil)))))) (by decide +kernel)
private theorem p11285662811 : Nat.Prime 11285662811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1128566281, 1)]) (.cons p2 (.cons p5 (.cons p1128566281 .nil))) (by decide +kernel)
private theorem row26557 : Covered 26557 26558 :=
  one (certified_pair (j:=26557) (d:=57) p11285662697 p11285662811 (by decide +kernel))
private theorem p407573 : Nat.Prime 407573 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (59, 1), (157, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p157 .nil)))) (by decide +kernel)
private theorem p11286511517 : Nat.Prime 11286511517 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (23, 1), (43, 1), (407573, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p43 (.cons p407573 .nil))))) (by decide +kernel)
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p513023353 : Nat.Prime 513023353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (137, 1), (4217, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p137 (.cons p4217 .nil))))) (by decide +kernel)
private theorem p11286513767 : Nat.Prime 11286513767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (513023353, 1)]) (.cons p2 (.cons p11 (.cons p513023353 .nil))) (by decide +kernel)
private theorem row26558 : Covered 26558 26559 :=
  one (certified_pair (j:=26558) (d:=1125) p11286511517 p11286513767 (by decide +kernel))
private theorem p11287362451 : Nat.Prime 11287362451 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (13, 1), (37, 1), (22349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p37 (.cons p22349 .nil))))))) (by decide +kernel)
private theorem p15241 : Nat.Prime 15241 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p11287362673 : Nat.Prime 11287362673 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 2), (37, 1), (139, 1), (15241, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p139 (.cons p15241 .nil))))) (by decide +kernel)
private theorem row26559 : Covered 26559 26560 :=
  one (certified_pair (j:=26559) (d:=111) p11287362451 p11287362673 (by decide +kernel))
private theorem p5669 : Nat.Prime 5669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p109 .nil))) (by decide +kernel)
private theorem p113381 : Nat.Prime 113381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5669, 1)]) (.cons p2 (.cons p5 (.cons p5669 .nil))) (by decide +kernel)
private theorem p11288212361 : Nat.Prime 11288212361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (131, 1), (113381, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p131 (.cons p113381 .nil))))) (by decide +kernel)
private theorem p26561 : Nat.Prime 26561 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p83 .nil))) (by decide +kernel)
private theorem p74264557 : Nat.Prime 74264557 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (233, 1), (26561, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p26561 .nil)))) (by decide +kernel)
private theorem p5644106333 : Nat.Prime 5644106333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (74264557, 1)]) (.cons p2 (.cons p19 (.cons p74264557 .nil))) (by decide +kernel)
private theorem p11288212667 : Nat.Prime 11288212667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5644106333, 1)]) (.cons p2 (.cons p5644106333 .nil)) (by decide +kernel)
private theorem row26560 : Covered 26560 26561 :=
  one (certified_pair (j:=26560) (d:=153) p11288212361 p11288212667 (by decide +kernel))
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p11289062219 : Nat.Prime 11289062219 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (137, 1), (1621, 1), (3631, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p1621 (.cons p3631 .nil))))) (by decide +kernel)
private theorem p30676801 : Nat.Prime 30676801 :=
  certified_prime (a:=34) (f:=[(2, 6), (3, 1), (5, 2), (7, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p1411132847 : Nat.Prime 1411132847 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (30676801, 1)]) (.cons p2 (.cons p23 (.cons p30676801 .nil))) (by decide +kernel)
private theorem p11289062777 : Nat.Prime 11289062777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1411132847, 1)]) (.cons p2 (.cons p1411132847 .nil)) (by decide +kernel)
private theorem row26561 : Covered 26561 26562 :=
  one (certified_pair (j:=26561) (d:=279) p11289062219 p11289062777 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p326449 : Nat.Prime 326449 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (2267, 1)]) (.cons p2 (.cons p3 (.cons p2267 .nil))) (by decide +kernel)
private theorem p11289912217 : Nat.Prime 11289912217 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (131, 1), (326449, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 (.cons p326449 .nil))))) (by decide +kernel)
private theorem p34211857 : Nat.Prime 34211857 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (23, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 (.cons p233 .nil)))))) (by decide +kernel)
private theorem p11289912811 : Nat.Prime 11289912811 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (34211857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p34211857 .nil))))) (by decide +kernel)
private theorem row26562 : Covered 26562 26563 :=
  one (certified_pair (j:=26562) (d:=297) p11289912217 p11289912811 (by decide +kernel))
private theorem p426163 : Nat.Prime 426163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (587, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p587 .nil)))) (by decide +kernel)
private theorem p11290762523 : Nat.Prime 11290762523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (1019, 1), (426163, 1)]) (.cons p2 (.cons p13 (.cons p1019 (.cons p426163 .nil)))) (by decide +kernel)
private theorem p11290762601 : Nat.Prime 11290762601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (13, 1), (2017, 1), (2153, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2017 (.cons p2153 .nil))))) (by decide +kernel)
private theorem row26563 : Covered 26563 26564 :=
  one (certified_pair (j:=26563) (d:=39) p11290762523 p11290762601 (by decide +kernel))
private theorem p14461 : Nat.Prime 14461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p11291611553 : Nat.Prime 11291611553 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (13, 1), (1877, 1), (14461, 1)]) (.cons p2 (.cons p13 (.cons p1877 (.cons p14461 .nil)))) (by decide +kernel)
private theorem p67789 : Nat.Prime 67789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p11291613731 : Nat.Prime 11291613731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (16657, 1), (67789, 1)]) (.cons p2 (.cons p5 (.cons p16657 (.cons p67789 .nil)))) (by decide +kernel)
private theorem row26564 : Covered 26564 26565 :=
  one (certified_pair (j:=26564) (d:=1089) p11291611553 p11291613731 (by decide +kernel))
private theorem p24611 : Nat.Prime 24611 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p11292462019 : Nat.Prime 11292462019 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (29, 1), (293, 1), (24611, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p293 (.cons p24611 .nil))))) (by decide +kernel)
private theorem p62971 : Nat.Prime 62971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p11292463489 : Nat.Prime 11292463489 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 7), (3, 1), (467, 1), (62971, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p62971 .nil)))) (by decide +kernel)
private theorem row26565 : Covered 26565 26566 :=
  one (certified_pair (j:=26565) (d:=735) p11292462019 p11292463489 (by decide +kernel))
private theorem p46229 : Nat.Prime 46229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p92459 : Nat.Prime 92459 :=
  certified_prime (a:=2) (f:=[(2, 1), (46229, 1)]) (.cons p2 (.cons p46229 .nil)) (by decide +kernel)
private theorem p11293312097 : Nat.Prime 11293312097 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (347, 1), (92459, 1)]) (.cons p2 (.cons p11 (.cons p347 (.cons p92459 .nil)))) (by decide +kernel)
private theorem p8231 : Nat.Prime 8231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p823 .nil))) (by decide +kernel)
private theorem p98773 : Nat.Prime 98773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8231, 1)]) (.cons p2 (.cons p3 (.cons p8231 .nil))) (by decide +kernel)
private theorem p3555829 : Nat.Prime 3555829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (98773, 1)]) (.cons p2 (.cons p3 (.cons p98773 .nil))) (by decide +kernel)
private theorem p14223317 : Nat.Prime 14223317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3555829, 1)]) (.cons p2 (.cons p3555829 .nil)) (by decide +kernel)
private theorem p11293313699 : Nat.Prime 11293313699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (397, 1), (14223317, 1)]) (.cons p2 (.cons p397 (.cons p14223317 .nil))) (by decide +kernel)
private theorem row26566 : Covered 26566 26567 :=
  one (certified_pair (j:=26566) (d:=801) p11293312097 p11293313699 (by decide +kernel))
private theorem p5110481 : Nat.Prime 5110481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (127, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p503 .nil)))) (by decide +kernel)
private theorem p11294163011 : Nat.Prime 11294163011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (17, 1), (5110481, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p5110481 .nil))))) (by decide +kernel)
private theorem p176471299 : Nat.Prime 176471299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (41, 1), (163, 2)]) (.cons p2 (.cons p3 (.cons p41 (.cons p163 .nil)))) (by decide +kernel)
private theorem p11294163137 : Nat.Prime 11294163137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (176471299, 1)]) (.cons p2 (.cons p176471299 .nil)) (by decide +kernel)
private theorem row26567 : Covered 26567 26568 :=
  one (certified_pair (j:=26567) (d:=63) p11294163011 p11294163137 (by decide +kernel))
private theorem p627500737 : Nat.Prime 627500737 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (17, 1), (41, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p521 .nil))))) (by decide +kernel)
private theorem p11295013267 : Nat.Prime 11295013267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (627500737, 1)]) (.cons p2 (.cons p3 (.cons p627500737 .nil))) (by decide +kernel)
private theorem p26407 : Nat.Prime 26407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p11295013297 : Nat.Prime 11295013297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (67, 1), (26407, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p67 (.cons p26407 .nil)))))) (by decide +kernel)
private theorem row26568 : Covered 26568 26569 :=
  one (certified_pair (j:=26568) (d:=15) p11295013267 p11295013297 (by decide +kernel))
private theorem p27953 : Nat.Prime 27953 :=
  certified_prime (a:=3) (f:=[(2, 4), (1747, 1)]) (.cons p2 (.cons p1747 .nil)) (by decide +kernel)
private theorem p11295863207 : Nat.Prime 11295863207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (97, 1), (2083, 1), (27953, 1)]) (.cons p2 (.cons p97 (.cons p2083 (.cons p27953 .nil)))) (by decide +kernel)
private theorem p27960059 : Nat.Prime 27960059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (257, 1), (409, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p257 (.cons p409 .nil))))) (by decide +kernel)
private theorem p11295863837 : Nat.Prime 11295863837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (101, 1), (27960059, 1)]) (.cons p2 (.cons p101 (.cons p27960059 .nil))) (by decide +kernel)
private theorem row26569 : Covered 26569 26570 :=
  one (certified_pair (j:=26569) (d:=315) p11295863207 p11295863837 (by decide +kernel))
private theorem p21221 : Nat.Prime 21221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1061, 1)]) (.cons p2 (.cons p5 (.cons p1061 .nil))) (by decide +kernel)
private theorem p42443 : Nat.Prime 42443 :=
  certified_prime (a:=2) (f:=[(2, 1), (21221, 1)]) (.cons p2 (.cons p21221 .nil)) (by decide +kernel)
private theorem p11296713767 : Nat.Prime 11296713767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (29, 1), (353, 1), (42443, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p353 (.cons p42443 .nil))))) (by decide +kernel)
private theorem p11527259 : Nat.Prime 11527259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (197, 1), (1721, 1)]) (.cons p2 (.cons p17 (.cons p197 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p11296713821 : Nat.Prime 11296713821 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (11527259, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11527259 .nil)))) (by decide +kernel)
private theorem row26570 : Covered 26570 26571 :=
  one (certified_pair (j:=26570) (d:=27) p11296713767 p11296713821 (by decide +kernel))
private theorem p24453601 : Nat.Prime 24453601 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 2), (23, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p443 .nil))))) (by decide +kernel)
private theorem p11297563663 : Nat.Prime 11297563663 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (24453601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p24453601 .nil))))) (by decide +kernel)
private theorem p15121 : Nat.Prime 15121 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p104607079 : Nat.Prime 104607079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1153, 1), (15121, 1)]) (.cons p2 (.cons p3 (.cons p1153 (.cons p15121 .nil)))) (by decide +kernel)
private theorem p11297564533 : Nat.Prime 11297564533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (104607079, 1)]) (.cons p2 (.cons p3 (.cons p104607079 .nil))) (by decide +kernel)
private theorem row26571 : Covered 26571 26572 :=
  one (certified_pair (j:=26571) (d:=435) p11297563663 p11297564533 (by decide +kernel))
private theorem p2181161 : Nat.Prime 2181161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (1759, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1759 .nil)))) (by decide +kernel)
private theorem p11298413981 : Nat.Prime 11298413981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (37, 1), (2181161, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p2181161 .nil))))) (by decide +kernel)
private theorem p15361 : Nat.Prime 15361 :=
  certified_prime (a:=7) (f:=[(2, 10), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11298414887 : Nat.Prime 11298414887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (67, 1), (499, 1), (15361, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p499 (.cons p15361 .nil))))) (by decide +kernel)
private theorem row26572 : Covered 26572 26573 :=
  one (certified_pair (j:=26572) (d:=453) p11298413981 p11298414887 (by decide +kernel))
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p11299264481 : Nat.Prime 11299264481 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (2657, 1), (3797, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2657 (.cons p3797 .nil))))) (by decide +kernel)
private theorem p5649632561 : Nat.Prime 5649632561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (13, 1), (479, 1), (1031, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p479 (.cons p1031 .nil)))))) (by decide +kernel)
private theorem p11299265123 : Nat.Prime 11299265123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5649632561, 1)]) (.cons p2 (.cons p5649632561 .nil)) (by decide +kernel)
private theorem row26573 : Covered 26573 26574 :=
  one (certified_pair (j:=26573) (d:=321) p11299264481 p11299265123 (by decide +kernel))
private theorem p1155431 : Nat.Prime 1155431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (227, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p227 (.cons p509 .nil)))) (by decide +kernel)
private theorem p11300115181 : Nat.Prime 11300115181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (163, 1), (1155431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p1155431 .nil))))) (by decide +kernel)
private theorem p108089 : Nat.Prime 108089 :=
  certified_prime (a:=6) (f:=[(2, 3), (59, 1), (229, 1)]) (.cons p2 (.cons p59 (.cons p229 .nil))) (by decide +kernel)
private theorem p216179 : Nat.Prime 216179 :=
  certified_prime (a:=2) (f:=[(2, 1), (108089, 1)]) (.cons p2 (.cons p108089 .nil)) (by decide +kernel)
private theorem p1729433 : Nat.Prime 1729433 :=
  certified_prime (a:=3) (f:=[(2, 3), (216179, 1)]) (.cons p2 (.cons p216179 .nil)) (by decide +kernel)
private theorem p11300115223 : Nat.Prime 11300115223 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (11, 2), (1729433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1729433 .nil)))) (by decide +kernel)
private theorem row26574 : Covered 26574 26575 :=
  one (certified_pair (j:=26574) (d:=21) p11300115181 p11300115223 (by decide +kernel))
private theorem p238921 : Nat.Prime 238921 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p181 .nil))))) (by decide +kernel)
private theorem p5256263 : Nat.Prime 5256263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (238921, 1)]) (.cons p2 (.cons p11 (.cons p238921 .nil))) (by decide +kernel)
private theorem p11300965451 : Nat.Prime 11300965451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (43, 1), (5256263, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p5256263 .nil)))) (by decide +kernel)
private theorem p11300965817 : Nat.Prime 11300965817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (89, 1), (1447, 1), (1567, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p1447 (.cons p1567 .nil))))) (by decide +kernel)
private theorem row26575 : Covered 26575 26576 :=
  one (certified_pair (j:=26575) (d:=183) p11300965451 p11300965817 (by decide +kernel))
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p5583901 : Nat.Prime 5583901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (2659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2659 .nil))))) (by decide +kernel)
private theorem p122845823 : Nat.Prime 122845823 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (5583901, 1)]) (.cons p2 (.cons p11 (.cons p5583901 .nil))) (by decide +kernel)
private theorem p11301815717 : Nat.Prime 11301815717 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (23, 1), (122845823, 1)]) (.cons p2 (.cons p23 (.cons p122845823 .nil))) (by decide +kernel)
private theorem p39733 : Nat.Prime 39733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p3734903 : Nat.Prime 3734903 :=
  certified_prime (a:=7) (f:=[(2, 1), (47, 1), (39733, 1)]) (.cons p2 (.cons p47 (.cons p39733 .nil))) (by decide +kernel)
private theorem p11301816479 : Nat.Prime 11301816479 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (17, 1), (89, 1), (3734903, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p3734903 .nil)))) (by decide +kernel)
private theorem row26576 : Covered 26576 26577 :=
  one (certified_pair (j:=26576) (d:=381) p11301815717 p11301816479 (by decide +kernel))
private theorem p11302666231 : Nat.Prime 11302666231 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (241, 1), (82279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p241 (.cons p82279 .nil)))))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p44851853 : Nat.Prime 44851853 :=
  certified_prime (a:=2) (f:=[(2, 2), (1483, 1), (7561, 1)]) (.cons p2 (.cons p1483 (.cons p7561 .nil))) (by decide +kernel)
private theorem p11302666957 : Nat.Prime 11302666957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (44851853, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p44851853 .nil)))) (by decide +kernel)
private theorem row26577 : Covered 26577 26578 :=
  one (certified_pair (j:=26577) (d:=363) p11302666231 p11302666957 (by decide +kernel))
private theorem p1548427 : Nat.Prime 1548427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p809 .nil))))) (by decide +kernel)
private theorem p11303517101 : Nat.Prime 11303517101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (73, 1), (1548427, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p1548427 .nil)))) (by decide +kernel)
private theorem p9898001 : Nat.Prime 9898001 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 3), (7, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p11303517143 : Nat.Prime 11303517143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (571, 1), (9898001, 1)]) (.cons p2 (.cons p571 (.cons p9898001 .nil))) (by decide +kernel)
private theorem row26578 : Covered 26578 26579 :=
  one (certified_pair (j:=26578) (d:=21) p11303517101 p11303517143 (by decide +kernel))
private theorem p2107451 : Nat.Prime 2107451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (113, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p373 .nil)))) (by decide +kernel)
private theorem p37934119 : Nat.Prime 37934119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2107451, 1)]) (.cons p2 (.cons p3 (.cons p2107451 .nil))) (by decide +kernel)
private theorem p11304367463 : Nat.Prime 11304367463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (149, 1), (37934119, 1)]) (.cons p2 (.cons p149 (.cons p37934119 .nil))) (by decide +kernel)
private theorem p16149097 : Nat.Prime 16149097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (211, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p11304367901 : Nat.Prime 11304367901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (16149097, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p16149097 .nil)))) (by decide +kernel)
private theorem row26579 : Covered 26579 26580 :=
  one (certified_pair (j:=26579) (d:=219) p11304367463 p11304367901 (by decide +kernel))
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p11305218187 : Nat.Prime 11305218187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (173, 1), (769, 1), (4721, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p769 (.cons p4721 .nil))))) (by decide +kernel)
private theorem p271499 : Nat.Prime 271499 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (31, 1), (151, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p151 .nil)))) (by decide +kernel)
private theorem p11305218361 : Nat.Prime 11305218361 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (347, 1), (271499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p347 (.cons p271499 .nil))))) (by decide +kernel)
private theorem row26580 : Covered 26580 26581 :=
  one (certified_pair (j:=26580) (d:=87) p11305218187 p11305218361 (by decide +kernel))
private theorem p9649 : Nat.Prime 9649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p173683 : Nat.Prime 173683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (9649, 1)]) (.cons p2 (.cons p3 (.cons p9649 .nil))) (by decide +kernel)
private theorem p71557397 : Nat.Prime 71557397 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (173683, 1)]) (.cons p2 (.cons p103 (.cons p173683 .nil))) (by decide +kernel)
private theorem p11306068727 : Nat.Prime 11306068727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (79, 1), (71557397, 1)]) (.cons p2 (.cons p79 (.cons p71557397 .nil))) (by decide +kernel)
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p11306069069 : Nat.Prime 11306069069 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (4517, 1), (89393, 1)]) (.cons p2 (.cons p7 (.cons p4517 (.cons p89393 .nil)))) (by decide +kernel)
private theorem row26581 : Covered 26581 26582 :=
  one (certified_pair (j:=26581) (d:=171) p11306068727 p11306069069 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p6498229 : Nat.Prime 6498229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (2591, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p2591 .nil))))) (by decide +kernel)
private theorem p1130691847 : Nat.Prime 1130691847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (6498229, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p6498229 .nil)))) (by decide +kernel)
private theorem p11306918471 : Nat.Prime 11306918471 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (1130691847, 1)]) (.cons p2 (.cons p5 (.cons p1130691847 .nil))) (by decide +kernel)
private theorem p19183 : Nat.Prime 19183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p139 .nil)))) (by decide +kernel)
private theorem p256975469 : Nat.Prime 256975469 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (197, 1), (19183, 1)]) (.cons p2 (.cons p17 (.cons p197 (.cons p19183 .nil)))) (by decide +kernel)
private theorem p11306920637 : Nat.Prime 11306920637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (256975469, 1)]) (.cons p2 (.cons p11 (.cons p256975469 .nil))) (by decide +kernel)
private theorem row26582 : Covered 26582 26583 :=
  one (certified_pair (j:=26582) (d:=1083) p11306918471 p11306920637 (by decide +kernel))
private theorem p19036649 : Nat.Prime 19036649 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (73, 1), (881, 1)]) (.cons p2 (.cons p37 (.cons p73 (.cons p881 .nil)))) (by decide +kernel)
private theorem p11307769507 : Nat.Prime 11307769507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (19036649, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19036649 .nil)))) (by decide +kernel)
private theorem p9439 : Nat.Prime 9439 :=
  certified_prime (a:=22) (f:=[(2, 1), (3, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p12479 : Nat.Prime 12479 :=
  certified_prime (a:=23) (f:=[(2, 1), (17, 1), (367, 1)]) (.cons p2 (.cons p17 (.cons p367 .nil))) (by decide +kernel)
private theorem p11307770977 : Nat.Prime 11307770977 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (9439, 1), (12479, 1)]) (.cons p2 (.cons p3 (.cons p9439 (.cons p12479 .nil)))) (by decide +kernel)
private theorem row26583 : Covered 26583 26584 :=
  one (certified_pair (j:=26583) (d:=735) p11307769507 p11307770977 (by decide +kernel))
private theorem p49787 : Nat.Prime 49787 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p73 .nil)))) (by decide +kernel)
private theorem p27581999 : Nat.Prime 27581999 :=
  certified_prime (a:=7) (f:=[(2, 1), (277, 1), (49787, 1)]) (.cons p2 (.cons p277 (.cons p49787 .nil))) (by decide +kernel)
private theorem p11308619591 : Nat.Prime 11308619591 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (41, 1), (27581999, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p27581999 .nil)))) (by decide +kernel)
private theorem p767831 : Nat.Prime 767831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (1567, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1567 .nil)))) (by decide +kernel)
private theorem p1535663 : Nat.Prime 1535663 :=
  certified_prime (a:=5) (f:=[(2, 1), (767831, 1)]) (.cons p2 (.cons p767831 .nil)) (by decide +kernel)
private theorem p11308622333 : Nat.Prime 11308622333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (263, 1), (1535663, 1)]) (.cons p2 (.cons p7 (.cons p263 (.cons p1535663 .nil)))) (by decide +kernel)
private theorem row26584 : Covered 26584 26585 :=
  one (certified_pair (j:=26584) (d:=1371) p11308619591 p11308622333 (by decide +kernel))
private theorem p26573 : Nat.Prime 26573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p4039097 : Nat.Prime 4039097 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (26573, 1)]) (.cons p2 (.cons p19 (.cons p26573 .nil))) (by decide +kernel)
private theorem p1413683951 : Nat.Prime 1413683951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (4039097, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4039097 .nil)))) (by decide +kernel)
private theorem p11309471609 : Nat.Prime 11309471609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1413683951, 1)]) (.cons p2 (.cons p1413683951 .nil)) (by decide +kernel)
private theorem p49789 : Nat.Prime 49789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p245858083 : Nat.Prime 245858083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (823, 1), (49789, 1)]) (.cons p2 (.cons p3 (.cons p823 (.cons p49789 .nil)))) (by decide +kernel)
private theorem p11309471819 : Nat.Prime 11309471819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (245858083, 1)]) (.cons p2 (.cons p23 (.cons p245858083 .nil))) (by decide +kernel)
private theorem row26585 : Covered 26585 26586 :=
  one (certified_pair (j:=26585) (d:=105) p11309471609 p11309471819 (by decide +kernel))
private theorem p11310322213 : Nat.Prime 11310322213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (3457, 1), (12983, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3457 (.cons p12983 .nil))))) (by decide +kernel)
private theorem p11310322783 : Nat.Prime 11310322783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (11, 2), (31, 1), (197, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p197 (.cons p2551 .nil)))))) (by decide +kernel)
private theorem row26586 : Covered 26586 26587 :=
  one (certified_pair (j:=26586) (d:=285) p11310322213 p11310322783 (by decide +kernel))
private theorem p1256797 : Nat.Prime 1256797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 6), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p1131117301 : Nat.Prime 1131117301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (1256797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1256797 .nil)))) (by decide +kernel)
private theorem p11311173011 : Nat.Prime 11311173011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1131117301, 1)]) (.cons p2 (.cons p5 (.cons p1131117301 .nil))) (by decide +kernel)
private theorem p244873 : Nat.Prime 244873 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (19, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p179 .nil)))) (by decide +kernel)
private theorem p11311173617 : Nat.Prime 11311173617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (2887, 1), (244873, 1)]) (.cons p2 (.cons p2887 (.cons p244873 .nil))) (by decide +kernel)
private theorem row26587 : Covered 26587 26588 :=
  one (certified_pair (j:=26587) (d:=303) p11311173011 p11311173617 (by decide +kernel))
private theorem p56560117 : Nat.Prime 56560117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (113, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p113 (.cons p787 .nil))))) (by decide +kernel)
private theorem p565601171 : Nat.Prime 565601171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (56560117, 1)]) (.cons p2 (.cons p5 (.cons p56560117 .nil))) (by decide +kernel)
private theorem p11312023421 : Nat.Prime 11312023421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (565601171, 1)]) (.cons p2 (.cons p5 (.cons p565601171 .nil))) (by decide +kernel)
private theorem p22259 : Nat.Prime 22259 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (359, 1)]) (.cons p2 (.cons p31 (.cons p359 .nil))) (by decide +kernel)
private theorem p10283659 : Nat.Prime 10283659 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (22259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p22259 .nil))))) (by decide +kernel)
private theorem p5656012451 : Nat.Prime 5656012451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (10283659, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p10283659 .nil)))) (by decide +kernel)
private theorem p11312024903 : Nat.Prime 11312024903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5656012451, 1)]) (.cons p2 (.cons p5656012451 .nil)) (by decide +kernel)
private theorem row26588 : Covered 26588 26589 :=
  one (certified_pair (j:=26588) (d:=741) p11312023421 p11312024903 (by decide +kernel))
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p4761311 : Nat.Prime 4761311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (193, 1), (2467, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p2467 .nil)))) (by decide +kernel)
private theorem p1885479157 : Nat.Prime 1885479157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (4761311, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4761311 .nil)))) (by decide +kernel)
private theorem p11312874943 : Nat.Prime 11312874943 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1885479157, 1)]) (.cons p2 (.cons p3 (.cons p1885479157 .nil))) (by decide +kernel)
private theorem p26935417 : Nat.Prime 26935417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (197, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p211 .nil)))) (by decide +kernel)
private theorem p11312875141 : Nat.Prime 11312875141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (26935417, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p26935417 .nil))))) (by decide +kernel)
private theorem row26589 : Covered 26589 26590 :=
  one (certified_pair (j:=26589) (d:=99) p11312874943 p11312875141 (by decide +kernel))
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p924173 : Nat.Prime 924173 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (31, 1), (257, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p257 .nil)))) (by decide +kernel)
private theorem p11313725867 : Nat.Prime 11313725867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6121, 1), (924173, 1)]) (.cons p2 (.cons p6121 (.cons p924173 .nil))) (by decide +kernel)
private theorem p9419 : Nat.Prime 9419 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (277, 1)]) (.cons p2 (.cons p17 (.cons p277 .nil))) (by decide +kernel)
private theorem p7507 : Nat.Prime 7507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p30029 : Nat.Prime 30029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7507, 1)]) (.cons p2 (.cons p7507 .nil)) (by decide +kernel)
private theorem p11313726041 : Nat.Prime 11313726041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (9419, 1), (30029, 1)]) (.cons p2 (.cons p5 (.cons p9419 (.cons p30029 .nil)))) (by decide +kernel)
private theorem row26590 : Covered 26590 26591 :=
  one (certified_pair (j:=26590) (d:=87) p11313725867 p11313726041 (by decide +kernel))
private theorem p195078907 : Nat.Prime 195078907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (113, 1), (8719, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 (.cons p8719 .nil))))) (by decide +kernel)
private theorem p11314576607 : Nat.Prime 11314576607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (195078907, 1)]) (.cons p2 (.cons p29 (.cons p195078907 .nil))) (by decide +kernel)
private theorem p166390841 : Nat.Prime 166390841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (89, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p89 (.cons p607 .nil)))))) (by decide +kernel)
private theorem p11314577189 : Nat.Prime 11314577189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (166390841, 1)]) (.cons p2 (.cons p17 (.cons p166390841 .nil))) (by decide +kernel)
private theorem row26591 : Covered 26591 26592 :=
  one (certified_pair (j:=26591) (d:=291) p11314576607 p11314577189 (by decide +kernel))
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p11315427649 : Nat.Prime 11315427649 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 6), (3, 1), (7, 1), (1657, 1), (5081, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1657 (.cons p5081 .nil))))) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p5639 : Nat.Prime 5639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2819, 1)]) (.cons p2 (.cons p2819 .nil)) (by decide +kernel)
private theorem p214283 : Nat.Prime 214283 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (5639, 1)]) (.cons p2 (.cons p19 (.cons p5639 .nil))) (by decide +kernel)
private theorem p11315428099 : Nat.Prime 11315428099 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (677, 1), (214283, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p677 (.cons p214283 .nil))))) (by decide +kernel)
private theorem row26592 : Covered 26592 26593 :=
  one (certified_pair (j:=26592) (d:=225) p11315427649 p11315428099 (by decide +kernel))
private theorem p26591 : Nat.Prime 26591 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (2659, 1)]) (.cons p2 (.cons p5 (.cons p2659 .nil))) (by decide +kernel)
private theorem p64297039 : Nat.Prime 64297039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (31, 1), (26591, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p26591 .nil))))) (by decide +kernel)
private theorem p1414534859 : Nat.Prime 1414534859 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (64297039, 1)]) (.cons p2 (.cons p11 (.cons p64297039 .nil))) (by decide +kernel)
private theorem p11316278873 : Nat.Prime 11316278873 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1414534859, 1)]) (.cons p2 (.cons p1414534859 .nil)) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p155593 : Nat.Prime 155593 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p11316278891 : Nat.Prime 11316278891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (1039, 1), (155593, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1039 (.cons p155593 .nil))))) (by decide +kernel)
private theorem row26593 : Covered 26593 26594 :=
  one (certified_pair (j:=26593) (d:=9) p11316278873 p11316278891 (by decide +kernel))
private theorem p8867 : Nat.Prime 8867 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p707320591 : Nat.Prime 707320591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2659, 1), (8867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2659 (.cons p8867 .nil))))) (by decide +kernel)
private theorem p11317129457 : Nat.Prime 11317129457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (707320591, 1)]) (.cons p2 (.cons p707320591 .nil)) (by decide +kernel)
private theorem p161521 : Nat.Prime 161521 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p673 .nil)))) (by decide +kernel)
private theorem p11317130387 : Nat.Prime 11317130387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (53, 1), (661, 1), (161521, 1)]) (.cons p2 (.cons p53 (.cons p661 (.cons p161521 .nil)))) (by decide +kernel)
private theorem row26594 : Covered 26594 26595 :=
  one (certified_pair (j:=26594) (d:=465) p11317129457 p11317130387 (by decide +kernel))
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p19087 : Nat.Prime 19087 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p3181 .nil))) (by decide +kernel)
private theorem p11317980217 : Nat.Prime 11317980217 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (797, 1), (19087, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p797 (.cons p19087 .nil))))) (by decide +kernel)
private theorem p13972817 : Nat.Prime 13972817 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (13, 1), (31, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p31 (.cons p197 .nil))))) (by decide +kernel)
private theorem p11317981771 : Nat.Prime 11317981771 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (13972817, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13972817 .nil)))) (by decide +kernel)
private theorem row26595 : Covered 26595 26596 :=
  one (certified_pair (j:=26595) (d:=777) p11317980217 p11317981771 (by decide +kernel))
private theorem p11318831939 : Nat.Prime 11318831939 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (311, 1), (383, 1), (47513, 1)]) (.cons p2 (.cons p311 (.cons p383 (.cons p47513 .nil)))) (by decide +kernel)
private theorem p88428377 : Nat.Prime 88428377 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (113, 1), (4253, 1)]) (.cons p2 (.cons p23 (.cons p113 (.cons p4253 .nil)))) (by decide +kernel)
private theorem p11318832257 : Nat.Prime 11318832257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (88428377, 1)]) (.cons p2 (.cons p88428377 .nil)) (by decide +kernel)
private theorem row26596 : Covered 26596 26597 :=
  one (certified_pair (j:=26596) (d:=159) p11318831939 p11318832257 (by decide +kernel))
private theorem p69371 : Nat.Prime 69371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (991, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p991 .nil)))) (by decide +kernel)
private theorem p217686199 : Nat.Prime 217686199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (523, 1), (69371, 1)]) (.cons p2 (.cons p3 (.cons p523 (.cons p69371 .nil)))) (by decide +kernel)
private theorem p11319682349 : Nat.Prime 11319682349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (217686199, 1)]) (.cons p2 (.cons p13 (.cons p217686199 .nil))) (by decide +kernel)
private theorem p48397 : Nat.Prime 48397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p109 .nil)))) (by decide +kernel)
private theorem p871147 : Nat.Prime 871147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (48397, 1)]) (.cons p2 (.cons p3 (.cons p48397 .nil))) (by decide +kernel)
private theorem p11319684119 : Nat.Prime 11319684119 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (73, 1), (89, 1), (871147, 1)]) (.cons p2 (.cons p73 (.cons p89 (.cons p871147 .nil)))) (by decide +kernel)
private theorem row26597 : Covered 26597 26598 :=
  one (certified_pair (j:=26597) (d:=885) p11319682349 p11319684119 (by decide +kernel))
private theorem p16997797 : Nat.Prime 16997797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (31, 1), (5077, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p5077 .nil)))) (by decide +kernel)
private theorem p11320532803 : Nat.Prime 11320532803 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (37, 1), (16997797, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p16997797 .nil)))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p5683 : Nat.Prime 5683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p11320536001 : Nat.Prime 11320536001 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 6), (3, 1), (5, 3), (83, 1), (5683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p5683 .nil))))) (by decide +kernel)
private theorem row26598 : Covered 26598 26599 :=
  one (certified_pair (j:=26598) (d:=1599) p11320532803 p11320536001 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p22409 : Nat.Prime 22409 :=
  certified_prime (a:=3) (f:=[(2, 3), (2801, 1)]) (.cons p2 (.cons p2801 .nil)) (by decide +kernel)
private theorem p5660692673 : Nat.Prime 5660692673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (3947, 1), (22409, 1)]) (.cons p2 (.cons p3947 (.cons p22409 .nil))) (by decide +kernel)
private theorem p11321385347 : Nat.Prime 11321385347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5660692673, 1)]) (.cons p2 (.cons p5660692673 .nil)) (by decide +kernel)
private theorem p8040757 : Nat.Prime 8040757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (59, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p59 (.cons p277 .nil))))) (by decide +kernel)
private theorem p11321385857 : Nat.Prime 11321385857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (11, 1), (8040757, 1)]) (.cons p2 (.cons p11 (.cons p8040757 .nil))) (by decide +kernel)
private theorem row26599 : Covered 26599 26600 :=
  one (certified_pair (j:=26599) (d:=255) p11321385347 p11321385857 (by decide +kernel))
private theorem p61533889 : Nat.Prime 61533889 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (13, 1), (89, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p89 (.cons p277 .nil))))) (by decide +kernel)
private theorem p11322235577 : Nat.Prime 11322235577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (61533889, 1)]) (.cons p2 (.cons p23 (.cons p61533889 .nil))) (by decide +kernel)
private theorem p37507 : Nat.Prime 37507 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p47 .nil))))) (by decide +kernel)
private theorem p11322238091 : Nat.Prime 11322238091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (30187, 1), (37507, 1)]) (.cons p2 (.cons p5 (.cons p30187 (.cons p37507 .nil)))) (by decide +kernel)
private theorem row26600 : Covered 26600 26601 :=
  one (certified_pair (j:=26600) (d:=1257) p11322235577 p11322238091 (by decide +kernel))
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1887181313 : Nat.Prime 1887181313 :=
  certified_prime (a:=3) (f:=[(2, 9), (1181, 1), (3121, 1)]) (.cons p2 (.cons p1181 (.cons p3121 .nil))) (by decide +kernel)
private theorem p11323087879 : Nat.Prime 11323087879 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1887181313, 1)]) (.cons p2 (.cons p3 (.cons p1887181313 .nil))) (by decide +kernel)
private theorem p51647 : Nat.Prime 51647 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (17, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p314530231 : Nat.Prime 314530231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (51647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p51647 .nil)))))) (by decide +kernel)
private theorem p11323088317 : Nat.Prime 11323088317 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (314530231, 1)]) (.cons p2 (.cons p3 (.cons p314530231 .nil))) (by decide +kernel)
private theorem row26601 : Covered 26601 26602 :=
  one (certified_pair (j:=26601) (d:=219) p11323087879 p11323088317 (by decide +kernel))
private theorem p18401 : Nat.Prime 18401 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p11323938599 : Nat.Prime 11323938599 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (113, 1), (389, 1), (18401, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p389 (.cons p18401 .nil))))) (by decide +kernel)
private theorem p9539 : Nat.Prime 9539 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p6772691 : Nat.Prime 6772691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (9539, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p9539 .nil)))) (by decide +kernel)
private theorem p13545383 : Nat.Prime 13545383 :=
  certified_prime (a:=5) (f:=[(2, 1), (6772691, 1)]) (.cons p2 (.cons p6772691 .nil)) (by decide +kernel)
private theorem p11323940189 : Nat.Prime 11323940189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (13545383, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p13545383 .nil)))) (by decide +kernel)
private theorem row26602 : Covered 26602 26603 :=
  one (certified_pair (j:=26602) (d:=795) p11323938599 p11323940189 (by decide +kernel))
private theorem p11324790641 : Nat.Prime 11324790641 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (101, 1), (337, 1), (4159, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p337 (.cons p4159 .nil))))) (by decide +kernel)
private theorem p32831 : Nat.Prime 32831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p11324790803 : Nat.Prime 11324790803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (13267, 1), (32831, 1)]) (.cons p2 (.cons p13 (.cons p13267 (.cons p32831 .nil)))) (by decide +kernel)
private theorem row26603 : Covered 26603 26604 :=
  one (certified_pair (j:=26603) (d:=81) p11324790641 p11324790803 (by decide +kernel))
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p4570477 : Nat.Prime 4570477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (127, 1), (2999, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p2999 .nil)))) (by decide +kernel)
private theorem p11325642007 : Nat.Prime 11325642007 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (4570477, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p4570477 .nil))))) (by decide +kernel)
private theorem p104867057 : Nat.Prime 104867057 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 2), (181, 1), (739, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p739 .nil)))) (by decide +kernel)
private theorem p11325642157 : Nat.Prime 11325642157 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 2), (3, 3), (104867057, 1)]) (.cons p2 (.cons p3 (.cons p104867057 .nil))) (by decide +kernel)
private theorem row26604 : Covered 26604 26605 :=
  one (certified_pair (j:=26604) (d:=75) p11325642007 p11325642157 (by decide +kernel))
private theorem p40949 : Nat.Prime 40949 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (353, 1)]) (.cons p2 (.cons p29 (.cons p353 .nil))) (by decide +kernel)
private theorem p1132649341 : Nat.Prime 1132649341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (461, 1), (40949, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 (.cons p40949 .nil))))) (by decide +kernel)
private theorem p11326493411 : Nat.Prime 11326493411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1132649341, 1)]) (.cons p2 (.cons p5 (.cons p1132649341 .nil))) (by decide +kernel)
private theorem p838751 : Nat.Prime 838751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 4), (11, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p353952923 : Nat.Prime 353952923 :=
  certified_prime (a:=2) (f:=[(2, 1), (211, 1), (838751, 1)]) (.cons p2 (.cons p211 (.cons p838751 .nil))) (by decide +kernel)
private theorem p11326493537 : Nat.Prime 11326493537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (353952923, 1)]) (.cons p2 (.cons p353952923 .nil)) (by decide +kernel)
private theorem row26605 : Covered 26605 26606 :=
  one (certified_pair (j:=26605) (d:=63) p11326493411 p11326493537 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p78553 : Nat.Prime 78553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p7855301 : Nat.Prime 7855301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (78553, 1)]) (.cons p2 (.cons p5 (.cons p78553 .nil))) (by decide +kernel)
private theorem p11327344043 : Nat.Prime 11327344043 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (103, 1), (7855301, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p7855301 .nil)))) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p69991 : Nat.Prime 69991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2333 .nil)))) (by decide +kernel)
private theorem p4899371 : Nat.Prime 4899371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (69991, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p69991 .nil)))) (by decide +kernel)
private theorem p11327345753 : Nat.Prime 11327345753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 2), (4899371, 1)]) (.cons p2 (.cons p17 (.cons p4899371 .nil))) (by decide +kernel)
private theorem row26606 : Covered 26606 26607 :=
  one (certified_pair (j:=26606) (d:=855) p11327344043 p11327345753 (by decide +kernel))
private theorem p1675273 : Nat.Prime 1675273 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (29, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p83 .nil)))) (by decide +kernel)
private theorem p11328196027 : Nat.Prime 11328196027 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (23, 1), (1675273, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p1675273 .nil))))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p11328196681 : Nat.Prime 11328196681 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 4), (5, 1), (41, 1), (53, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p53 (.cons p1609 .nil)))))) (by decide +kernel)
private theorem row26607 : Covered 26607 26608 :=
  one (certified_pair (j:=26607) (d:=327) p11328196027 p11328196681 (by decide +kernel))
private theorem p799961 : Nat.Prime 799961 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (2857, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2857 .nil)))) (by decide +kernel)
private theorem p11329047683 : Nat.Prime 11329047683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (73, 1), (97, 1), (799961, 1)]) (.cons p2 (.cons p73 (.cons p97 (.cons p799961 .nil)))) (by decide +kernel)
private theorem p11329048001 : Nat.Prime 11329048001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 3), (607, 1), (2333, 1)]) (.cons p2 (.cons p5 (.cons p607 (.cons p2333 .nil)))) (by decide +kernel)
private theorem row26608 : Covered 26608 26609 :=
  one (certified_pair (j:=26608) (d:=159) p11329047683 p11329048001 (by decide +kernel))
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p11839 : Nat.Prime 11839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p1973 .nil))) (by decide +kernel)
private theorem p11329899323 : Nat.Prime 11329899323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (4021, 1), (11839, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p4021 (.cons p11839 .nil))))) (by decide +kernel)
private theorem p7081187 : Nat.Prime 7081187 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (19, 1), (3803, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p3803 .nil)))) (by decide +kernel)
private theorem p56649497 : Nat.Prime 56649497 :=
  certified_prime (a:=3) (f:=[(2, 3), (7081187, 1)]) (.cons p2 (.cons p7081187 .nil)) (by decide +kernel)
private theorem p11329899401 : Nat.Prime 11329899401 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (56649497, 1)]) (.cons p2 (.cons p5 (.cons p56649497 .nil))) (by decide +kernel)
private theorem row26609 : Covered 26609 26610 :=
  one (certified_pair (j:=26609) (d:=39) p11329899323 p11329899401 (by decide +kernel))
private theorem p66593 : Nat.Prime 66593 :=
  certified_prime (a:=3) (f:=[(2, 5), (2081, 1)]) (.cons p2 (.cons p2081 .nil)) (by decide +kernel)
private theorem p133187 : Nat.Prime 133187 :=
  certified_prime (a:=2) (f:=[(2, 1), (66593, 1)]) (.cons p2 (.cons p66593 .nil)) (by decide +kernel)
private theorem p11330750839 : Nat.Prime 11330750839 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (1289, 1), (133187, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1289 (.cons p133187 .nil))))) (by decide +kernel)
private theorem p11330750989 : Nat.Prime 11330750989 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (17, 1), (443, 1), (13931, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p443 (.cons p13931 .nil))))) (by decide +kernel)
private theorem row26610 : Covered 26610 26611 :=
  one (certified_pair (j:=26610) (d:=75) p11330750839 p11330750989 (by decide +kernel))
private theorem p380971 : Nat.Prime 380971 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 3), (5, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p83 .nil))))) (by decide +kernel)
private theorem p257536397 : Nat.Prime 257536397 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (380971, 1)]) (.cons p2 (.cons p13 (.cons p380971 .nil))) (by decide +kernel)
private theorem p11331601469 : Nat.Prime 11331601469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (257536397, 1)]) (.cons p2 (.cons p11 (.cons p257536397 .nil))) (by decide +kernel)
private theorem p5869 : Nat.Prime 5869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p70429 : Nat.Prime 70429 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5869, 1)]) (.cons p2 (.cons p3 (.cons p5869 .nil))) (by decide +kernel)
private theorem p80447 : Nat.Prime 80447 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p11331603527 : Nat.Prime 11331603527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (70429, 1), (80447, 1)]) (.cons p2 (.cons p70429 (.cons p80447 .nil))) (by decide +kernel)
private theorem row26611 : Covered 26611 26612 :=
  one (certified_pair (j:=26611) (d:=1029) p11331601469 p11331603527 (by decide +kernel))
private theorem p404730481 : Nat.Prime 404730481 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 3), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p181 .nil)))))) (by decide +kernel)
private theorem p11332453469 : Nat.Prime 11332453469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (404730481, 1)]) (.cons p2 (.cons p7 (.cons p404730481 .nil))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p11332454759 : Nat.Prime 11332454759 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (29, 1), (229, 1), (457, 1), (1867, 1)]) (.cons p2 (.cons p29 (.cons p229 (.cons p457 (.cons p1867 .nil))))) (by decide +kernel)
private theorem row26612 : Covered 26612 26613 :=
  one (certified_pair (j:=26612) (d:=645) p11332453469 p11332454759 (by decide +kernel))
private theorem p17351 : Nat.Prime 17351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (347, 1)]) (.cons p2 (.cons p5 (.cons p347 .nil))) (by decide +kernel)
private theorem p34703 : Nat.Prime 34703 :=
  certified_prime (a:=5) (f:=[(2, 1), (17351, 1)]) (.cons p2 (.cons p17351 .nil)) (by decide +kernel)
private theorem p11333305741 : Nat.Prime 11333305741 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (5443, 1), (34703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5443 (.cons p34703 .nil))))) (by decide +kernel)
private theorem p649771 : Nat.Prime 649771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p179 .nil))))) (by decide +kernel)
private theorem p11333305783 : Nat.Prime 11333305783 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (17, 1), (19, 1), (649771, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p649771 .nil))))) (by decide +kernel)
private theorem row26613 : Covered 26613 26614 :=
  one (certified_pair (j:=26613) (d:=21) p11333305741 p11333305783 (by decide +kernel))
private theorem p5271701 : Nat.Prime 5271701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (17, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p443 .nil))))) (by decide +kernel)
private theorem p11334157151 : Nat.Prime 11334157151 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (43, 1), (5271701, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p5271701 .nil)))) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p7187 : Nat.Prime 7187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3593, 1)]) (.cons p2 (.cons p3593 .nil)) (by decide +kernel)
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p394259 : Nat.Prime 394259 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (6359, 1)]) (.cons p2 (.cons p31 (.cons p6359 .nil))) (by decide +kernel)
private theorem p11334157733 : Nat.Prime 11334157733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7187, 1), (394259, 1)]) (.cons p2 (.cons p7187 (.cons p394259 .nil))) (by decide +kernel)
private theorem row26614 : Covered 26614 26615 :=
  one (certified_pair (j:=26614) (d:=291) p11334157151 p11334157733 (by decide +kernel))
private theorem p8179 : Nat.Prime 8179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p32717 : Nat.Prime 32717 :=
  certified_prime (a:=2) (f:=[(2, 2), (8179, 1)]) (.cons p2 (.cons p8179 .nil)) (by decide +kernel)
private theorem p1439549 : Nat.Prime 1439549 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (32717, 1)]) (.cons p2 (.cons p11 (.cons p32717 .nil))) (by decide +kernel)
private theorem p11335008827 : Nat.Prime 11335008827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (127, 1), (1439549, 1)]) (.cons p2 (.cons p31 (.cons p127 (.cons p1439549 .nil)))) (by decide +kernel)
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p23614603 : Nat.Prime 23614603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 3), (2957, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2957 .nil)))) (by decide +kernel)
private theorem p283375237 : Nat.Prime 283375237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23614603, 1)]) (.cons p2 (.cons p3 (.cons p23614603 .nil))) (by decide +kernel)
private theorem p11335009481 : Nat.Prime 11335009481 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (283375237, 1)]) (.cons p2 (.cons p5 (.cons p283375237 .nil))) (by decide +kernel)
private theorem row26615 : Covered 26615 26616 :=
  one (certified_pair (j:=26615) (d:=327) p11335008827 p11335009481 (by decide +kernel))
private theorem p85877731 : Nat.Prime 85877731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (409, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p409 (.cons p2333 .nil))))) (by decide +kernel)
private theorem p1889310083 : Nat.Prime 1889310083 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (85877731, 1)]) (.cons p2 (.cons p11 (.cons p85877731 .nil))) (by decide +kernel)
private theorem p11335860499 : Nat.Prime 11335860499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1889310083, 1)]) (.cons p2 (.cons p3 (.cons p1889310083 .nil))) (by decide +kernel)
private theorem p14543 : Nat.Prime 14543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (661, 1)]) (.cons p2 (.cons p11 (.cons p661 .nil))) (by decide +kernel)
private theorem p11335861297 : Nat.Prime 11335861297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 2), (5413, 1), (14543, 1)]) (.cons p2 (.cons p3 (.cons p5413 (.cons p14543 .nil)))) (by decide +kernel)
private theorem row26616 : Covered 26616 26617 :=
  one (certified_pair (j:=26616) (d:=399) p11335860499 p11335861297 (by decide +kernel))
private theorem p44284033 : Nat.Prime 44284033 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (13, 1), (2957, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2957 .nil)))) (by decide +kernel)
private theorem p11336712449 : Nat.Prime 11336712449 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (44284033, 1)]) (.cons p2 (.cons p44284033 .nil)) (by decide +kernel)
private theorem p11336712899 : Nat.Prime 11336712899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (709, 1), (26561, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p709 (.cons p26561 .nil))))) (by decide +kernel)
private theorem row26617 : Covered 26617 26618 :=
  one (certified_pair (j:=26617) (d:=225) p11336712449 p11336712899 (by decide +kernel))
private theorem p17388901 : Nat.Prime 17388901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (139, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 .nil)))) (by decide +kernel)
private theorem p11337563453 : Nat.Prime 11337563453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (163, 1), (17388901, 1)]) (.cons p2 (.cons p163 (.cons p17388901 .nil))) (by decide +kernel)
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p2519459 : Nat.Prime 2519459 :=
  certified_prime (a:=2) (f:=[(2, 1), (229, 1), (5501, 1)]) (.cons p2 (.cons p229 (.cons p5501 .nil))) (by decide +kernel)
private theorem p1133756551 : Nat.Prime 1133756551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (2519459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2519459 .nil)))) (by decide +kernel)
private theorem p11337565511 : Nat.Prime 11337565511 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (1133756551, 1)]) (.cons p2 (.cons p5 (.cons p1133756551 .nil))) (by decide +kernel)
private theorem row26618 : Covered 26618 26619 :=
  one (certified_pair (j:=26618) (d:=1029) p11337563453 p11337565511 (by decide +kernel))
private theorem p6516331 : Nat.Prime 6516331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (83, 1), (2617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p2617 .nil))))) (by decide +kernel)
private theorem p11338415941 : Nat.Prime 11338415941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (6516331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p6516331 .nil))))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p167887 : Nat.Prime 167887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (3109, 1)]) (.cons p2 (.cons p3 (.cons p3109 .nil))) (by decide +kernel)
private theorem p44993717 : Nat.Prime 44993717 :=
  certified_prime (a:=3) (f:=[(2, 2), (67, 1), (167887, 1)]) (.cons p2 (.cons p67 (.cons p167887 .nil))) (by decide +kernel)
private theorem p629912039 : Nat.Prime 629912039 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (44993717, 1)]) (.cons p2 (.cons p7 (.cons p44993717 .nil))) (by decide +kernel)
private theorem p11338416703 : Nat.Prime 11338416703 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (629912039, 1)]) (.cons p2 (.cons p3 (.cons p629912039 .nil))) (by decide +kernel)
private theorem row26619 : Covered 26619 26620 :=
  one (certified_pair (j:=26619) (d:=381) p11338415941 p11338416703 (by decide +kernel))
private theorem p30757 : Nat.Prime 30757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p233 .nil)))) (by decide +kernel)
private theorem p492113 : Nat.Prime 492113 :=
  certified_prime (a:=3) (f:=[(2, 4), (30757, 1)]) (.cons p2 (.cons p30757 .nil)) (by decide +kernel)
private theorem p11339267747 : Nat.Prime 11339267747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (281, 1), (492113, 1)]) (.cons p2 (.cons p41 (.cons p281 (.cons p492113 .nil)))) (by decide +kernel)
private theorem p11897 : Nat.Prime 11897 :=
  certified_prime (a:=3) (f:=[(2, 3), (1487, 1)]) (.cons p2 (.cons p1487 .nil)) (by decide +kernel)
private theorem p11339268641 : Nat.Prime 11339268641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (23, 1), (37, 1), (11897, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p37 (.cons p11897 .nil)))))) (by decide +kernel)
private theorem row26620 : Covered 26620 26621 :=
  one (certified_pair (j:=26620) (d:=447) p11339267747 p11339268641 (by decide +kernel))
private theorem p12272857 : Nat.Prime 12272857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (269, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p1901 .nil)))) (by decide +kernel)
private theorem p73637143 : Nat.Prime 73637143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (12272857, 1)]) (.cons p2 (.cons p3 (.cons p12272857 .nil))) (by decide +kernel)
private theorem p11340120023 : Nat.Prime 11340120023 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (73637143, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p73637143 .nil)))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2835030043 : Nat.Prime 2835030043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (31, 1), (283, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p283 (.cons p1381 .nil)))))) (by decide +kernel)
private theorem p11340120173 : Nat.Prime 11340120173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2835030043, 1)]) (.cons p2 (.cons p2835030043 .nil)) (by decide +kernel)
private theorem row26621 : Covered 26621 26622 :=
  one (certified_pair (j:=26621) (d:=75) p11340120023 p11340120173 (by decide +kernel))
private theorem p11340972001 : Nat.Prime 11340972001 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 4), (5, 3), (17, 1), (29, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p12763 : Nat.Prime 12763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (709, 1)]) (.cons p2 (.cons p3 (.cons p709 .nil))) (by decide +kernel)
private theorem p11340972067 : Nat.Prime 11340972067 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (47, 1), (137, 1), (12763, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 (.cons p137 (.cons p12763 .nil)))))) (by decide +kernel)
private theorem row26622 : Covered 26622 26623 :=
  one (certified_pair (j:=26622) (d:=33) p11340972001 p11340972067 (by decide +kernel))
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p11341823813 : Nat.Prime 11341823813 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (157, 1), (587, 1), (2797, 1)]) (.cons p2 (.cons p11 (.cons p157 (.cons p587 (.cons p2797 .nil))))) (by decide +kernel)
private theorem p94847 : Nat.Prime 94847 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (1009, 1)]) (.cons p2 (.cons p47 (.cons p1009 .nil))) (by decide +kernel)
private theorem p569083 : Nat.Prime 569083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (94847, 1)]) (.cons p2 (.cons p3 (.cons p94847 .nil))) (by decide +kernel)
private theorem p11341824191 : Nat.Prime 11341824191 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1993, 1), (569083, 1)]) (.cons p2 (.cons p5 (.cons p1993 (.cons p569083 .nil)))) (by decide +kernel)
private theorem row26623 : Covered 26623 26624 :=
  one (certified_pair (j:=26623) (d:=189) p11341823813 p11341824191 (by decide +kernel))

theorem block26112 : Covered 26112 26624 :=
  (join (join (join (join (join (join (join (join (join row26112 row26113) (join row26114 row26115)) (join (join row26116 row26117) (join row26118 row26119))) (join (join (join row26120 row26121) (join row26122 row26123)) (join (join row26124 row26125) (join row26126 row26127)))) (join (join (join (join row26128 row26129) (join row26130 row26131)) (join (join row26132 row26133) (join row26134 row26135))) (join (join (join row26136 row26137) (join row26138 row26139)) (join (join row26140 row26141) (join row26142 row26143))))) (join (join (join (join (join row26144 row26145) (join row26146 row26147)) (join (join row26148 row26149) (join row26150 row26151))) (join (join (join row26152 row26153) (join row26154 row26155)) (join (join row26156 row26157) (join row26158 row26159)))) (join (join (join (join row26160 row26161) (join row26162 row26163)) (join (join row26164 row26165) (join row26166 row26167))) (join (join (join row26168 row26169) (join row26170 row26171)) (join (join row26172 row26173) (join row26174 row26175)))))) (join (join (join (join (join (join row26176 row26177) (join row26178 row26179)) (join (join row26180 row26181) (join row26182 row26183))) (join (join (join row26184 row26185) (join row26186 row26187)) (join (join row26188 row26189) (join row26190 row26191)))) (join (join (join (join row26192 row26193) (join row26194 row26195)) (join (join row26196 row26197) (join row26198 row26199))) (join (join (join row26200 row26201) (join row26202 row26203)) (join (join row26204 row26205) (join row26206 row26207))))) (join (join (join (join (join row26208 row26209) (join row26210 row26211)) (join (join row26212 row26213) (join row26214 row26215))) (join (join (join row26216 row26217) (join row26218 row26219)) (join (join row26220 row26221) (join row26222 row26223)))) (join (join (join (join row26224 row26225) (join row26226 row26227)) (join (join row26228 row26229) (join row26230 row26231))) (join (join (join row26232 row26233) (join row26234 row26235)) (join (join row26236 row26237) (join row26238 row26239))))))) (join (join (join (join (join (join (join row26240 row26241) (join row26242 row26243)) (join (join row26244 row26245) (join row26246 row26247))) (join (join (join row26248 row26249) (join row26250 row26251)) (join (join row26252 row26253) (join row26254 row26255)))) (join (join (join (join row26256 row26257) (join row26258 row26259)) (join (join row26260 row26261) (join row26262 row26263))) (join (join (join row26264 row26265) (join row26266 row26267)) (join (join row26268 row26269) (join row26270 row26271))))) (join (join (join (join (join row26272 row26273) (join row26274 row26275)) (join (join row26276 row26277) (join row26278 row26279))) (join (join (join row26280 row26281) (join row26282 row26283)) (join (join row26284 row26285) (join row26286 row26287)))) (join (join (join (join row26288 row26289) (join row26290 row26291)) (join (join row26292 row26293) (join row26294 row26295))) (join (join (join row26296 row26297) (join row26298 row26299)) (join (join row26300 row26301) (join row26302 row26303)))))) (join (join (join (join (join (join row26304 row26305) (join row26306 row26307)) (join (join row26308 row26309) (join row26310 row26311))) (join (join (join row26312 row26313) (join row26314 row26315)) (join (join row26316 row26317) (join row26318 row26319)))) (join (join (join (join row26320 row26321) (join row26322 row26323)) (join (join row26324 row26325) (join row26326 row26327))) (join (join (join row26328 row26329) (join row26330 row26331)) (join (join row26332 row26333) (join row26334 row26335))))) (join (join (join (join (join row26336 row26337) (join row26338 row26339)) (join (join row26340 row26341) (join row26342 row26343))) (join (join (join row26344 row26345) (join row26346 row26347)) (join (join row26348 row26349) (join row26350 row26351)))) (join (join (join (join row26352 row26353) (join row26354 row26355)) (join (join row26356 row26357) (join row26358 row26359))) (join (join (join row26360 row26361) (join row26362 row26363)) (join (join row26364 row26365) (join row26366 row26367)))))))) (join (join (join (join (join (join (join (join row26368 row26369) (join row26370 row26371)) (join (join row26372 row26373) (join row26374 row26375))) (join (join (join row26376 row26377) (join row26378 row26379)) (join (join row26380 row26381) (join row26382 row26383)))) (join (join (join (join row26384 row26385) (join row26386 row26387)) (join (join row26388 row26389) (join row26390 row26391))) (join (join (join row26392 row26393) (join row26394 row26395)) (join (join row26396 row26397) (join row26398 row26399))))) (join (join (join (join (join row26400 row26401) (join row26402 row26403)) (join (join row26404 row26405) (join row26406 row26407))) (join (join (join row26408 row26409) (join row26410 row26411)) (join (join row26412 row26413) (join row26414 row26415)))) (join (join (join (join row26416 row26417) (join row26418 row26419)) (join (join row26420 row26421) (join row26422 row26423))) (join (join (join row26424 row26425) (join row26426 row26427)) (join (join row26428 row26429) (join row26430 row26431)))))) (join (join (join (join (join (join row26432 row26433) (join row26434 row26435)) (join (join row26436 row26437) (join row26438 row26439))) (join (join (join row26440 row26441) (join row26442 row26443)) (join (join row26444 row26445) (join row26446 row26447)))) (join (join (join (join row26448 row26449) (join row26450 row26451)) (join (join row26452 row26453) (join row26454 row26455))) (join (join (join row26456 row26457) (join row26458 row26459)) (join (join row26460 row26461) (join row26462 row26463))))) (join (join (join (join (join row26464 row26465) (join row26466 row26467)) (join (join row26468 row26469) (join row26470 row26471))) (join (join (join row26472 row26473) (join row26474 row26475)) (join (join row26476 row26477) (join row26478 row26479)))) (join (join (join (join row26480 row26481) (join row26482 row26483)) (join (join row26484 row26485) (join row26486 row26487))) (join (join (join row26488 row26489) (join row26490 row26491)) (join (join row26492 row26493) (join row26494 row26495))))))) (join (join (join (join (join (join (join row26496 row26497) (join row26498 row26499)) (join (join row26500 row26501) (join row26502 row26503))) (join (join (join row26504 row26505) (join row26506 row26507)) (join (join row26508 row26509) (join row26510 row26511)))) (join (join (join (join row26512 row26513) (join row26514 row26515)) (join (join row26516 row26517) (join row26518 row26519))) (join (join (join row26520 row26521) (join row26522 row26523)) (join (join row26524 row26525) (join row26526 row26527))))) (join (join (join (join (join row26528 row26529) (join row26530 row26531)) (join (join row26532 row26533) (join row26534 row26535))) (join (join (join row26536 row26537) (join row26538 row26539)) (join (join row26540 row26541) (join row26542 row26543)))) (join (join (join (join row26544 row26545) (join row26546 row26547)) (join (join row26548 row26549) (join row26550 row26551))) (join (join (join row26552 row26553) (join row26554 row26555)) (join (join row26556 row26557) (join row26558 row26559)))))) (join (join (join (join (join (join row26560 row26561) (join row26562 row26563)) (join (join row26564 row26565) (join row26566 row26567))) (join (join (join row26568 row26569) (join row26570 row26571)) (join (join row26572 row26573) (join row26574 row26575)))) (join (join (join (join row26576 row26577) (join row26578 row26579)) (join (join row26580 row26581) (join row26582 row26583))) (join (join (join row26584 row26585) (join row26586 row26587)) (join (join row26588 row26589) (join row26590 row26591))))) (join (join (join (join (join row26592 row26593) (join row26594 row26595)) (join (join row26596 row26597) (join row26598 row26599))) (join (join (join row26600 row26601) (join row26602 row26603)) (join (join row26604 row26605) (join row26606 row26607)))) (join (join (join (join row26608 row26609) (join row26610 row26611)) (join (join row26612 row26613) (join row26614 row26615))) (join (join (join row26616 row26617) (join row26618 row26619)) (join (join row26620 row26621) (join row26622 row26623)))))))))

end Erdos470PrimePairs.Finite
