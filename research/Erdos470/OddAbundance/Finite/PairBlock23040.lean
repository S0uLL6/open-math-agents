module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p19423 : Nat.Prime 19423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p8494571359 : Nat.Prime 8494571359 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (13, 1), (89, 1), (19423, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p89 (.cons p19423 .nil)))))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p196579 : Nat.Prime 196579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (67, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p163 .nil)))) (by decide +kernel)
private theorem p8494571749 : Nat.Prime 8494571749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (277, 1), (196579, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p277 (.cons p196579 .nil))))) (by decide +kernel)
private theorem row23040 : Covered 23040 23041 :=
  one (certified_pair (j:=23040) (d:=195) p8494571359 p8494571749 (by decide +kernel))
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p8837 : Nat.Prime 8837 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2)]) (.cons p2 (.cons p47 .nil)) (by decide +kernel)
private theorem p8495308559 : Nat.Prime 8495308559 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (37, 1), (1181, 1), (8837, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1181 (.cons p8837 .nil))))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p247879 : Nat.Prime 247879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (47, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p293 .nil)))) (by decide +kernel)
private theorem p58995203 : Nat.Prime 58995203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (247879, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p247879 .nil)))) (by decide +kernel)
private theorem p2123827309 : Nat.Prime 2123827309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (58995203, 1)]) (.cons p2 (.cons p3 (.cons p58995203 .nil))) (by decide +kernel)
private theorem p8495309237 : Nat.Prime 8495309237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2123827309, 1)]) (.cons p2 (.cons p2123827309 .nil)) (by decide +kernel)
private theorem row23041 : Covered 23041 23042 :=
  one (certified_pair (j:=23041) (d:=339) p8495308559 p8495309237 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p89833 : Nat.Prime 89833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p197 .nil)))) (by decide +kernel)
private theorem p8496045809 : Nat.Prime 8496045809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (23, 1), (257, 1), (89833, 1)]) (.cons p2 (.cons p23 (.cons p257 (.cons p89833 .nil)))) (by decide +kernel)
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p30197 : Nat.Prime 30197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7549, 1)]) (.cons p2 (.cons p7549 .nil)) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p140677 : Nat.Prime 140677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p617 .nil)))) (by decide +kernel)
private theorem p8496046739 : Nat.Prime 8496046739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (30197, 1), (140677, 1)]) (.cons p2 (.cons p30197 (.cons p140677 .nil))) (by decide +kernel)
private theorem row23042 : Covered 23042 23043 :=
  one (certified_pair (j:=23042) (d:=465) p8496045809 p8496046739 (by decide +kernel))
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1427551 : Nat.Prime 1427551 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (31, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p307 .nil))))) (by decide +kernel)
private theorem p8496783553 : Nat.Prime 8496783553 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 1), (31, 1), (1427551, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1427551 .nil)))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p16141 : Nat.Prime 16141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 .nil)))) (by decide +kernel)
private theorem p8496783811 : Nat.Prime 8496783811 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (5849, 1), (16141, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5849 (.cons p16141 .nil))))) (by decide +kernel)
private theorem row23043 : Covered 23043 23044 :=
  one (certified_pair (j:=23043) (d:=129) p8496783553 p8496783811 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p10331 : Nat.Prime 10331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p1033 .nil))) (by decide +kernel)
private theorem p20663 : Nat.Prime 20663 :=
  certified_prime (a:=5) (f:=[(2, 1), (10331, 1)]) (.cons p2 (.cons p10331 .nil)) (by decide +kernel)
private theorem p123979 : Nat.Prime 123979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20663, 1)]) (.cons p2 (.cons p3 (.cons p20663 .nil))) (by decide +kernel)
private theorem p4248760331 : Nat.Prime 4248760331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (149, 1), (123979, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p149 (.cons p123979 .nil))))) (by decide +kernel)
private theorem p8497520663 : Nat.Prime 8497520663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4248760331, 1)]) (.cons p2 (.cons p4248760331 .nil)) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p18472873 : Nat.Prime 18472873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (167, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p167 (.cons p419 .nil))))) (by decide +kernel)
private theorem p8497521581 : Nat.Prime 8497521581 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (23, 1), (18472873, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p18472873 .nil)))) (by decide +kernel)
private theorem row23044 : Covered 23044 23045 :=
  one (certified_pair (j:=23044) (d:=459) p8497520663 p8497521581 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p193847 : Nat.Prime 193847 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (941, 1)]) (.cons p2 (.cons p103 (.cons p941 .nil))) (by decide +kernel)
private theorem p1550777 : Nat.Prime 1550777 :=
  certified_prime (a:=3) (f:=[(2, 3), (193847, 1)]) (.cons p2 (.cons p193847 .nil)) (by decide +kernel)
private theorem p8498257961 : Nat.Prime 8498257961 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (137, 1), (1550777, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p1550777 .nil)))) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p9127 : Nat.Prime 9127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4249129613 : Nat.Prime 4249129613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (1279, 1), (9127, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1279 (.cons p9127 .nil))))) (by decide +kernel)
private theorem p8498259227 : Nat.Prime 8498259227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4249129613, 1)]) (.cons p2 (.cons p4249129613 .nil)) (by decide +kernel)
private theorem row23045 : Covered 23045 23046 :=
  one (certified_pair (j:=23045) (d:=633) p8498257961 p8498259227 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p8498995819 : Nat.Prime 8498995819 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (181, 1), (2341, 1), (3343, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p2341 (.cons p3343 .nil))))) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p13627 : Nat.Prime 13627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p8498996377 : Nat.Prime 8498996377 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (13, 1), (1999, 1), (13627, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1999 (.cons p13627 .nil))))) (by decide +kernel)
private theorem row23046 : Covered 23046 23047 :=
  one (certified_pair (j:=23046) (d:=279) p8498995819 p8498996377 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p8499733577 : Nat.Prime 8499733577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (6899, 1), (9059, 1)]) (.cons p2 (.cons p17 (.cons p6899 (.cons p9059 .nil)))) (by decide +kernel)
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p8499733691 : Nat.Prime 8499733691 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (83, 1), (293, 1), (4993, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 (.cons p293 (.cons p4993 .nil)))))) (by decide +kernel)
private theorem row23047 : Covered 23047 23048 :=
  one (certified_pair (j:=23047) (d:=57) p8499733577 p8499733691 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p31393 : Nat.Prime 31393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p125006927 : Nat.Prime 125006927 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (181, 1), (31393, 1)]) (.cons p2 (.cons p11 (.cons p181 (.cons p31393 .nil)))) (by decide +kernel)
private theorem p8500471037 : Nat.Prime 8500471037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (125006927, 1)]) (.cons p2 (.cons p17 (.cons p125006927 .nil))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p52973 : Nat.Prime 52973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4250235683 : Nat.Prime 4250235683 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (521, 1), (52973, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p521 (.cons p52973 .nil))))) (by decide +kernel)
private theorem p8500471367 : Nat.Prime 8500471367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4250235683, 1)]) (.cons p2 (.cons p4250235683 .nil)) (by decide +kernel)
private theorem row23048 : Covered 23048 23049 :=
  one (certified_pair (j:=23048) (d:=165) p8500471037 p8500471367 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p443603 : Nat.Prime 443603 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1), (757, 1)]) (.cons p2 (.cons p293 (.cons p757 .nil))) (by decide +kernel)
private theorem p8501207893 : Nat.Prime 8501207893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1597, 1), (443603, 1)]) (.cons p2 (.cons p3 (.cons p1597 (.cons p443603 .nil)))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p5563 : Nat.Prime 5563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p8501209711 : Nat.Prime 8501209711 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (383, 1), (5563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p383 (.cons p5563 .nil))))))) (by decide +kernel)
private theorem row23049 : Covered 23049 23050 :=
  one (certified_pair (j:=23049) (d:=909) p8501207893 p8501209711 (by decide +kernel))
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p779137 : Nat.Prime 779137 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 1), (2029, 1)]) (.cons p2 (.cons p3 (.cons p2029 .nil))) (by decide +kernel)
private theorem p3116549 : Nat.Prime 3116549 :=
  certified_prime (a:=2) (f:=[(2, 2), (779137, 1)]) (.cons p2 (.cons p779137 .nil)) (by decide +kernel)
private theorem p193226039 : Nat.Prime 193226039 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (3116549, 1)]) (.cons p2 (.cons p31 (.cons p3116549 .nil))) (by decide +kernel)
private theorem p8501945717 : Nat.Prime 8501945717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (193226039, 1)]) (.cons p2 (.cons p11 (.cons p193226039 .nil))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p8501947151 : Nat.Prime 8501947151 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 2), (107, 1), (277, 1), (5737, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p277 (.cons p5737 .nil))))) (by decide +kernel)
private theorem row23050 : Covered 23050 23051 :=
  one (certified_pair (j:=23050) (d:=717) p8501945717 p8501947151 (by decide +kernel))
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p18637 : Nat.Prime 18637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p228113 : Nat.Prime 228113 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (269, 1)]) (.cons p2 (.cons p53 (.cons p269 .nil))) (by decide +kernel)
private theorem p8502683963 : Nat.Prime 8502683963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (18637, 1), (228113, 1)]) (.cons p2 (.cons p18637 (.cons p228113 .nil))) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p43997 : Nat.Prime 43997 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (647, 1)]) (.cons p2 (.cons p17 (.cons p647 .nil))) (by decide +kernel)
private theorem p8502684233 : Nat.Prime 8502684233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (17, 1), (29, 1), (43997, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p29 (.cons p43997 .nil))))) (by decide +kernel)
private theorem row23051 : Covered 23051 23052 :=
  one (certified_pair (j:=23051) (d:=135) p8502683963 p8502684233 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p8503421767 : Nat.Prime 8503421767 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (2887, 1), (3691, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p2887 (.cons p3691 .nil)))))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p141723697 : Nat.Prime 141723697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (29, 1), (53, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p53 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p8503421821 : Nat.Prime 8503421821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (141723697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p141723697 .nil)))) (by decide +kernel)
private theorem row23052 : Covered 23052 23053 :=
  one (certified_pair (j:=23052) (d:=27) p8503421767 p8503421821 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p17333 : Nat.Prime 17333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (619, 1)]) (.cons p2 (.cons p7 (.cons p619 .nil))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p20443 : Nat.Prime 20443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p3407 .nil))) (by decide +kernel)
private theorem p245317 : Nat.Prime 245317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (20443, 1)]) (.cons p2 (.cons p3 (.cons p20443 .nil))) (by decide +kernel)
private theorem p8504159123 : Nat.Prime 8504159123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17333, 1), (245317, 1)]) (.cons p2 (.cons p17333 (.cons p245317 .nil))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p8504159921 : Nat.Prime 8504159921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (67, 1), (137, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p67 (.cons p137 (.cons p313 .nil)))))) (by decide +kernel)
private theorem row23053 : Covered 23053 23054 :=
  one (certified_pair (j:=23053) (d:=399) p8504159123 p8504159921 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p55439 : Nat.Prime 55439 :=
  certified_prime (a:=13) (f:=[(2, 1), (53, 1), (523, 1)]) (.cons p2 (.cons p53 (.cons p523 .nil))) (by decide +kernel)
private theorem p8504896991 : Nat.Prime 8504896991 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (23, 2), (29, 1), (55439, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p29 (.cons p55439 .nil))))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p32371 : Nat.Prime 32371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p83 .nil))))) (by decide +kernel)
private theorem p8504897573 : Nat.Prime 8504897573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (3457, 1), (32371, 1)]) (.cons p2 (.cons p19 (.cons p3457 (.cons p32371 .nil)))) (by decide +kernel)
private theorem row23054 : Covered 23054 23055 :=
  one (certified_pair (j:=23054) (d:=291) p8504896991 p8504897573 (by decide +kernel))
private theorem p1410553 : Nat.Prime 1410553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p137 .nil))))) (by decide +kernel)
private theorem p8505634591 : Nat.Prime 8505634591 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (67, 1), (1410553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p1410553 .nil))))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p65551 : Nat.Prime 65551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p8505635557 : Nat.Prime 8505635557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (983, 1), (65551, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p983 (.cons p65551 .nil))))) (by decide +kernel)
private theorem row23055 : Covered 23055 23056 :=
  one (certified_pair (j:=23055) (d:=483) p8505634591 p8505635557 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p269189 : Nat.Prime 269189 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (389, 1)]) (.cons p2 (.cons p173 (.cons p389 .nil))) (by decide +kernel)
private theorem p53837801 : Nat.Prime 53837801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (269189, 1)]) (.cons p2 (.cons p5 (.cons p269189 .nil))) (by decide +kernel)
private theorem p8506372559 : Nat.Prime 8506372559 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (79, 1), (53837801, 1)]) (.cons p2 (.cons p79 (.cons p53837801 .nil))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p31091 : Nat.Prime 31091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3109, 1)]) (.cons p2 (.cons p5 (.cons p3109 .nil))) (by decide +kernel)
private theorem p68399 : Nat.Prime 68399 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (3109, 1)]) (.cons p2 (.cons p11 (.cons p3109 .nil))) (by decide +kernel)
private theorem p8506373237 : Nat.Prime 8506373237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31091, 1), (68399, 1)]) (.cons p2 (.cons p31091 (.cons p68399 .nil))) (by decide +kernel)
private theorem row23056 : Covered 23056 23057 :=
  one (certified_pair (j:=23056) (d:=339) p8506372559 p8506373237 (by decide +kernel))
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12983 : Nat.Prime 12983 :=
  certified_prime (a:=5) (f:=[(2, 1), (6491, 1)]) (.cons p2 (.cons p6491 .nil)) (by decide +kernel)
private theorem p8507110751 : Nat.Prime 8507110751 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (5, 3), (2621, 1), (12983, 1)]) (.cons p2 (.cons p5 (.cons p2621 (.cons p12983 .nil)))) (by decide +kernel)
private theorem p8507110757 : Nat.Prime 8507110757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (107, 2), (431, 2)]) (.cons p2 (.cons p107 (.cons p431 .nil))) (by decide +kernel)
private theorem row23057 : Covered 23057 23058 :=
  one (certified_pair (j:=23057) (d:=3) p8507110751 p8507110757 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p1056613 : Nat.Prime 1056613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (191, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p461 .nil)))) (by decide +kernel)
private theorem p23245487 : Nat.Prime 23245487 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1056613, 1)]) (.cons p2 (.cons p11 (.cons p1056613 .nil))) (by decide +kernel)
private theorem p8507848243 : Nat.Prime 8507848243 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (23245487, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p23245487 .nil)))) (by decide +kernel)
private theorem p171253 : Nat.Prime 171253 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (67, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p71 .nil)))) (by decide +kernel)
private theorem p8507849041 : Nat.Prime 8507849041 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (23, 1), (171253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p171253 .nil))))) (by decide +kernel)
private theorem row23058 : Covered 23058 23059 :=
  one (certified_pair (j:=23058) (d:=399) p8507848243 p8507849041 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p8508586421 : Nat.Prime 8508586421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (193, 1), (239, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p193 (.cons p239 (.cons p401 .nil)))))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p15373 : Nat.Prime 15373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p55250563 : Nat.Prime 55250563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (599, 1), (15373, 1)]) (.cons p2 (.cons p3 (.cons p599 (.cons p15373 .nil)))) (by decide +kernel)
private theorem p8508586703 : Nat.Prime 8508586703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (55250563, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p55250563 .nil)))) (by decide +kernel)
private theorem row23059 : Covered 23059 23060 :=
  one (certified_pair (j:=23059) (d:=141) p8508586421 p8508586703 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p3658351 : Nat.Prime 3658351 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 2), (29, 3)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p8509324427 : Nat.Prime 8509324427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1163, 1), (3658351, 1)]) (.cons p2 (.cons p1163 (.cons p3658351 .nil))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p12379 : Nat.Prime 12379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p2063 .nil))) (by decide +kernel)
private theorem p8509324601 : Nat.Prime 8509324601 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 2), (7, 1), (491, 1), (12379, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p491 (.cons p12379 .nil))))) (by decide +kernel)
private theorem row23060 : Covered 23060 23061 :=
  one (certified_pair (j:=23060) (d:=87) p8509324427 p8509324601 (by decide +kernel))
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p319159 : Nat.Prime 319159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p149 .nil))))) (by decide +kernel)
private theorem p1276637 : Nat.Prime 1276637 :=
  certified_prime (a:=2) (f:=[(2, 2), (319159, 1)]) (.cons p2 (.cons p319159 .nil)) (by decide +kernel)
private theorem p8510062243 : Nat.Prime 8510062243 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (101, 1), (1276637, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p101 (.cons p1276637 .nil))))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p8510062753 : Nat.Prime 8510062753 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (37, 1), (389, 1), (2053, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p389 (.cons p2053 .nil))))) (by decide +kernel)
private theorem row23061 : Covered 23061 23062 :=
  one (certified_pair (j:=23061) (d:=255) p8510062243 p8510062753 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p8510799251 : Nat.Prime 8510799251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (17, 1), (23, 1), (83, 1), (1049, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p83 (.cons p1049 .nil)))))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p531925111 : Nat.Prime 531925111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (353, 1), (5581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p353 (.cons p5581 .nil))))) (by decide +kernel)
private theorem p8510801777 : Nat.Prime 8510801777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (531925111, 1)]) (.cons p2 (.cons p531925111 .nil)) (by decide +kernel)
private theorem row23062 : Covered 23062 23063 :=
  one (certified_pair (j:=23062) (d:=1263) p8510799251 p8510801777 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p9227 : Nat.Prime 9227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (659, 1)]) (.cons p2 (.cons p7 (.cons p659 .nil))) (by decide +kernel)
private theorem p8511538421 : Nat.Prime 8511538421 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (599, 1), (9227, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p599 (.cons p9227 .nil)))))) (by decide +kernel)
private theorem p528667 : Nat.Prime 528667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (71, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 (.cons p73 .nil))))) (by decide +kernel)
private theorem p4255769351 : Nat.Prime 4255769351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (23, 1), (528667, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p528667 .nil))))) (by decide +kernel)
private theorem p8511538703 : Nat.Prime 8511538703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4255769351, 1)]) (.cons p2 (.cons p4255769351 .nil)) (by decide +kernel)
private theorem row23063 : Covered 23063 23064 :=
  one (certified_pair (j:=23063) (d:=141) p8511538421 p8511538703 (by decide +kernel))
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p161309 : Nat.Prime 161309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (823, 1)]) (.cons p2 (.cons p7 (.cons p823 .nil))) (by decide +kernel)
private theorem p8512275931 : Nat.Prime 8512275931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1759, 1), (161309, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1759 (.cons p161309 .nil))))) (by decide +kernel)
private theorem p59281 : Nat.Prime 59281 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p8512277353 : Nat.Prime 8512277353 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (31, 1), (193, 1), (59281, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p193 (.cons p59281 .nil))))) (by decide +kernel)
private theorem row23064 : Covered 23064 23065 :=
  one (certified_pair (j:=23064) (d:=711) p8512275931 p8512277353 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p12391 : Nat.Prime 12391 :=
  certified_prime (a:=26) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p7781549 : Nat.Prime 7781549 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (12391, 1)]) (.cons p2 (.cons p157 (.cons p12391 .nil))) (by decide +kernel)
private theorem p8513014607 : Nat.Prime 8513014607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (547, 1), (7781549, 1)]) (.cons p2 (.cons p547 (.cons p7781549 .nil))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p8513014901 : Nat.Prime 8513014901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (881, 1), (7433, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p881 (.cons p7433 .nil))))) (by decide +kernel)
private theorem row23065 : Covered 23065 23066 :=
  one (certified_pair (j:=23065) (d:=147) p8513014607 p8513014901 (by decide +kernel))
private theorem p11969 : Nat.Prime 11969 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (17, 1)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p143629 : Nat.Prime 143629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11969, 1)]) (.cons p2 (.cons p3 (.cons p11969 .nil))) (by decide +kernel)
private theorem p4256876303 : Nat.Prime 4256876303 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (73, 1), (143629, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p73 (.cons p143629 .nil))))) (by decide +kernel)
private theorem p8513752607 : Nat.Prime 8513752607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4256876303, 1)]) (.cons p2 (.cons p4256876303 .nil)) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p18121 : Nat.Prime 18121 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p8513753189 : Nat.Prime 8513753189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (73, 1), (1609, 1), (18121, 1)]) (.cons p2 (.cons p73 (.cons p1609 (.cons p18121 .nil)))) (by decide +kernel)
private theorem row23066 : Covered 23066 23067 :=
  one (certified_pair (j:=23066) (d:=291) p8513752607 p8513753189 (by decide +kernel))
private theorem p149377 : Nat.Prime 149377 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p389 .nil))) (by decide +kernel)
private theorem p28381631 : Nat.Prime 28381631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (149377, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p149377 .nil)))) (by decide +kernel)
private theorem p1419081551 : Nat.Prime 1419081551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (28381631, 1)]) (.cons p2 (.cons p5 (.cons p28381631 .nil))) (by decide +kernel)
private theorem p8514489307 : Nat.Prime 8514489307 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1419081551, 1)]) (.cons p2 (.cons p3 (.cons p1419081551 .nil))) (by decide +kernel)
private theorem p28393 : Nat.Prime 28393 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8514492841 : Nat.Prime 8514492841 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (7, 2), (17, 1), (28393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p28393 .nil)))))) (by decide +kernel)
private theorem row23067 : Covered 23067 23068 :=
  one (certified_pair (j:=23067) (d:=1767) p8514489307 p8514492841 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p185113657 : Nat.Prime 185113657 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 1), (13, 1), (19, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p1487 .nil)))))) (by decide +kernel)
private theorem p8515228223 : Nat.Prime 8515228223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (185113657, 1)]) (.cons p2 (.cons p23 (.cons p185113657 .nil))) (by decide +kernel)
private theorem p436231 : Nat.Prime 436231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p131 .nil))))) (by decide +kernel)
private theorem p6979697 : Nat.Prime 6979697 :=
  certified_prime (a:=3) (f:=[(2, 4), (436231, 1)]) (.cons p2 (.cons p436231 .nil)) (by decide +kernel)
private theorem p8515230341 : Nat.Prime 8515230341 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (61, 1), (6979697, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p6979697 .nil)))) (by decide +kernel)
private theorem row23068 : Covered 23068 23069 :=
  one (certified_pair (j:=23068) (d:=1059) p8515228223 p8515230341 (by decide +kernel))
private theorem p383533 : Nat.Prime 383533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p8515966733 : Nat.Prime 8515966733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (61, 1), (383533, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p61 (.cons p383533 .nil))))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p595939 : Nat.Prime 595939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (2027, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2027 .nil)))) (by decide +kernel)
private theorem p8515968311 : Nat.Prime 8515968311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (1429, 1), (595939, 1)]) (.cons p2 (.cons p5 (.cons p1429 (.cons p595939 .nil)))) (by decide +kernel)
private theorem row23069 : Covered 23069 23070 :=
  one (certified_pair (j:=23069) (d:=789) p8515966733 p8515968311 (by decide +kernel))
private theorem p285949 : Nat.Prime 285949 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (13, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p8516705017 : Nat.Prime 8516705017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (73, 1), (285949, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p73 (.cons p285949 .nil))))) (by decide +kernel)
private theorem p132721 : Nat.Prime 132721 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 .nil))))) (by decide +kernel)
private theorem p8516706571 : Nat.Prime 8516706571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (31, 1), (132721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 (.cons p132721 .nil)))))) (by decide +kernel)
private theorem row23070 : Covered 23070 23071 :=
  one (certified_pair (j:=23070) (d:=777) p8516705017 p8516706571 (by decide +kernel))
private theorem p21617 : Nat.Prime 21617 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p193 .nil))) (by decide +kernel)
private theorem p8517443873 : Nat.Prime 8517443873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (1759, 1), (21617, 1)]) (.cons p2 (.cons p7 (.cons p1759 (.cons p21617 .nil)))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p99661 : Nat.Prime 99661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p151 .nil))))) (by decide +kernel)
private theorem p597967 : Nat.Prime 597967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (99661, 1)]) (.cons p2 (.cons p3 (.cons p99661 .nil))) (by decide +kernel)
private theorem p3587803 : Nat.Prime 3587803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (597967, 1)]) (.cons p2 (.cons p3 (.cons p597967 .nil))) (by decide +kernel)
private theorem p8517444323 : Nat.Prime 8517444323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1187, 1), (3587803, 1)]) (.cons p2 (.cons p1187 (.cons p3587803 .nil))) (by decide +kernel)
private theorem row23071 : Covered 23071 23072 :=
  one (certified_pair (j:=23071) (d:=225) p8517443873 p8517444323 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p71387 : Nat.Prime 71387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (5099, 1)]) (.cons p2 (.cons p7 (.cons p5099 .nil))) (by decide +kernel)
private theorem p8518182389 : Nat.Prime 8518182389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (1297, 1), (71387, 1)]) (.cons p2 (.cons p23 (.cons p1297 (.cons p71387 .nil)))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p55501 : Nat.Prime 55501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p8518182479 : Nat.Prime 8518182479 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (13, 1), (5903, 1), (55501, 1)]) (.cons p2 (.cons p13 (.cons p5903 (.cons p55501 .nil)))) (by decide +kernel)
private theorem row23072 : Covered 23072 23073 :=
  one (certified_pair (j:=23072) (d:=45) p8518182389 p8518182479 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p36373 : Nat.Prime 36373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p433 .nil)))) (by decide +kernel)
private theorem p8518920331 : Nat.Prime 8518920331 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (211, 1), (36373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p211 (.cons p36373 .nil)))))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p224513 : Nat.Prime 224513 :=
  certified_prime (a:=3) (f:=[(2, 8), (877, 1)]) (.cons p2 (.cons p877 .nil)) (by decide +kernel)
private theorem p8518921273 : Nat.Prime 8518921273 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 2), (17, 1), (31, 1), (224513, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p224513 .nil))))) (by decide +kernel)
private theorem row23073 : Covered 23073 23074 :=
  one (certified_pair (j:=23073) (d:=471) p8518920331 p8518921273 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8519658113 : Nat.Prime 8519658113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (7, 1), (43, 1), (397, 1), (557, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p397 (.cons p557 .nil))))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p851966029 : Nat.Prime 851966029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (89, 1), (139, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p139 (.cons p1913 .nil))))) (by decide +kernel)
private theorem p8519660291 : Nat.Prime 8519660291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (851966029, 1)]) (.cons p2 (.cons p5 (.cons p851966029 .nil))) (by decide +kernel)
private theorem row23074 : Covered 23074 23075 :=
  one (certified_pair (j:=23074) (d:=1089) p8519658113 p8519660291 (by decide +kernel))
private theorem p1136053 : Nat.Prime 1136053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p157 .nil)))) (by decide +kernel)
private theorem p852039751 : Nat.Prime 852039751 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 3), (1136053, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1136053 .nil)))) (by decide +kernel)
private theorem p8520397511 : Nat.Prime 8520397511 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (852039751, 1)]) (.cons p2 (.cons p5 (.cons p852039751 .nil))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p9638459 : Nat.Prime 9638459 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1), (1873, 1)]) (.cons p2 (.cons p31 (.cons p83 (.cons p1873 .nil)))) (by decide +kernel)
private theorem p8520397757 : Nat.Prime 8520397757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (9638459, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p9638459 .nil)))) (by decide +kernel)
private theorem row23075 : Covered 23075 23076 :=
  one (certified_pair (j:=23075) (d:=123) p8520397511 p8520397757 (by decide +kernel))
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7691 : Nat.Prime 7691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p769 .nil))) (by decide +kernel)
private theorem p15383 : Nat.Prime 15383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7691, 1)]) (.cons p2 (.cons p7691 .nil)) (by decide +kernel)
private theorem p1420189327 : Nat.Prime 1420189327 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (23, 1), (223, 1), (15383, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p223 (.cons p15383 .nil))))) (by decide +kernel)
private theorem p8521135963 : Nat.Prime 8521135963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1420189327, 1)]) (.cons p2 (.cons p3 (.cons p1420189327 .nil))) (by decide +kernel)
private theorem p95881 : Nat.Prime 95881 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p47 .nil))))) (by decide +kernel)
private theorem p8521136233 : Nat.Prime 8521136233 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (23, 2), (95881, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p95881 .nil))))) (by decide +kernel)
private theorem row23076 : Covered 23076 23077 :=
  one (certified_pair (j:=23076) (d:=135) p8521135963 p8521136233 (by decide +kernel))
private theorem p39383 : Nat.Prime 39383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p97 .nil)))) (by decide +kernel)
private theorem p551363 : Nat.Prime 551363 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (39383, 1)]) (.cons p2 (.cons p7 (.cons p39383 .nil))) (by decide +kernel)
private theorem p1102727 : Nat.Prime 1102727 :=
  certified_prime (a:=5) (f:=[(2, 1), (551363, 1)]) (.cons p2 (.cons p551363 .nil)) (by decide +kernel)
private theorem p26465449 : Nat.Prime 26465449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1102727, 1)]) (.cons p2 (.cons p3 (.cons p1102727 .nil))) (by decide +kernel)
private theorem p8521874579 : Nat.Prime 8521874579 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (23, 1), (26465449, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p26465449 .nil)))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p40970551 : Nat.Prime 40970551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (71, 1), (3847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p3847 .nil))))) (by decide +kernel)
private theorem p8521874609 : Nat.Prime 8521874609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (40970551, 1)]) (.cons p2 (.cons p13 (.cons p40970551 .nil))) (by decide +kernel)
private theorem row23077 : Covered 23077 23078 :=
  one (certified_pair (j:=23077) (d:=15) p8521874579 p8521874609 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1330411 : Nat.Prime 1330411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p727 .nil))))) (by decide +kernel)
private theorem p8522612867 : Nat.Prime 8522612867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3203, 1), (1330411, 1)]) (.cons p2 (.cons p3203 (.cons p1330411 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p66582917 : Nat.Prime 66582917 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1), (59, 1), (479, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p59 (.cons p479 .nil))))) (by decide +kernel)
private theorem p8522613377 : Nat.Prime 8522613377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (66582917, 1)]) (.cons p2 (.cons p66582917 .nil)) (by decide +kernel)
private theorem row23078 : Covered 23078 23079 :=
  one (certified_pair (j:=23078) (d:=255) p8522612867 p8522613377 (by decide +kernel))
private theorem p85411 : Nat.Prime 85411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p73 .nil))))) (by decide +kernel)
private theorem p512467 : Nat.Prime 512467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (85411, 1)]) (.cons p2 (.cons p3 (.cons p85411 .nil))) (by decide +kernel)
private theorem p710279263 : Nat.Prime 710279263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (512467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p512467 .nil))))) (by decide +kernel)
private theorem p8523351157 : Nat.Prime 8523351157 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (710279263, 1)]) (.cons p2 (.cons p3 (.cons p710279263 .nil))) (by decide +kernel)
private theorem p62801 : Nat.Prime 62801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p18212291 : Nat.Prime 18212291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (62801, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p62801 .nil)))) (by decide +kernel)
private theorem p473519567 : Nat.Prime 473519567 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (18212291, 1)]) (.cons p2 (.cons p13 (.cons p18212291 .nil))) (by decide +kernel)
private theorem p8523352207 : Nat.Prime 8523352207 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (473519567, 1)]) (.cons p2 (.cons p3 (.cons p473519567 .nil))) (by decide +kernel)
private theorem row23079 : Covered 23079 23080 :=
  one (certified_pair (j:=23079) (d:=525) p8523351157 p8523352207 (by decide +kernel))
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p8011363 : Nat.Prime 8011363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (547, 1), (2441, 1)]) (.cons p2 (.cons p3 (.cons p547 (.cons p2441 .nil)))) (by decide +kernel)
private theorem p608863589 : Nat.Prime 608863589 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (8011363, 1)]) (.cons p2 (.cons p19 (.cons p8011363 .nil))) (by decide +kernel)
private theorem p8524090247 : Nat.Prime 8524090247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (608863589, 1)]) (.cons p2 (.cons p7 (.cons p608863589 .nil))) (by decide +kernel)
private theorem p7749173 : Nat.Prime 7749173 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2), (877, 1)]) (.cons p2 (.cons p47 (.cons p877 .nil))) (by decide +kernel)
private theorem p8524090301 : Nat.Prime 8524090301 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (7749173, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7749173 .nil)))) (by decide +kernel)
private theorem row23080 : Covered 23080 23081 :=
  one (certified_pair (j:=23080) (d:=27) p8524090247 p8524090301 (by decide +kernel))
private theorem p30017003 : Nat.Prime 30017003 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (41, 1), (61, 1), (353, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p61 (.cons p353 .nil))))) (by decide +kernel)
private theorem p8524828853 : Nat.Prime 8524828853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (71, 1), (30017003, 1)]) (.cons p2 (.cons p71 (.cons p30017003 .nil))) (by decide +kernel)
private theorem p67967 : Nat.Prime 67967 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1999, 1)]) (.cons p2 (.cons p17 (.cons p1999 .nil))) (by decide +kernel)
private theorem p8524828943 : Nat.Prime 8524828943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 2), (31, 1), (67967, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p31 (.cons p67967 .nil))))) (by decide +kernel)
private theorem row23081 : Covered 23081 23082 :=
  one (certified_pair (j:=23081) (d:=45) p8524828853 p8524828943 (by decide +kernel))
private theorem p41969 : Nat.Prime 41969 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (61, 1)]) (.cons p2 (.cons p43 (.cons p61 .nil))) (by decide +kernel)
private theorem p83939 : Nat.Prime 83939 :=
  certified_prime (a:=2) (f:=[(2, 1), (41969, 1)]) (.cons p2 (.cons p41969 .nil)) (by decide +kernel)
private theorem p167879 : Nat.Prime 167879 :=
  certified_prime (a:=23) (f:=[(2, 1), (83939, 1)]) (.cons p2 (.cons p83939 .nil)) (by decide +kernel)
private theorem p8525567137 : Nat.Prime 8525567137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (23, 2), (167879, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p167879 .nil)))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p577613 : Nat.Prime 577613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (421, 1)]) (.cons p2 (.cons p7 (.cons p421 .nil))) (by decide +kernel)
private theorem p94728533 : Nat.Prime 94728533 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (577613, 1)]) (.cons p2 (.cons p41 (.cons p577613 .nil))) (by decide +kernel)
private theorem p8525567971 : Nat.Prime 8525567971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (94728533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p94728533 .nil)))) (by decide +kernel)
private theorem row23082 : Covered 23082 23083 :=
  one (certified_pair (j:=23082) (d:=417) p8525567137 p8525567971 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p13259 : Nat.Prime 13259 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (947, 1)]) (.cons p2 (.cons p7 (.cons p947 .nil))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p24733 : Nat.Prime 24733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p8526306023 : Nat.Prime 8526306023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (13259, 1), (24733, 1)]) (.cons p2 (.cons p13 (.cons p13259 (.cons p24733 .nil)))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p16249 : Nat.Prime 16249 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p64997 : Nat.Prime 64997 :=
  certified_prime (a:=2) (f:=[(2, 2), (16249, 1)]) (.cons p2 (.cons p16249 .nil)) (by decide +kernel)
private theorem p8526306461 : Nat.Prime 8526306461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (937, 1), (64997, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p937 (.cons p64997 .nil))))) (by decide +kernel)
private theorem row23083 : Covered 23083 23084 :=
  one (certified_pair (j:=23083) (d:=219) p8526306023 p8526306461 (by decide +kernel))
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p22783 : Nat.Prime 22783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p3797 .nil))) (by decide +kernel)
private theorem p1458113 : Nat.Prime 1458113 :=
  certified_prime (a:=3) (f:=[(2, 6), (22783, 1)]) (.cons p2 (.cons p22783 .nil)) (by decide +kernel)
private theorem p125397719 : Nat.Prime 125397719 :=
  certified_prime (a:=13) (f:=[(2, 1), (43, 1), (1458113, 1)]) (.cons p2 (.cons p43 (.cons p1458113 .nil))) (by decide +kernel)
private theorem p8527044893 : Nat.Prime 8527044893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (125397719, 1)]) (.cons p2 (.cons p17 (.cons p125397719 .nil))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p2591807 : Nat.Prime 2591807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (53, 1), (499, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p499 .nil)))) (by decide +kernel)
private theorem p8527045031 : Nat.Prime 8527045031 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (47, 1), (2591807, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p2591807 .nil))))) (by decide +kernel)
private theorem row23084 : Covered 23084 23085 :=
  one (certified_pair (j:=23084) (d:=69) p8527044893 p8527045031 (by decide +kernel))
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p336163 : Nat.Prime 336163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (179, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p313 .nil)))) (by decide +kernel)
private theorem p203042453 : Nat.Prime 203042453 :=
  certified_prime (a:=2) (f:=[(2, 2), (151, 1), (336163, 1)]) (.cons p2 (.cons p151 (.cons p336163 .nil))) (by decide +kernel)
private theorem p8527783027 : Nat.Prime 8527783027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (203042453, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p203042453 .nil)))) (by decide +kernel)
private theorem p2368829 : Nat.Prime 2368829 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (7691, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p7691 .nil)))) (by decide +kernel)
private theorem p8527784401 : Nat.Prime 8527784401 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 2), (5, 2), (2368829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2368829 .nil)))) (by decide +kernel)
private theorem row23085 : Covered 23085 23086 :=
  one (certified_pair (j:=23085) (d:=687) p8527783027 p8527784401 (by decide +kernel))
private theorem p1014817 : Nat.Prime 1014817 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (11, 1), (31, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8528522069 : Nat.Prime 8528522069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (191, 1), (1014817, 1)]) (.cons p2 (.cons p11 (.cons p191 (.cons p1014817 .nil)))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p55380019 : Nat.Prime 55380019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (349, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p349 (.cons p499 .nil))))) (by decide +kernel)
private theorem p8528522927 : Nat.Prime 8528522927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (55380019, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p55380019 .nil)))) (by decide +kernel)
private theorem row23086 : Covered 23086 23087 :=
  one (certified_pair (j:=23086) (d:=429) p8528522069 p8528522927 (by decide +kernel))
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p454991 : Nat.Prime 454991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (173, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p263 .nil)))) (by decide +kernel)
private theorem p8529261287 : Nat.Prime 8529261287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (103, 1), (454991, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p103 (.cons p454991 .nil))))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p14705623 : Nat.Prime 14705623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (439, 1), (1861, 1)]) (.cons p2 (.cons p3 (.cons p439 (.cons p1861 .nil)))) (by decide +kernel)
private theorem p8529261341 : Nat.Prime 8529261341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (14705623, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p14705623 .nil)))) (by decide +kernel)
private theorem row23087 : Covered 23087 23088 :=
  one (certified_pair (j:=23087) (d:=27) p8529261287 p8529261341 (by decide +kernel))
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p8529999787 : Nat.Prime 8529999787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (11, 2), (283, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p283 (.cons p659 .nil)))))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p284561 : Nat.Prime 284561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (3557, 1)]) (.cons p2 (.cons p5 (.cons p3557 .nil))) (by decide +kernel)
private theorem p8530000537 : Nat.Prime 8530000537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (1249, 1), (284561, 1)]) (.cons p2 (.cons p3 (.cons p1249 (.cons p284561 .nil)))) (by decide +kernel)
private theorem row23088 : Covered 23088 23089 :=
  one (certified_pair (j:=23088) (d:=375) p8529999787 p8530000537 (by decide +kernel))
private theorem p11503 : Nat.Prime 11503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p391103 : Nat.Prime 391103 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (11503, 1)]) (.cons p2 (.cons p17 (.cons p11503 .nil))) (by decide +kernel)
private theorem p8530738637 : Nat.Prime 8530738637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (41, 1), (391103, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p41 (.cons p391103 .nil))))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p40239337 : Nat.Prime 40239337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1123, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p1123 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p4265369723 : Nat.Prime 4265369723 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (40239337, 1)]) (.cons p2 (.cons p53 (.cons p40239337 .nil))) (by decide +kernel)
private theorem p8530739447 : Nat.Prime 8530739447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4265369723, 1)]) (.cons p2 (.cons p4265369723 .nil)) (by decide +kernel)
private theorem row23089 : Covered 23089 23090 :=
  one (certified_pair (j:=23089) (d:=405) p8530738637 p8530739447 (by decide +kernel))
private theorem p1061129 : Nat.Prime 1061129 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (73, 1), (79, 1)]) (.cons p2 (.cons p23 (.cons p73 (.cons p79 .nil)))) (by decide +kernel)
private theorem p31833871 : Nat.Prime 31833871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1061129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1061129 .nil)))) (by decide +kernel)
private theorem p8531477429 : Nat.Prime 8531477429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (31833871, 1)]) (.cons p2 (.cons p67 (.cons p31833871 .nil))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p7027577 : Nat.Prime 7027577 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (43, 1), (659, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p659 .nil)))) (by decide +kernel)
private theorem p8531478479 : Nat.Prime 8531478479 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (607, 1), (7027577, 1)]) (.cons p2 (.cons p607 (.cons p7027577 .nil))) (by decide +kernel)
private theorem row23090 : Covered 23090 23091 :=
  one (certified_pair (j:=23090) (d:=525) p8531477429 p8531478479 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p8532216559 : Nat.Prime 8532216559 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (181, 1), (929, 1), (2819, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p929 (.cons p2819 .nil))))) (by decide +kernel)
private theorem p7577 : Nat.Prime 7577 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1)]) (.cons p2 (.cons p947 .nil)) (by decide +kernel)
private theorem p8532217237 : Nat.Prime 8532217237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (107, 1), (877, 1), (7577, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p877 (.cons p7577 .nil))))) (by decide +kernel)
private theorem row23091 : Covered 23091 23092 :=
  one (certified_pair (j:=23091) (d:=339) p8532216559 p8532217237 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p2153699 : Nat.Prime 2153699 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (79, 1), (317, 1)]) (.cons p2 (.cons p43 (.cons p79 (.cons p317 .nil)))) (by decide +kernel)
private theorem p8532955439 : Nat.Prime 8532955439 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (283, 1), (2153699, 1)]) (.cons p2 (.cons p7 (.cons p283 (.cons p2153699 .nil)))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p14323 : Nat.Prime 14323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p20711059 : Nat.Prime 20711059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (241, 1), (14323, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p14323 .nil)))) (by decide +kernel)
private theorem p8532956309 : Nat.Prime 8532956309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (103, 1), (20711059, 1)]) (.cons p2 (.cons p103 (.cons p20711059 .nil))) (by decide +kernel)
private theorem row23092 : Covered 23092 23093 :=
  one (certified_pair (j:=23092) (d:=435) p8532955439 p8532956309 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p17067389 : Nat.Prime 17067389 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (43, 1), (449, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p43 (.cons p449 .nil))))) (by decide +kernel)
private theorem p8533694501 : Nat.Prime 8533694501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 3), (17067389, 1)]) (.cons p2 (.cons p5 (.cons p17067389 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p73369 : Nat.Prime 73369 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (1019, 1)]) (.cons p2 (.cons p3 (.cons p1019 .nil))) (by decide +kernel)
private theorem p63684293 : Nat.Prime 63684293 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (31, 1), (73369, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p73369 .nil)))) (by decide +kernel)
private theorem p8533695263 : Nat.Prime 8533695263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (67, 1), (63684293, 1)]) (.cons p2 (.cons p67 (.cons p63684293 .nil))) (by decide +kernel)
private theorem row23093 : Covered 23093 23094 :=
  one (certified_pair (j:=23093) (d:=381) p8533694501 p8533695263 (by decide +kernel))
private theorem p38821 : Nat.Prime 38821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p647 .nil)))) (by decide +kernel)
private theorem p388211 : Nat.Prime 388211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (38821, 1)]) (.cons p2 (.cons p5 (.cons p38821 .nil))) (by decide +kernel)
private theorem p3105689 : Nat.Prime 3105689 :=
  certified_prime (a:=3) (f:=[(2, 3), (388211, 1)]) (.cons p2 (.cons p388211 .nil)) (by decide +kernel)
private theorem p8534433373 : Nat.Prime 8534433373 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (229, 1), (3105689, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p3105689 .nil)))) (by decide +kernel)
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p89123 : Nat.Prime 89123 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4051, 1)]) (.cons p2 (.cons p11 (.cons p4051 .nil))) (by decide +kernel)
private theorem p534739 : Nat.Prime 534739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89123, 1)]) (.cons p2 (.cons p3 (.cons p89123 .nil))) (by decide +kernel)
private theorem p284481149 : Nat.Prime 284481149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (534739, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p534739 .nil)))) (by decide +kernel)
private theorem p8534434471 : Nat.Prime 8534434471 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (284481149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p284481149 .nil)))) (by decide +kernel)
private theorem row23094 : Covered 23094 23095 :=
  one (certified_pair (j:=23094) (d:=549) p8534433373 p8534434471 (by decide +kernel))
private theorem p14533 : Nat.Prime 14533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p18353 : Nat.Prime 18353 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (37, 1)]) (.cons p2 (.cons p31 (.cons p37 .nil))) (by decide +kernel)
private theorem p8535172769 : Nat.Prime 8535172769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (14533, 1), (18353, 1)]) (.cons p2 (.cons p14533 (.cons p18353 .nil))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p278909 : Nat.Prime 278909 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (1423, 1)]) (.cons p2 (.cons p7 (.cons p1423 .nil))) (by decide +kernel)
private theorem p8535173219 : Nat.Prime 8535173219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (107, 1), (278909, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p107 (.cons p278909 .nil))))) (by decide +kernel)
private theorem row23095 : Covered 23095 23096 :=
  one (certified_pair (j:=23095) (d:=225) p8535172769 p8535173219 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p13012061 : Nat.Prime 13012061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (193, 1), (3371, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p3371 .nil)))) (by decide +kernel)
private theorem p8535912017 : Nat.Prime 8535912017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (41, 1), (13012061, 1)]) (.cons p2 (.cons p41 (.cons p13012061 .nil))) (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p28181 : Nat.Prime 28181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1409, 1)]) (.cons p2 (.cons p5 (.cons p1409 .nil))) (by decide +kernel)
private theorem p4267956089 : Nat.Prime 4267956089 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1721, 1), (28181, 1)]) (.cons p2 (.cons p11 (.cons p1721 (.cons p28181 .nil)))) (by decide +kernel)
private theorem p8535912179 : Nat.Prime 8535912179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4267956089, 1)]) (.cons p2 (.cons p4267956089 .nil)) (by decide +kernel)
private theorem row23096 : Covered 23096 23097 :=
  one (certified_pair (j:=23096) (d:=81) p8535912017 p8535912179 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p7410287 : Nat.Prime 7410287 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (37, 1), (7703, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p7703 .nil)))) (by decide +kernel)
private theorem p355693777 : Nat.Prime 355693777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7410287, 1)]) (.cons p2 (.cons p3 (.cons p7410287 .nil))) (by decide +kernel)
private theorem p8536650649 : Nat.Prime 8536650649 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (355693777, 1)]) (.cons p2 (.cons p3 (.cons p355693777 .nil))) (by decide +kernel)
private theorem p25261 : Nat.Prime 25261 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p421 .nil)))) (by decide +kernel)
private theorem p8536651819 : Nat.Prime 8536651819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (151, 1), (373, 1), (25261, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p373 (.cons p25261 .nil))))) (by decide +kernel)
private theorem row23097 : Covered 23097 23098 :=
  one (certified_pair (j:=23097) (d:=585) p8536650649 p8536651819 (by decide +kernel))
private theorem p12959 : Nat.Prime 12959 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p13995721 : Nat.Prime 13995721 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 3), (5, 1), (12959, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12959 .nil)))) (by decide +kernel)
private theorem p8537389811 : Nat.Prime 8537389811 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (61, 1), (13995721, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p13995721 .nil)))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p19819 : Nat.Prime 19819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p8537390993 : Nat.Prime 8537390993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (19, 1), (109, 1), (19819, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p109 (.cons p19819 .nil))))) (by decide +kernel)
private theorem row23098 : Covered 23098 23099 :=
  one (certified_pair (j:=23098) (d:=591) p8537389811 p8537390993 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p3109297 : Nat.Prime 3109297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (211, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p307 .nil)))) (by decide +kernel)
private theorem p8538129563 : Nat.Prime 8538129563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1373, 1), (3109297, 1)]) (.cons p2 (.cons p1373 (.cons p3109297 .nil))) (by decide +kernel)
private theorem p172001 : Nat.Prime 172001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p8538129641 : Nat.Prime 8538129641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (73, 1), (172001, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p73 (.cons p172001 .nil))))) (by decide +kernel)
private theorem row23099 : Covered 23099 23100 :=
  one (certified_pair (j:=23099) (d:=39) p8538129563 p8538129641 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p48907 : Nat.Prime 48907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p8538868759 : Nat.Prime 8538868759 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (4157, 1), (48907, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4157 (.cons p48907 .nil))))) (by decide +kernel)
private theorem p79063601 : Nat.Prime 79063601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1), (11, 1), (17, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p8538868909 : Nat.Prime 8538868909 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 3), (79063601, 1)]) (.cons p2 (.cons p3 (.cons p79063601 .nil))) (by decide +kernel)
private theorem row23100 : Covered 23100 23101 :=
  one (certified_pair (j:=23100) (d:=75) p8538868759 p8538868909 (by decide +kernel))
private theorem p53197 : Nat.Prime 53197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p8539608017 : Nat.Prime 8539608017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (79, 1), (127, 1), (53197, 1)]) (.cons p2 (.cons p79 (.cons p127 (.cons p53197 .nil)))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p41539 : Nat.Prime 41539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p415391 : Nat.Prime 415391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (41539, 1)]) (.cons p2 (.cons p5 (.cons p41539 .nil))) (by decide +kernel)
private theorem p8539608179 : Nat.Prime 8539608179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (541, 1), (415391, 1)]) (.cons p2 (.cons p19 (.cons p541 (.cons p415391 .nil)))) (by decide +kernel)
private theorem row23101 : Covered 23101 23102 :=
  one (certified_pair (j:=23101) (d:=81) p8539608017 p8539608179 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p8540347229 : Nat.Prime 8540347229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (2473, 1), (4253, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p2473 (.cons p4253 .nil))))) (by decide +kernel)
private theorem p569053 : Nat.Prime 569053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (11, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p479 .nil)))) (by decide +kernel)
private theorem p63733937 : Nat.Prime 63733937 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (569053, 1)]) (.cons p2 (.cons p7 (.cons p569053 .nil))) (by decide +kernel)
private theorem p8540347559 : Nat.Prime 8540347559 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (67, 1), (63733937, 1)]) (.cons p2 (.cons p67 (.cons p63733937 .nil))) (by decide +kernel)
private theorem row23102 : Covered 23102 23103 :=
  one (certified_pair (j:=23102) (d:=165) p8540347229 p8540347559 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p42071 : Nat.Prime 42071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p601 .nil)))) (by decide +kernel)
private theorem p8541086137 : Nat.Prime 8541086137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (769, 1), (42071, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p769 (.cons p42071 .nil))))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p6883 : Nat.Prime 6883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p61891937 : Nat.Prime 61891937 :=
  certified_prime (a:=3) (f:=[(2, 5), (281, 1), (6883, 1)]) (.cons p2 (.cons p281 (.cons p6883 .nil))) (by decide +kernel)
private theorem p8541087307 : Nat.Prime 8541087307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (61891937, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61891937 .nil)))) (by decide +kernel)
private theorem row23103 : Covered 23103 23104 :=
  one (certified_pair (j:=23103) (d:=585) p8541086137 p8541087307 (by decide +kernel))
private theorem p578401 : Nat.Prime 578401 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p1067728247 : Nat.Prime 1067728247 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1), (578401, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p578401 .nil)))) (by decide +kernel)
private theorem p8541825977 : Nat.Prime 8541825977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1067728247, 1)]) (.cons p2 (.cons p1067728247 .nil)) (by decide +kernel)
private theorem p813817 : Nat.Prime 813817 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (89, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p127 .nil)))) (by decide +kernel)
private theorem p3255269 : Nat.Prime 3255269 :=
  certified_prime (a:=2) (f:=[(2, 2), (813817, 1)]) (.cons p2 (.cons p813817 .nil)) (by decide +kernel)
private theorem p26042153 : Nat.Prime 26042153 :=
  certified_prime (a:=3) (f:=[(2, 3), (3255269, 1)]) (.cons p2 (.cons p3255269 .nil)) (by decide +kernel)
private theorem p4270913093 : Nat.Prime 4270913093 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (26042153, 1)]) (.cons p2 (.cons p41 (.cons p26042153 .nil))) (by decide +kernel)
private theorem p8541826187 : Nat.Prime 8541826187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4270913093, 1)]) (.cons p2 (.cons p4270913093 .nil)) (by decide +kernel)
private theorem row23104 : Covered 23104 23105 :=
  one (certified_pair (j:=23104) (d:=105) p8541825977 p8541826187 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p6346631 : Nat.Prime 6346631 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (31, 1), (59, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p59 (.cons p347 .nil))))) (by decide +kernel)
private theorem p8542565327 : Nat.Prime 8542565327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (673, 1), (6346631, 1)]) (.cons p2 (.cons p673 (.cons p6346631 .nil))) (by decide +kernel)
private theorem p109717 : Nat.Prime 109717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (41, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p223 .nil)))) (by decide +kernel)
private theorem p8542565621 : Nat.Prime 8542565621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (229, 1), (109717, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p229 (.cons p109717 .nil))))) (by decide +kernel)
private theorem row23105 : Covered 23105 23106 :=
  one (certified_pair (j:=23105) (d:=147) p8542565327 p8542565621 (by decide +kernel))
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p8543304673 : Nat.Prime 8543304673 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (43, 1), (173, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p173 (.cons p1709 .nil)))))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p8543305123 : Nat.Prime 8543305123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (1783, 1), (3821, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p1783 (.cons p3821 .nil)))))) (by decide +kernel)
private theorem row23106 : Covered 23106 23107 :=
  one (certified_pair (j:=23106) (d:=225) p8543304673 p8543305123 (by decide +kernel))
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7963 : Nat.Prime 7963 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p2136011047 : Nat.Prime 2136011047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (181, 1), (7963, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p181 (.cons p7963 .nil)))))) (by decide +kernel)
private theorem p8544044189 : Nat.Prime 8544044189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2136011047, 1)]) (.cons p2 (.cons p2136011047 .nil)) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1001177 : Nat.Prime 1001177 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1), (367, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p367 .nil)))) (by decide +kernel)
private theorem p8544044519 : Nat.Prime 8544044519 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 1), (17, 1), (251, 1), (1001177, 1)]) (.cons p2 (.cons p17 (.cons p251 (.cons p1001177 .nil)))) (by decide +kernel)
private theorem row23107 : Covered 23107 23108 :=
  one (certified_pair (j:=23107) (d:=165) p8544044189 p8544044519 (by decide +kernel))
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p8544783791 : Nat.Prime 8544783791 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (167, 1), (2069, 1), (2473, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p2069 (.cons p2473 .nil))))) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p25391 : Nat.Prime 25391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2539, 1)]) (.cons p2 (.cons p5 (.cons p2539 .nil))) (by decide +kernel)
private theorem p6246187 : Nat.Prime 6246187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (25391, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p25391 .nil)))) (by decide +kernel)
private theorem p112431367 : Nat.Prime 112431367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (6246187, 1)]) (.cons p2 (.cons p3 (.cons p6246187 .nil))) (by decide +kernel)
private theorem p8544783893 : Nat.Prime 8544783893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (112431367, 1)]) (.cons p2 (.cons p19 (.cons p112431367 .nil))) (by decide +kernel)
private theorem row23108 : Covered 23108 23109 :=
  one (certified_pair (j:=23108) (d:=51) p8544783791 p8544783893 (by decide +kernel))
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p8545523251 : Nat.Prime 8545523251 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 3), (11, 1), (373, 1), (2777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p373 (.cons p2777 .nil)))))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8545523473 : Nat.Prime 8545523473 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (43, 1), (541, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p541 (.cons p2551 .nil))))) (by decide +kernel)
private theorem row23109 : Covered 23109 23110 :=
  one (certified_pair (j:=23109) (d:=111) p8545523251 p8545523473 (by decide +kernel))
private theorem p5779 : Nat.Prime 5779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p23117 : Nat.Prime 23117 :=
  certified_prime (a:=2) (f:=[(2, 2), (5779, 1)]) (.cons p2 (.cons p5779 .nil)) (by decide +kernel)
private theorem p534141403 : Nat.Prime 534141403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3851, 1), (23117, 1)]) (.cons p2 (.cons p3 (.cons p3851 (.cons p23117 .nil)))) (by decide +kernel)
private theorem p8546262449 : Nat.Prime 8546262449 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (534141403, 1)]) (.cons p2 (.cons p534141403 .nil)) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p786659 : Nat.Prime 786659 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (1361, 1)]) (.cons p2 (.cons p17 (.cons p1361 .nil))) (by decide +kernel)
private theorem p4273131689 : Nat.Prime 4273131689 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (97, 1), (786659, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p786659 .nil)))) (by decide +kernel)
private theorem p8546263379 : Nat.Prime 8546263379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4273131689, 1)]) (.cons p2 (.cons p4273131689 .nil)) (by decide +kernel)
private theorem row23110 : Covered 23110 23111 :=
  one (certified_pair (j:=23110) (d:=465) p8546262449 p8546263379 (by decide +kernel))
private theorem p5309 : Nat.Prime 5309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1327, 1)]) (.cons p2 (.cons p1327 .nil)) (by decide +kernel)
private theorem p9779179 : Nat.Prime 9779179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (307, 1), (5309, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p5309 .nil)))) (by decide +kernel)
private theorem p8547002447 : Nat.Prime 8547002447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (23, 1), (9779179, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p9779179 .nil)))) (by decide +kernel)
private theorem p5087501 : Nat.Prime 5087501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 5), (11, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p10175003 : Nat.Prime 10175003 :=
  certified_prime (a:=2) (f:=[(2, 1), (5087501, 1)]) (.cons p2 (.cons p5087501 .nil)) (by decide +kernel)
private theorem p305250091 : Nat.Prime 305250091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (10175003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10175003 .nil)))) (by decide +kernel)
private theorem p8547002549 : Nat.Prime 8547002549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (305250091, 1)]) (.cons p2 (.cons p7 (.cons p305250091 .nil))) (by decide +kernel)
private theorem row23111 : Covered 23111 23112 :=
  one (certified_pair (j:=23111) (d:=51) p8547002447 p8547002549 (by decide +kernel))
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p29741 : Nat.Prime 29741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1487, 1)]) (.cons p2 (.cons p5 (.cons p1487 .nil))) (by decide +kernel)
private theorem p8547741847 : Nat.Prime 8547741847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (2281, 1), (29741, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2281 (.cons p29741 .nil))))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p59833 : Nat.Prime 59833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p8547742381 : Nat.Prime 8547742381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2381, 1), (59833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2381 (.cons p59833 .nil))))) (by decide +kernel)
private theorem row23112 : Covered 23112 23113 :=
  one (certified_pair (j:=23112) (d:=267) p8547741847 p8547742381 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p328787747 : Nat.Prime 328787747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (1453, 1), (2309, 1)]) (.cons p2 (.cons p7 (.cons p1453 (.cons p2309 .nil)))) (by decide +kernel)
private theorem p8548481423 : Nat.Prime 8548481423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (328787747, 1)]) (.cons p2 (.cons p13 (.cons p328787747 .nil))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p129719 : Nat.Prime 129719 :=
  certified_prime (a:=7) (f:=[(2, 1), (79, 1), (821, 1)]) (.cons p2 (.cons p79 (.cons p821 .nil))) (by decide +kernel)
private theorem p8548482101 : Nat.Prime 8548482101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (659, 1), (129719, 1)]) (.cons p2 (.cons p5 (.cons p659 (.cons p129719 .nil)))) (by decide +kernel)
private theorem row23113 : Covered 23113 23114 :=
  one (certified_pair (j:=23113) (d:=339) p8548481423 p8548482101 (by decide +kernel))
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p470513 : Nat.Prime 470513 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (4201, 1)]) (.cons p2 (.cons p7 (.cons p4201 .nil))) (by decide +kernel)
private theorem p8549221211 : Nat.Prime 8549221211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (79, 1), (470513, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p79 (.cons p470513 .nil))))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p1068652709 : Nat.Prime 1068652709 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (31, 1), (613, 1), (827, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p613 (.cons p827 .nil))))) (by decide +kernel)
private theorem p8549221673 : Nat.Prime 8549221673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1068652709, 1)]) (.cons p2 (.cons p1068652709 .nil)) (by decide +kernel)
private theorem row23114 : Covered 23114 23115 :=
  one (certified_pair (j:=23114) (d:=231) p8549221211 p8549221673 (by decide +kernel))
private theorem p6569 : Nat.Prime 6569 :=
  certified_prime (a:=3) (f:=[(2, 3), (821, 1)]) (.cons p2 (.cons p821 .nil)) (by decide +kernel)
private theorem p24103 : Nat.Prime 24103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p8549960779 : Nat.Prime 8549960779 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (6569, 1), (24103, 1)]) (.cons p2 (.cons p3 (.cons p6569 (.cons p24103 .nil)))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p356248397 : Nat.Prime 356248397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (617, 1), (1213, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p617 (.cons p1213 .nil))))) (by decide +kernel)
private theorem p8549961529 : Nat.Prime 8549961529 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 3), (3, 1), (356248397, 1)]) (.cons p2 (.cons p3 (.cons p356248397 .nil))) (by decide +kernel)
private theorem row23115 : Covered 23115 23116 :=
  one (certified_pair (j:=23115) (d:=375) p8549960779 p8549961529 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p50627 : Nat.Prime 50627 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1489, 1)]) (.cons p2 (.cons p17 (.cons p1489 .nil))) (by decide +kernel)
private theorem p5265209 : Nat.Prime 5265209 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (50627, 1)]) (.cons p2 (.cons p13 (.cons p50627 .nil))) (by decide +kernel)
private theorem p10530419 : Nat.Prime 10530419 :=
  certified_prime (a:=2) (f:=[(2, 1), (5265209, 1)]) (.cons p2 (.cons p5265209 .nil)) (by decide +kernel)
private theorem p8550700229 : Nat.Prime 8550700229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (10530419, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p10530419 .nil)))) (by decide +kernel)
private theorem p8297 : Nat.Prime 8297 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p61 .nil))) (by decide +kernel)
private theorem p116159 : Nat.Prime 116159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (8297, 1)]) (.cons p2 (.cons p7 (.cons p8297 .nil))) (by decide +kernel)
private theorem p1626227 : Nat.Prime 1626227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (116159, 1)]) (.cons p2 (.cons p7 (.cons p116159 .nil))) (by decide +kernel)
private theorem p8550701567 : Nat.Prime 8550701567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (239, 1), (1626227, 1)]) (.cons p2 (.cons p11 (.cons p239 (.cons p1626227 .nil)))) (by decide +kernel)
private theorem row23116 : Covered 23116 23117 :=
  one (certified_pair (j:=23116) (d:=669) p8550700229 p8550701567 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p18461 : Nat.Prime 18461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p36923 : Nat.Prime 36923 :=
  certified_prime (a:=2) (f:=[(2, 1), (18461, 1)]) (.cons p2 (.cons p18461 .nil)) (by decide +kernel)
private theorem p8551440647 : Nat.Prime 8551440647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (71, 1), (233, 1), (36923, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p233 (.cons p36923 .nil))))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p7774037 : Nat.Prime 7774037 :=
  certified_prime (a:=2) (f:=[(2, 2), (1307, 1), (1487, 1)]) (.cons p2 (.cons p1307 (.cons p1487 .nil))) (by decide +kernel)
private theorem p8551440701 : Nat.Prime 8551440701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (7774037, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7774037 .nil)))) (by decide +kernel)
private theorem row23117 : Covered 23117 23118 :=
  one (certified_pair (j:=23117) (d:=27) p8551440647 p8551440701 (by decide +kernel))
private theorem p11831 : Nat.Prime 11831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8552180323 : Nat.Prime 8552180323 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (5737, 1), (11831, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5737 (.cons p11831 .nil))))) (by decide +kernel)
private theorem p172981 : Nat.Prime 172981 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (31, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8552180641 : Nat.Prime 8552180641 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 5), (3, 1), (5, 1), (103, 1), (172981, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p172981 .nil))))) (by decide +kernel)
private theorem row23118 : Covered 23118 23119 :=
  one (certified_pair (j:=23118) (d:=159) p8552180323 p8552180641 (by decide +kernel))
private theorem p299053 : Nat.Prime 299053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2990531 : Nat.Prime 2990531 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (299053, 1)]) (.cons p2 (.cons p5 (.cons p299053 .nil))) (by decide +kernel)
private theorem p77753807 : Nat.Prime 77753807 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (2990531, 1)]) (.cons p2 (.cons p13 (.cons p2990531 .nil))) (by decide +kernel)
private theorem p8552918771 : Nat.Prime 8552918771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (77753807, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p77753807 .nil)))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p67121 : Nat.Prime 67121 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (839, 1)]) (.cons p2 (.cons p5 (.cons p839 .nil))) (by decide +kernel)
private theorem p134243 : Nat.Prime 134243 :=
  certified_prime (a:=2) (f:=[(2, 1), (67121, 1)]) (.cons p2 (.cons p67121 .nil)) (by decide +kernel)
private theorem p268487 : Nat.Prime 268487 :=
  certified_prime (a:=5) (f:=[(2, 1), (134243, 1)]) (.cons p2 (.cons p134243 .nil)) (by decide +kernel)
private theorem p8552921873 : Nat.Prime 8552921873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (181, 1), (268487, 1)]) (.cons p2 (.cons p11 (.cons p181 (.cons p268487 .nil)))) (by decide +kernel)
private theorem row23119 : Covered 23119 23120 :=
  one (certified_pair (j:=23119) (d:=1551) p8552918771 p8552921873 (by decide +kernel))
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p28031 : Nat.Prime 28031 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (2803, 1)]) (.cons p2 (.cons p5 (.cons p2803 .nil))) (by decide +kernel)
private theorem p8553659651 : Nat.Prime 8553659651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (359, 1), (28031, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p359 (.cons p28031 .nil))))) (by decide +kernel)
private theorem p105071 : Nat.Prime 105071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p79 .nil))))) (by decide +kernel)
private theorem p210143 : Nat.Prime 210143 :=
  certified_prime (a:=5) (f:=[(2, 1), (105071, 1)]) (.cons p2 (.cons p105071 .nil)) (by decide +kernel)
private theorem p133650949 : Nat.Prime 133650949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (210143, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p210143 .nil)))) (by decide +kernel)
private theorem p8553660737 : Nat.Prime 8553660737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (133650949, 1)]) (.cons p2 (.cons p133650949 .nil)) (by decide +kernel)
private theorem row23120 : Covered 23120 23121 :=
  one (certified_pair (j:=23120) (d:=543) p8553659651 p8553660737 (by decide +kernel))
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p8554399573 : Nat.Prime 8554399573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (3697, 1), (4703, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3697 (.cons p4703 .nil))))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p26402471 : Nat.Prime 26402471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (181, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p181 (.cons p503 .nil))))) (by decide +kernel)
private theorem p475244479 : Nat.Prime 475244479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (26402471, 1)]) (.cons p2 (.cons p3 (.cons p26402471 .nil))) (by decide +kernel)
private theorem p8554400623 : Nat.Prime 8554400623 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (475244479, 1)]) (.cons p2 (.cons p3 (.cons p475244479 .nil))) (by decide +kernel)
private theorem row23121 : Covered 23121 23122 :=
  one (certified_pair (j:=23121) (d:=525) p8554399573 p8554400623 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p2894161 : Nat.Prime 2894161 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (31, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p389 .nil))))) (by decide +kernel)
private theorem p8555139917 : Nat.Prime 8555139917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (739, 1), (2894161, 1)]) (.cons p2 (.cons p739 (.cons p2894161 .nil))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p650581 : Nat.Prime 650581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1549 .nil))))) (by decide +kernel)
private theorem p8555140151 : Nat.Prime 8555140151 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 2), (263, 1), (650581, 1)]) (.cons p2 (.cons p5 (.cons p263 (.cons p650581 .nil)))) (by decide +kernel)
private theorem row23122 : Covered 23122 23123 :=
  one (certified_pair (j:=23122) (d:=117) p8555139917 p8555140151 (by decide +kernel))
private theorem p7363063 : Nat.Prime 7363063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (7, 1), (43, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p151 .nil))))) (by decide +kernel)
private theorem p8555879207 : Nat.Prime 8555879207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (83, 1), (7363063, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p7363063 .nil)))) (by decide +kernel)
private theorem p4145291 : Nat.Prime 4145291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (67, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p67 (.cons p269 .nil))))) (by decide +kernel)
private theorem p49743493 : Nat.Prime 49743493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4145291, 1)]) (.cons p2 (.cons p3 (.cons p4145291 .nil))) (by decide +kernel)
private theorem p8555880797 : Nat.Prime 8555880797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 1), (49743493, 1)]) (.cons p2 (.cons p43 (.cons p49743493 .nil))) (by decide +kernel)
private theorem row23123 : Covered 23123 23124 :=
  one (certified_pair (j:=23123) (d:=795) p8555879207 p8555880797 (by decide +kernel))
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p13171 : Nat.Prime 13171 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p439 .nil)))) (by decide +kernel)
private theorem p237683867 : Nat.Prime 237683867 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1289, 1), (13171, 1)]) (.cons p2 (.cons p7 (.cons p1289 (.cons p13171 .nil)))) (by decide +kernel)
private theorem p8556619213 : Nat.Prime 8556619213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (237683867, 1)]) (.cons p2 (.cons p3 (.cons p237683867 .nil))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p45497 : Nat.Prime 45497 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p8556620791 : Nat.Prime 8556620791 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (6269, 1), (45497, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6269 (.cons p45497 .nil))))) (by decide +kernel)
private theorem row23124 : Covered 23124 23125 :=
  one (certified_pair (j:=23124) (d:=789) p8556619213 p8556620791 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8557359719 : Nat.Prime 8557359719 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (859, 1), (1741, 1), (2861, 1)]) (.cons p2 (.cons p859 (.cons p1741 (.cons p2861 .nil)))) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p2139340087 : Nat.Prime 2139340087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (13, 1), (293, 1), (3467, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p293 (.cons p3467 .nil))))) (by decide +kernel)
private theorem p8557360349 : Nat.Prime 8557360349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2139340087, 1)]) (.cons p2 (.cons p2139340087 .nil)) (by decide +kernel)
private theorem row23125 : Covered 23125 23126 :=
  one (certified_pair (j:=23125) (d:=315) p8557359719 p8557360349 (by decide +kernel))
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p10139929 : Nat.Prime 10139929 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (409, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p8558100077 : Nat.Prime 8558100077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (211, 1), (10139929, 1)]) (.cons p2 (.cons p211 (.cons p10139929 .nil))) (by decide +kernel)
private theorem p42461 : Nat.Prime 42461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p13247833 : Nat.Prime 13247833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (42461, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p42461 .nil)))) (by decide +kernel)
private theorem p8558100119 : Nat.Prime 8558100119 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (19, 1), (13247833, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p13247833 .nil)))) (by decide +kernel)
private theorem row23126 : Covered 23126 23127 :=
  one (certified_pair (j:=23126) (d:=21) p8558100077 p8558100119 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p4586731 : Nat.Prime 4586731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (3253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p3253 .nil))))) (by decide +kernel)
private theorem p8558840047 : Nat.Prime 8558840047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (311, 1), (4586731, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p4586731 .nil)))) (by decide +kernel)
private theorem p116257 : Nat.Prime 116257 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p8558840341 : Nat.Prime 8558840341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (409, 1), (116257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p409 (.cons p116257 .nil))))) (by decide +kernel)
private theorem row23127 : Covered 23127 23128 :=
  one (certified_pair (j:=23127) (d:=147) p8558840047 p8558840341 (by decide +kernel))
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p8559579863 : Nat.Prime 8559579863 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (229, 1), (3617, 1), (5167, 1)]) (.cons p2 (.cons p229 (.cons p3617 (.cons p5167 .nil)))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p9105937 : Nat.Prime 9105937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (41, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p661 .nil))))) (by decide +kernel)
private theorem p8559580781 : Nat.Prime 8559580781 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (47, 1), (9105937, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p9105937 .nil)))) (by decide +kernel)
private theorem row23128 : Covered 23128 23129 :=
  one (certified_pair (j:=23128) (d:=459) p8559579863 p8559580781 (by decide +kernel))
private theorem p152623 : Nat.Prime 152623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (61, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p139 .nil)))) (by decide +kernel)
private theorem p5494429 : Nat.Prime 5494429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (152623, 1)]) (.cons p2 (.cons p3 (.cons p152623 .nil))) (by decide +kernel)
private theorem p8560320383 : Nat.Prime 8560320383 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (19, 1), (41, 1), (5494429, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p5494429 .nil)))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p48799 : Nat.Prime 48799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2711, 1)]) (.cons p2 (.cons p3 (.cons p2711 .nil))) (by decide +kernel)
private theorem p8560320581 : Nat.Prime 8560320581 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (179, 1), (48799, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p179 (.cons p48799 .nil))))) (by decide +kernel)
private theorem row23129 : Covered 23129 23130 :=
  one (certified_pair (j:=23129) (d:=99) p8560320383 p8560320581 (by decide +kernel))
private theorem p7279813 : Nat.Prime 7279813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (29, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p367 .nil))))) (by decide +kernel)
private theorem p8561060089 : Nat.Prime 8561060089 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (7, 2), (7279813, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7279813 .nil)))) (by decide +kernel)
private theorem p4951 : Nat.Prime 4951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7789 : Nat.Prime 7789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p8561061259 : Nat.Prime 8561061259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (4951, 1), (7789, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p4951 (.cons p7789 .nil))))) (by decide +kernel)
private theorem row23130 : Covered 23130 23131 :=
  one (certified_pair (j:=23130) (d:=585) p8561060089 p8561061259 (by decide +kernel))
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p5647 : Nat.Prime 5647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p941 .nil))) (by decide +kernel)
private theorem p8561800697 : Nat.Prime 8561800697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (79, 1), (2399, 1), (5647, 1)]) (.cons p2 (.cons p79 (.cons p2399 (.cons p5647 .nil)))) (by decide +kernel)
private theorem p107441 : Nat.Prime 107441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p214883 : Nat.Prime 214883 :=
  certified_prime (a:=2) (f:=[(2, 1), (107441, 1)]) (.cons p2 (.cons p107441 .nil)) (by decide +kernel)
private theorem p3008363 : Nat.Prime 3008363 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (214883, 1)]) (.cons p2 (.cons p7 (.cons p214883 .nil))) (by decide +kernel)
private theorem p8561801099 : Nat.Prime 8561801099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1423, 1), (3008363, 1)]) (.cons p2 (.cons p1423 (.cons p3008363 .nil))) (by decide +kernel)
private theorem row23131 : Covered 23131 23132 :=
  one (certified_pair (j:=23131) (d:=201) p8561800697 p8561801099 (by decide +kernel))
private theorem p53515879 : Nat.Prime 53515879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (89, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p89 (.cons p593 .nil))))) (by decide +kernel)
private theorem p8562540641 : Nat.Prime 8562540641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (53515879, 1)]) (.cons p2 (.cons p5 (.cons p53515879 .nil))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p8562541667 : Nat.Prime 8562541667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (431, 1), (593, 1), (2393, 1)]) (.cons p2 (.cons p7 (.cons p431 (.cons p593 (.cons p2393 .nil))))) (by decide +kernel)
private theorem row23132 : Covered 23132 23133 :=
  one (certified_pair (j:=23132) (d:=513) p8562540641 p8562541667 (by decide +kernel))
private theorem p8447 : Nat.Prime 8447 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p41 (.cons p103 .nil))) (by decide +kernel)
private theorem p8563281403 : Nat.Prime 8563281403 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (41, 1), (317, 1), (8447, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p317 (.cons p8447 .nil)))))) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p8563281481 : Nat.Prime 8563281481 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (17, 1), (37, 1), (2909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p37 (.cons p2909 .nil))))))) (by decide +kernel)
private theorem row23133 : Covered 23133 23134 :=
  one (certified_pair (j:=23133) (d:=39) p8563281403 p8563281481 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p356834237 : Nat.Prime 356834237 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (503, 1), (701, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p503 (.cons p701 .nil))))) (by decide +kernel)
private theorem p2141005423 : Nat.Prime 2141005423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (356834237, 1)]) (.cons p2 (.cons p3 (.cons p356834237 .nil))) (by decide +kernel)
private theorem p8564021693 : Nat.Prime 8564021693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2141005423, 1)]) (.cons p2 (.cons p2141005423 .nil)) (by decide +kernel)
private theorem p553589 : Nat.Prime 553589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (1163, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1163 .nil)))) (by decide +kernel)
private theorem p8564021831 : Nat.Prime 8564021831 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (17, 1), (553589, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p553589 .nil)))))) (by decide +kernel)
private theorem row23134 : Covered 23134 23135 :=
  one (certified_pair (j:=23134) (d:=69) p8564021693 p8564021831 (by decide +kernel))
private theorem p346751 : Nat.Prime 346751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (19, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p73 .nil)))) (by decide +kernel)
private theorem p693503 : Nat.Prime 693503 :=
  certified_prime (a:=5) (f:=[(2, 1), (346751, 1)]) (.cons p2 (.cons p346751 .nil)) (by decide +kernel)
private theorem p8564762051 : Nat.Prime 8564762051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (19, 1), (693503, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p693503 .nil))))) (by decide +kernel)
private theorem p133824409 : Nat.Prime 133824409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (241, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p241 (.cons p1361 .nil))))) (by decide +kernel)
private theorem p8564762177 : Nat.Prime 8564762177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (133824409, 1)]) (.cons p2 (.cons p133824409 .nil)) (by decide +kernel)
private theorem row23135 : Covered 23135 23136 :=
  one (certified_pair (j:=23135) (d:=63) p8564762051 p8564762177 (by decide +kernel))
private theorem p150589 : Nat.Prime 150589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p89 .nil)))) (by decide +kernel)
private theorem p713791861 : Nat.Prime 713791861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (79, 1), (150589, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p150589 .nil))))) (by decide +kernel)
private theorem p8565502333 : Nat.Prime 8565502333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (713791861, 1)]) (.cons p2 (.cons p3 (.cons p713791861 .nil))) (by decide +kernel)
private theorem p56731 : Nat.Prime 56731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p61 .nil))))) (by decide +kernel)
private theorem p340387 : Nat.Prime 340387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (56731, 1)]) (.cons p2 (.cons p3 (.cons p56731 .nil))) (by decide +kernel)
private theorem p2042323 : Nat.Prime 2042323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (340387, 1)]) (.cons p2 (.cons p3 (.cons p340387 .nil))) (by decide +kernel)
private theorem p8565502663 : Nat.Prime 8565502663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (233, 1), (2042323, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p2042323 .nil)))) (by decide +kernel)
private theorem row23136 : Covered 23136 23137 :=
  one (certified_pair (j:=23136) (d:=165) p8565502333 p8565502663 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p389374669 : Nat.Prime 389374669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (829, 1), (4349, 1)]) (.cons p2 (.cons p3 (.cons p829 (.cons p4349 .nil)))) (by decide +kernel)
private theorem p8566242719 : Nat.Prime 8566242719 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (389374669, 1)]) (.cons p2 (.cons p11 (.cons p389374669 .nil))) (by decide +kernel)
private theorem p18439 : Nat.Prime 18439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 .nil)))) (by decide +kernel)
private theorem p8566243109 : Nat.Prime 8566243109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (43, 1), (73, 1), (18439, 1)]) (.cons p2 (.cons p37 (.cons p43 (.cons p73 (.cons p18439 .nil))))) (by decide +kernel)
private theorem row23137 : Covered 23137 23138 :=
  one (certified_pair (j:=23137) (d:=195) p8566242719 p8566243109 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p16901 : Nat.Prime 16901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p5374519 : Nat.Prime 5374519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (16901, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p16901 .nil)))) (by decide +kernel)
private theorem p8566983287 : Nat.Prime 8566983287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (797, 1), (5374519, 1)]) (.cons p2 (.cons p797 (.cons p5374519 .nil))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p10273 : Nat.Prime 10273 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p8566983437 : Nat.Prime 8566983437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (1723, 1), (10273, 1)]) (.cons p2 (.cons p11 (.cons p1723 (.cons p10273 .nil)))) (by decide +kernel)
private theorem row23138 : Covered 23138 23139 :=
  one (certified_pair (j:=23138) (d:=75) p8566983287 p8566983437 (by decide +kernel))
private theorem p8567723473 : Nat.Prime 8567723473 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 2), (83, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p83 (.cons p2539 .nil)))))) (by decide +kernel)
private theorem p765659 : Nat.Prime 765659 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (43, 1), (307, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p307 .nil)))) (by decide +kernel)
private theorem p8567724211 : Nat.Prime 8567724211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (373, 1), (765659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p373 (.cons p765659 .nil))))) (by decide +kernel)
private theorem row23139 : Covered 23139 23140 :=
  one (certified_pair (j:=23139) (d:=369) p8567723473 p8567724211 (by decide +kernel))
private theorem p8568464087 : Nat.Prime 8568464087 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 2), (13, 1), (19, 1), (479, 1), (739, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p479 (.cons p739 .nil)))))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p15907 : Nat.Prime 15907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p241 .nil)))) (by decide +kernel)
private theorem p8568464621 : Nat.Prime 8568464621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (1171, 1), (15907, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1171 (.cons p15907 .nil))))) (by decide +kernel)
private theorem row23140 : Covered 23140 23141 :=
  one (certified_pair (j:=23140) (d:=267) p8568464087 p8568464621 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p79151 : Nat.Prime 79151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (1583, 1)]) (.cons p2 (.cons p5 (.cons p1583 .nil))) (by decide +kernel)
private theorem p12347557 : Nat.Prime 12347557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (79151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79151 .nil)))) (by decide +kernel)
private theorem p8569204559 : Nat.Prime 8569204559 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (347, 1), (12347557, 1)]) (.cons p2 (.cons p347 (.cons p12347557 .nil))) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p944161 : Nat.Prime 944161 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p281 .nil))))) (by decide +kernel)
private theorem p8569205237 : Nat.Prime 8569205237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2269, 1), (944161, 1)]) (.cons p2 (.cons p2269 (.cons p944161 .nil))) (by decide +kernel)
private theorem row23141 : Covered 23141 23142 :=
  one (certified_pair (j:=23141) (d:=339) p8569204559 p8569205237 (by decide +kernel))
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p382621 : Nat.Prime 382621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p911 .nil))))) (by decide +kernel)
private theorem p8569945159 : Nat.Prime 8569945159 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (3733, 1), (382621, 1)]) (.cons p2 (.cons p3 (.cons p3733 (.cons p382621 .nil)))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p600641 : Nat.Prime 600641 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (1877, 1)]) (.cons p2 (.cons p5 (.cons p1877 .nil))) (by decide +kernel)
private theorem p8569945789 : Nat.Prime 8569945789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (41, 1), (600641, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p600641 .nil))))) (by decide +kernel)
private theorem row23142 : Covered 23142 23143 :=
  one (certified_pair (j:=23142) (d:=315) p8569945159 p8569945789 (by decide +kernel))
private theorem p1358701 : Nat.Prime 1358701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p647 .nil))))) (by decide +kernel)
private theorem p225544367 : Nat.Prime 225544367 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (1358701, 1)]) (.cons p2 (.cons p83 (.cons p1358701 .nil))) (by decide +kernel)
private theorem p8570685947 : Nat.Prime 8570685947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (225544367, 1)]) (.cons p2 (.cons p19 (.cons p225544367 .nil))) (by decide +kernel)
private theorem p6701 : Nat.Prime 6701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p8570686217 : Nat.Prime 8570686217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (37, 1), (149, 1), (6701, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p149 (.cons p6701 .nil))))) (by decide +kernel)
private theorem row23143 : Covered 23143 23144 :=
  one (certified_pair (j:=23143) (d:=135) p8570685947 p8570686217 (by decide +kernel))
private theorem p11131 : Nat.Prime 11131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p15401 : Nat.Prime 15401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p8571426551 : Nat.Prime 8571426551 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (11131, 1), (15401, 1)]) (.cons p2 (.cons p5 (.cons p11131 (.cons p15401 .nil)))) (by decide +kernel)
private theorem p178393 : Nat.Prime 178393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7433, 1)]) (.cons p2 (.cons p3 (.cons p7433 .nil))) (by decide +kernel)
private theorem p306122389 : Nat.Prime 306122389 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (178393, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p178393 .nil))))) (by decide +kernel)
private theorem p8571426893 : Nat.Prime 8571426893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (306122389, 1)]) (.cons p2 (.cons p7 (.cons p306122389 .nil))) (by decide +kernel)
private theorem row23144 : Covered 23144 23145 :=
  one (certified_pair (j:=23144) (d:=171) p8571426551 p8571426893 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4395983 : Nat.Prime 4395983 :=
  certified_prime (a:=5) (f:=[(2, 1), (967, 1), (2273, 1)]) (.cons p2 (.cons p967 (.cons p2273 .nil))) (by decide +kernel)
private theorem p8572166851 : Nat.Prime 8572166851 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (4395983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p4395983 .nil))))) (by decide +kernel)
private theorem p13729 : Nat.Prime 13729 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8572167937 : Nat.Prime 8572167937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 8), (3, 2), (271, 1), (13729, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p13729 .nil)))) (by decide +kernel)
private theorem row23145 : Covered 23145 23146 :=
  one (certified_pair (j:=23145) (d:=543) p8572166851 p8572167937 (by decide +kernel))
private theorem p131293 : Nat.Prime 131293 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 2), (7, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p521 .nil)))) (by decide +kernel)
private theorem p8572907729 : Nat.Prime 8572907729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (53, 1), (131293, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p53 (.cons p131293 .nil))))) (by decide +kernel)
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p142237 : Nat.Prime 142237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (439, 1)]) (.cons p2 (.cons p3 (.cons p439 .nil))) (by decide +kernel)
private theorem p4286454233 : Nat.Prime 4286454233 :=
  certified_prime (a:=3) (f:=[(2, 3), (3767, 1), (142237, 1)]) (.cons p2 (.cons p3767 (.cons p142237 .nil))) (by decide +kernel)
private theorem p8572908467 : Nat.Prime 8572908467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4286454233, 1)]) (.cons p2 (.cons p4286454233 .nil)) (by decide +kernel)
private theorem row23146 : Covered 23146 23147 :=
  one (certified_pair (j:=23146) (d:=369) p8572907729 p8572908467 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3156719 : Nat.Prime 3156719 :=
  certified_prime (a:=11) (f:=[(2, 1), (809, 1), (1951, 1)]) (.cons p2 (.cons p809 (.cons p1951 .nil))) (by decide +kernel)
private theorem p612403487 : Nat.Prime 612403487 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (3156719, 1)]) (.cons p2 (.cons p97 (.cons p3156719 .nil))) (by decide +kernel)
private theorem p8573648819 : Nat.Prime 8573648819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (612403487, 1)]) (.cons p2 (.cons p7 (.cons p612403487 .nil))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p731041 : Nat.Prime 731041 :=
  certified_prime (a:=21) (f:=[(2, 5), (3, 1), (5, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p8573648849 : Nat.Prime 8573648849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (733, 1), (731041, 1)]) (.cons p2 (.cons p733 (.cons p731041 .nil))) (by decide +kernel)
private theorem row23147 : Covered 23147 23148 :=
  one (certified_pair (j:=23147) (d:=15) p8573648819 p8573648849 (by decide +kernel))
private theorem p14071 : Nat.Prime 14071 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 .nil))))) (by decide +kernel)
private theorem p101561 : Nat.Prime 101561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2539, 1)]) (.cons p2 (.cons p5 (.cons p2539 .nil))) (by decide +kernel)
private theorem p8574388987 : Nat.Prime 8574388987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (14071, 1), (101561, 1)]) (.cons p2 (.cons p3 (.cons p14071 (.cons p101561 .nil)))) (by decide +kernel)
private theorem p52999 : Nat.Prime 52999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p8574390217 : Nat.Prime 8574390217 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 3), (7, 1), (107, 1), (52999, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p52999 .nil))))) (by decide +kernel)
private theorem row23148 : Covered 23148 23149 :=
  one (certified_pair (j:=23148) (d:=615) p8574388987 p8574390217 (by decide +kernel))
private theorem p47947 : Nat.Prime 47947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p131 .nil)))) (by decide +kernel)
private theorem p8575129163 : Nat.Prime 8575129163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (223, 1), (401, 1), (47947, 1)]) (.cons p2 (.cons p223 (.cons p401 (.cons p47947 .nil)))) (by decide +kernel)
private theorem p170141 : Nat.Prime 170141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p181 .nil)))) (by decide +kernel)
private theorem p340283 : Nat.Prime 340283 :=
  certified_prime (a:=2) (f:=[(2, 1), (170141, 1)]) (.cons p2 (.cons p170141 .nil)) (by decide +kernel)
private theorem p214378291 : Nat.Prime 214378291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (340283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p340283 .nil))))) (by decide +kernel)
private theorem p8575131641 : Nat.Prime 8575131641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (214378291, 1)]) (.cons p2 (.cons p5 (.cons p214378291 .nil))) (by decide +kernel)
private theorem row23149 : Covered 23149 23150 :=
  one (certified_pair (j:=23149) (d:=1239) p8575129163 p8575131641 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9767507 : Nat.Prime 9767507 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (751, 1), (929, 1)]) (.cons p2 (.cons p7 (.cons p751 (.cons p929 .nil)))) (by decide +kernel)
private theorem p8575871147 : Nat.Prime 8575871147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (439, 1), (9767507, 1)]) (.cons p2 (.cons p439 (.cons p9767507 .nil))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p8575871321 : Nat.Prime 8575871321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (71, 1), (757, 1), (3989, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p757 (.cons p3989 .nil))))) (by decide +kernel)
private theorem row23150 : Covered 23150 23151 :=
  one (certified_pair (j:=23150) (d:=87) p8575871147 p8575871321 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p1429435297 : Nat.Prime 1429435297 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (31, 1), (83, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 (.cons p643 .nil))))) (by decide +kernel)
private theorem p8576611783 : Nat.Prime 8576611783 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1429435297, 1)]) (.cons p2 (.cons p3 (.cons p1429435297 .nil))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p1055713 : Nat.Prime 1055713 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (1571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1571 .nil)))) (by decide +kernel)
private theorem p8576612413 : Nat.Prime 8576612413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (677, 1), (1055713, 1)]) (.cons p2 (.cons p3 (.cons p677 (.cons p1055713 .nil)))) (by decide +kernel)
private theorem row23151 : Covered 23151 23152 :=
  one (certified_pair (j:=23151) (d:=315) p8576611783 p8576612413 (by decide +kernel))
private theorem p12421 : Nat.Prime 12421 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1341469 : Nat.Prime 1341469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (12421, 1)]) (.cons p2 (.cons p3 (.cons p12421 .nil))) (by decide +kernel)
private theorem p8577352787 : Nat.Prime 8577352787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (139, 1), (1341469, 1)]) (.cons p2 (.cons p23 (.cons p139 (.cons p1341469 .nil)))) (by decide +kernel)
private theorem p8577353201 : Nat.Prime 8577353201 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 2), (13, 1), (23, 1), (29, 1), (2473, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p29 (.cons p2473 .nil)))))) (by decide +kernel)
private theorem row23152 : Covered 23152 23153 :=
  one (certified_pair (j:=23152) (d:=207) p8577352787 p8577353201 (by decide +kernel))
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p8578093373 : Nat.Prime 8578093373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (283, 1), (1583, 1), (4787, 1)]) (.cons p2 (.cons p283 (.cons p1583 (.cons p4787 .nil)))) (by decide +kernel)
private theorem p19495669 : Nat.Prime 19495669 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (17, 1), (227, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p227 (.cons p421 .nil))))) (by decide +kernel)
private theorem p77982677 : Nat.Prime 77982677 :=
  certified_prime (a:=2) (f:=[(2, 2), (19495669, 1)]) (.cons p2 (.cons p19495669 .nil)) (by decide +kernel)
private theorem p8578094471 : Nat.Prime 8578094471 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (77982677, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p77982677 .nil)))) (by decide +kernel)
private theorem row23153 : Covered 23153 23154 :=
  one (certified_pair (j:=23153) (d:=549) p8578093373 p8578094471 (by decide +kernel))
private theorem p87557 : Nat.Prime 87557 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (53, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p59 .nil)))) (by decide +kernel)
private theorem p8578834861 : Nat.Prime 8578834861 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (71, 1), (87557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p71 (.cons p87557 .nil)))))) (by decide +kernel)
private theorem p8753 : Nat.Prime 8753 :=
  certified_prime (a:=3) (f:=[(2, 4), (547, 1)]) (.cons p2 (.cons p547 .nil)) (by decide +kernel)
private theorem p437651 : Nat.Prime 437651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (8753, 1)]) (.cons p2 (.cons p5 (.cons p8753 .nil))) (by decide +kernel)
private theorem p8578834903 : Nat.Prime 8578834903 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (11, 2), (437651, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p437651 .nil)))) (by decide +kernel)
private theorem row23154 : Covered 23154 23155 :=
  one (certified_pair (j:=23154) (d:=21) p8578834861 p8578834903 (by decide +kernel))
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p16187879 : Nat.Prime 16187879 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (383, 1), (3019, 1)]) (.cons p2 (.cons p7 (.cons p383 (.cons p3019 .nil)))) (by decide +kernel)
private theorem p8579575871 : Nat.Prime 8579575871 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (53, 1), (16187879, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p16187879 .nil)))) (by decide +kernel)
private theorem p8579575877 : Nat.Prime 8579575877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 2), (1597, 2)]) (.cons p2 (.cons p29 (.cons p1597 .nil))) (by decide +kernel)
private theorem row23155 : Covered 23155 23156 :=
  one (certified_pair (j:=23155) (d:=3) p8579575871 p8579575877 (by decide +kernel))
private theorem p52813 : Nat.Prime 52813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p81233 : Nat.Prime 81233 :=
  certified_prime (a:=3) (f:=[(2, 4), (5077, 1)]) (.cons p2 (.cons p5077 .nil)) (by decide +kernel)
private theorem p8580316859 : Nat.Prime 8580316859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (52813, 1), (81233, 1)]) (.cons p2 (.cons p52813 (.cons p81233 .nil))) (by decide +kernel)
private theorem p2459953 : Nat.Prime 2459953 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (11, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1553 .nil)))) (by decide +kernel)
private theorem p9839813 : Nat.Prime 9839813 :=
  certified_prime (a:=2) (f:=[(2, 2), (2459953, 1)]) (.cons p2 (.cons p2459953 .nil)) (by decide +kernel)
private theorem p8580316937 : Nat.Prime 8580316937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (109, 1), (9839813, 1)]) (.cons p2 (.cons p109 (.cons p9839813 .nil))) (by decide +kernel)
private theorem row23156 : Covered 23156 23157 :=
  one (certified_pair (j:=23156) (d:=39) p8580316859 p8580316937 (by decide +kernel))
private theorem p1085111 : Nat.Prime 1085111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (17, 1), (491, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p491 .nil))))) (by decide +kernel)
private theorem p8581057789 : Nat.Prime 8581057789 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (659, 1), (1085111, 1)]) (.cons p2 (.cons p3 (.cons p659 (.cons p1085111 .nil)))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p100937 : Nat.Prime 100937 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p8581058119 : Nat.Prime 8581058119 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (4723, 1), (100937, 1)]) (.cons p2 (.cons p3 (.cons p4723 (.cons p100937 .nil)))) (by decide +kernel)
private theorem row23157 : Covered 23157 23158 :=
  one (certified_pair (j:=23157) (d:=165) p8581057789 p8581058119 (by decide +kernel))
private theorem p902777 : Nat.Prime 902777 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 4), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p8581798163 : Nat.Prime 8581798163 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (97, 1), (902777, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p902777 .nil)))) (by decide +kernel)
private theorem p332113 : Nat.Prime 332113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p8581799921 : Nat.Prime 8581799921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (19, 1), (332113, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p332113 .nil))))) (by decide +kernel)
private theorem row23158 : Covered 23158 23159 :=
  one (certified_pair (j:=23158) (d:=879) p8581798163 p8581799921 (by decide +kernel))
private theorem p21019 : Nat.Prime 21019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p113 .nil)))) (by decide +kernel)
private theorem p210191 : Nat.Prime 210191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (21019, 1)]) (.cons p2 (.cons p5 (.cons p21019 .nil))) (by decide +kernel)
private theorem p420383 : Nat.Prime 420383 :=
  certified_prime (a:=5) (f:=[(2, 1), (210191, 1)]) (.cons p2 (.cons p210191 .nil)) (by decide +kernel)
private theorem p195057713 : Nat.Prime 195057713 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (420383, 1)]) (.cons p2 (.cons p29 (.cons p420383 .nil))) (by decide +kernel)
private theorem p8582539373 : Nat.Prime 8582539373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (195057713, 1)]) (.cons p2 (.cons p11 (.cons p195057713 .nil))) (by decide +kernel)
private theorem p5867 : Nat.Prime 5867 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p7 (.cons p419 .nil))) (by decide +kernel)
private theorem p8582540951 : Nat.Prime 8582540951 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 2), (17, 1), (1721, 1), (5867, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1721 (.cons p5867 .nil))))) (by decide +kernel)
private theorem row23159 : Covered 23159 23160 :=
  one (certified_pair (j:=23159) (d:=789) p8582539373 p8582540951 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p8583281137 : Nat.Prime 8583281137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (139, 1), (571, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p571 (.cons p751 .nil))))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p8583281491 : Nat.Prime 8583281491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (83, 1), (103, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 (.cons p103 (.cons p683 .nil))))))) (by decide +kernel)
private theorem row23160 : Covered 23160 23161 :=
  one (certified_pair (j:=23160) (d:=177) p8583281137 p8583281491 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p48649 : Nat.Prime 48649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p2027 .nil))) (by decide +kernel)
private theorem p2335153 : Nat.Prime 2335153 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (48649, 1)]) (.cons p2 (.cons p3 (.cons p48649 .nil))) (by decide +kernel)
private theorem p8584022429 : Nat.Prime 8584022429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (919, 1), (2335153, 1)]) (.cons p2 (.cons p919 (.cons p2335153 .nil))) (by decide +kernel)
private theorem p19213 : Nat.Prime 19213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p1601 .nil))) (by decide +kernel)
private theorem p8584022567 : Nat.Prime 8584022567 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (7, 2), (47, 1), (97, 1), (19213, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p97 (.cons p19213 .nil))))) (by decide +kernel)
private theorem row23161 : Covered 23161 23162 :=
  one (certified_pair (j:=23161) (d:=69) p8584022429 p8584022567 (by decide +kernel))
private theorem p36793 : Nat.Prime 36793 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p116663 : Nat.Prime 116663 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (641, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p641 .nil)))) (by decide +kernel)
private theorem p8584763519 : Nat.Prime 8584763519 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (36793, 1), (116663, 1)]) (.cons p2 (.cons p36793 (.cons p116663 .nil))) (by decide +kernel)
private theorem p43189 : Nat.Prime 43189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8584763909 : Nat.Prime 8584763909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (229, 1), (43189, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p229 (.cons p43189 .nil))))) (by decide +kernel)
private theorem row23162 : Covered 23162 23163 :=
  one (certified_pair (j:=23162) (d:=195) p8584763519 p8584763909 (by decide +kernel))
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p8585504953 : Nat.Prime 8585504953 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (23, 2), (229, 1), (2953, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p229 (.cons p2953 .nil))))) (by decide +kernel)
private theorem p51361 : Nat.Prime 51361 :=
  certified_prime (a:=37) (f:=[(2, 5), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p40883357 : Nat.Prime 40883357 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1), (51361, 1)]) (.cons p2 (.cons p199 (.cons p51361 .nil))) (by decide +kernel)
private theorem p8585504971 : Nat.Prime 8585504971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (40883357, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p40883357 .nil))))) (by decide +kernel)
private theorem row23163 : Covered 23163 23164 :=
  one (certified_pair (j:=23163) (d:=9) p8585504953 p8585504971 (by decide +kernel))
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p8586246041 : Nat.Prime 8586246041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (173, 1), (617, 1), (2011, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p617 (.cons p2011 .nil))))) (by decide +kernel)
private theorem p12626833 : Nat.Prime 12626833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (29, 1), (47, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 (.cons p193 .nil))))) (by decide +kernel)
private theorem p4293123221 : Nat.Prime 4293123221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (12626833, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p12626833 .nil)))) (by decide +kernel)
private theorem p8586246443 : Nat.Prime 8586246443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4293123221, 1)]) (.cons p2 (.cons p4293123221 .nil)) (by decide +kernel)
private theorem row23164 : Covered 23164 23165 :=
  one (certified_pair (j:=23164) (d:=201) p8586246041 p8586246443 (by decide +kernel))
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p12932209 : Nat.Prime 12932209 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (31, 1), (2897, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2897 .nil)))) (by decide +kernel)
private theorem p8586986777 : Nat.Prime 8586986777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (83, 1), (12932209, 1)]) (.cons p2 (.cons p83 (.cons p12932209 .nil))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p4283 : Nat.Prime 4283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2141, 1)]) (.cons p2 (.cons p2141 .nil)) (by decide +kernel)
private theorem p5268091 : Nat.Prime 5268091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (4283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p4283 .nil))))) (by decide +kernel)
private theorem p8586988331 : Nat.Prime 8586988331 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (163, 1), (5268091, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p5268091 .nil)))) (by decide +kernel)
private theorem row23165 : Covered 23165 23166 :=
  one (certified_pair (j:=23165) (d:=777) p8586986777 p8586988331 (by decide +kernel))
private theorem p1169353 : Nat.Prime 1169353 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 2), (109, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p149 .nil)))) (by decide +kernel)
private theorem p28064473 : Nat.Prime 28064473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1169353, 1)]) (.cons p2 (.cons p3 (.cons p1169353 .nil))) (by decide +kernel)
private theorem p8587728739 : Nat.Prime 8587728739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (28064473, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p28064473 .nil)))) (by decide +kernel)
private theorem p388937 : Nat.Prime 388937 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (797, 1)]) (.cons p2 (.cons p61 (.cons p797 .nil))) (by decide +kernel)
private theorem p89455511 : Nat.Prime 89455511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (388937, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p388937 .nil)))) (by decide +kernel)
private theorem p8587729057 : Nat.Prime 8587729057 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (89455511, 1)]) (.cons p2 (.cons p3 (.cons p89455511 .nil))) (by decide +kernel)
private theorem row23166 : Covered 23166 23167 :=
  one (certified_pair (j:=23166) (d:=159) p8587728739 p8587729057 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p377681 : Nat.Prime 377681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (4721, 1)]) (.cons p2 (.cons p5 (.cons p4721 .nil))) (by decide +kernel)
private theorem p2266087 : Nat.Prime 2266087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (377681, 1)]) (.cons p2 (.cons p3 (.cons p377681 .nil))) (by decide +kernel)
private theorem p8588469731 : Nat.Prime 8588469731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (379, 1), (2266087, 1)]) (.cons p2 (.cons p5 (.cons p379 (.cons p2266087 .nil)))) (by decide +kernel)
private theorem p11801 : Nat.Prime 11801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p23603 : Nat.Prime 23603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11801, 1)]) (.cons p2 (.cons p11801 .nil)) (by decide +kernel)
private theorem p8588470817 : Nat.Prime 8588470817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (83, 1), (137, 1), (23603, 1)]) (.cons p2 (.cons p83 (.cons p137 (.cons p23603 .nil)))) (by decide +kernel)
private theorem row23167 : Covered 23167 23168 :=
  one (certified_pair (j:=23167) (d:=543) p8588469731 p8588470817 (by decide +kernel))
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p110923 : Nat.Prime 110923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p139 .nil))))) (by decide +kernel)
private theorem p8589211583 : Nat.Prime 8589211583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (5531, 1), (110923, 1)]) (.cons p2 (.cons p7 (.cons p5531 (.cons p110923 .nil)))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7723 : Nat.Prime 7723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p107365147 : Nat.Prime 107365147 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (331, 1), (7723, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 (.cons p7723 .nil))))) (by decide +kernel)
private theorem p429460589 : Nat.Prime 429460589 :=
  certified_prime (a:=2) (f:=[(2, 2), (107365147, 1)]) (.cons p2 (.cons p107365147 .nil)) (by decide +kernel)
private theorem p8589211781 : Nat.Prime 8589211781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (429460589, 1)]) (.cons p2 (.cons p5 (.cons p429460589 .nil))) (by decide +kernel)
private theorem row23168 : Covered 23168 23169 :=
  one (certified_pair (j:=23168) (d:=99) p8589211583 p8589211781 (by decide +kernel))
private theorem p168193 : Nat.Prime 168193 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p8589952897 : Nat.Prime 8589952897 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 7), (3, 1), (7, 1), (19, 1), (168193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p168193 .nil))))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5881 : Nat.Prime 5881 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p110127607 : Nat.Prime 110127607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3121, 1), (5881, 1)]) (.cons p2 (.cons p3 (.cons p3121 (.cons p5881 .nil)))) (by decide +kernel)
private theorem p8589953347 : Nat.Prime 8589953347 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (13, 1), (110127607, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p110127607 .nil)))) (by decide +kernel)
private theorem row23169 : Covered 23169 23170 :=
  one (certified_pair (j:=23169) (d:=225) p8589952897 p8589953347 (by decide +kernel))
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p78097211 : Nat.Prime 78097211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (67, 1), (2843, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p67 (.cons p2843 .nil))))) (by decide +kernel)
private theorem p8590693211 : Nat.Prime 8590693211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (78097211, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p78097211 .nil)))) (by decide +kernel)
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p141667 : Nat.Prime 141667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (3373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3373 .nil)))) (by decide +kernel)
private theorem p1416671 : Nat.Prime 1416671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (141667, 1)]) (.cons p2 (.cons p5 (.cons p141667 .nil))) (by decide +kernel)
private theorem p2833343 : Nat.Prime 2833343 :=
  certified_prime (a:=5) (f:=[(2, 1), (1416671, 1)]) (.cons p2 (.cons p1416671 .nil)) (by decide +kernel)
private theorem p8590695977 : Nat.Prime 8590695977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (379, 1), (2833343, 1)]) (.cons p2 (.cons p379 (.cons p2833343 .nil))) (by decide +kernel)
private theorem row23170 : Covered 23170 23171 :=
  one (certified_pair (j:=23170) (d:=1383) p8590693211 p8590695977 (by decide +kernel))
private theorem p69661 : Nat.Prime 69661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1532543 : Nat.Prime 1532543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (69661, 1)]) (.cons p2 (.cons p11 (.cons p69661 .nil))) (by decide +kernel)
private theorem p8591436059 : Nat.Prime 8591436059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2803, 1), (1532543, 1)]) (.cons p2 (.cons p2803 (.cons p1532543 .nil))) (by decide +kernel)
private theorem p1077161 : Nat.Prime 1077161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (3847, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3847 .nil)))) (by decide +kernel)
private theorem p8591436137 : Nat.Prime 8591436137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (997, 1), (1077161, 1)]) (.cons p2 (.cons p997 (.cons p1077161 .nil))) (by decide +kernel)
private theorem row23171 : Covered 23171 23172 :=
  one (certified_pair (j:=23171) (d:=39) p8591436059 p8591436137 (by decide +kernel))
private theorem p867371 : Nat.Prime 867371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (12391, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p12391 .nil)))) (by decide +kernel)
private theorem p8592177127 : Nat.Prime 8592177127 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (127, 1), (867371, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 (.cons p867371 .nil))))) (by decide +kernel)
private theorem p174851 : Nat.Prime 174851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p269 .nil)))) (by decide +kernel)
private theorem p8592178141 : Nat.Prime 8592178141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (13, 1), (174851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p174851 .nil)))))) (by decide +kernel)
private theorem row23172 : Covered 23172 23173 :=
  one (certified_pair (j:=23172) (d:=507) p8592177127 p8592178141 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p28493 : Nat.Prime 28493 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (419, 1)]) (.cons p2 (.cons p17 (.cons p419 .nil))) (by decide +kernel)
private theorem p8592918941 : Nat.Prime 8592918941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (887, 1), (28493, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p887 (.cons p28493 .nil))))) (by decide +kernel)
private theorem p42953 : Nat.Prime 42953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p8592919463 : Nat.Prime 8592919463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (4349, 1), (42953, 1)]) (.cons p2 (.cons p23 (.cons p4349 (.cons p42953 .nil)))) (by decide +kernel)
private theorem row23173 : Covered 23173 23174 :=
  one (certified_pair (j:=23173) (d:=261) p8592918941 p8592919463 (by decide +kernel))
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p3312899 : Nat.Prime 3312899 :=
  certified_prime (a:=2) (f:=[(2, 1), (467, 1), (3547, 1)]) (.cons p2 (.cons p467 (.cons p3547 .nil))) (by decide +kernel)
private theorem p8593660007 : Nat.Prime 8593660007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1297, 1), (3312899, 1)]) (.cons p2 (.cons p1297 (.cons p3312899 .nil))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p8629 : Nat.Prime 8629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p1449673 : Nat.Prime 1449673 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (8629, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8629 .nil)))) (by decide +kernel)
private theorem p165262723 : Nat.Prime 165262723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (1449673, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1449673 .nil)))) (by decide +kernel)
private theorem p8593661597 : Nat.Prime 8593661597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (165262723, 1)]) (.cons p2 (.cons p13 (.cons p165262723 .nil))) (by decide +kernel)
private theorem row23174 : Covered 23174 23175 :=
  one (certified_pair (j:=23174) (d:=795) p8593660007 p8593661597 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p7727 : Nat.Prime 7727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3863, 1)]) (.cons p2 (.cons p3863 .nil)) (by decide +kernel)
private theorem p358100089 : Nat.Prime 358100089 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1931, 1), (7727, 1)]) (.cons p2 (.cons p3 (.cons p1931 (.cons p7727 .nil)))) (by decide +kernel)
private theorem p8594402137 : Nat.Prime 8594402137 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (358100089, 1)]) (.cons p2 (.cons p3 (.cons p358100089 .nil))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8594402731 : Nat.Prime 8594402731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (97, 1), (1613, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p1613 (.cons p1831 .nil)))))) (by decide +kernel)
private theorem row23175 : Covered 23175 23176 :=
  one (certified_pair (j:=23175) (d:=297) p8594402137 p8594402731 (by decide +kernel))
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p1095481 : Nat.Prime 1095481 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p179 .nil))))) (by decide +kernel)
private theorem p8595143927 : Nat.Prime 8595143927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3923, 1), (1095481, 1)]) (.cons p2 (.cons p3923 (.cons p1095481 .nil))) (by decide +kernel)
private theorem p335381 : Nat.Prime 335381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p409 .nil)))) (by decide +kernel)
private theorem p8595144269 : Nat.Prime 8595144269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43, 1), (149, 1), (335381, 1)]) (.cons p2 (.cons p43 (.cons p149 (.cons p335381 .nil)))) (by decide +kernel)
private theorem row23176 : Covered 23176 23177 :=
  one (certified_pair (j:=23176) (d:=171) p8595143927 p8595144269 (by decide +kernel))
private theorem p21211 : Nat.Prime 21211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 .nil))))) (by decide +kernel)
private theorem p8595885017 : Nat.Prime 8595885017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (179, 1), (283, 1), (21211, 1)]) (.cons p2 (.cons p179 (.cons p283 (.cons p21211 .nil)))) (by decide +kernel)
private theorem p9461 : Nat.Prime 9461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p20965577 : Nat.Prime 20965577 :=
  certified_prime (a:=3) (f:=[(2, 3), (277, 1), (9461, 1)]) (.cons p2 (.cons p277 (.cons p9461 .nil))) (by decide +kernel)
private theorem p8595886571 : Nat.Prime 8595886571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (20965577, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p20965577 .nil)))) (by decide +kernel)
private theorem row23177 : Covered 23177 23178 :=
  one (certified_pair (j:=23177) (d:=777) p8595885017 p8595886571 (by decide +kernel))
private theorem p7540901 : Nat.Prime 7540901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (73, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p8596627141 : Nat.Prime 8596627141 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (7540901, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p7540901 .nil))))) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p54167 : Nat.Prime 54167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p73 .nil)))) (by decide +kernel)
private theorem p8596627903 : Nat.Prime 8596627903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (2939, 1), (54167, 1)]) (.cons p2 (.cons p3 (.cons p2939 (.cons p54167 .nil)))) (by decide +kernel)
private theorem row23178 : Covered 23178 23179 :=
  one (certified_pair (j:=23178) (d:=381) p8596627141 p8596627903 (by decide +kernel))
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p4639 : Nat.Prime 4639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p2755567 : Nat.Prime 2755567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (11, 1), (4639, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4639 .nil)))) (by decide +kernel)
private theorem p165334021 : Nat.Prime 165334021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (2755567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2755567 .nil)))) (by decide +kernel)
private theorem p8597369093 : Nat.Prime 8597369093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (165334021, 1)]) (.cons p2 (.cons p13 (.cons p165334021 .nil))) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p448013 : Nat.Prime 448013 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (3613, 1)]) (.cons p2 (.cons p31 (.cons p3613 .nil))) (by decide +kernel)
private theorem p8597369471 : Nat.Prime 8597369471 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (101, 1), (448013, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p101 (.cons p448013 .nil))))) (by decide +kernel)
private theorem row23179 : Covered 23179 23180 :=
  one (certified_pair (j:=23179) (d:=189) p8597369093 p8597369471 (by decide +kernel))
private theorem p854683 : Nat.Prime 854683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (181, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p787 .nil)))) (by decide +kernel)
private theorem p8598110981 : Nat.Prime 8598110981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (503, 1), (854683, 1)]) (.cons p2 (.cons p5 (.cons p503 (.cons p854683 .nil)))) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p24809 : Nat.Prime 24809 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p1339687 : Nat.Prime 1339687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (24809, 1)]) (.cons p2 (.cons p3 (.cons p24809 .nil))) (by decide +kernel)
private theorem p8598111167 : Nat.Prime 8598111167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3209, 1), (1339687, 1)]) (.cons p2 (.cons p3209 (.cons p1339687 .nil))) (by decide +kernel)
private theorem row23180 : Covered 23180 23181 :=
  one (certified_pair (j:=23180) (d:=93) p8598110981 p8598111167 (by decide +kernel))
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p8598852487 : Nat.Prime 8598852487 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (79, 1), (199, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p199 (.cons p1447 .nil)))))) (by decide +kernel)
private theorem p1809523 : Nat.Prime 1809523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (13, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p19 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p716571109 : Nat.Prime 716571109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (1809523, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1809523 .nil)))) (by decide +kernel)
private theorem p8598853309 : Nat.Prime 8598853309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (716571109, 1)]) (.cons p2 (.cons p3 (.cons p716571109 .nil))) (by decide +kernel)
private theorem row23181 : Covered 23181 23182 :=
  one (certified_pair (j:=23181) (d:=411) p8598852487 p8598853309 (by decide +kernel))
private theorem p24570269 : Nat.Prime 24570269 :=
  certified_prime (a:=3) (f:=[(2, 2), (19, 1), (113, 1), (2861, 1)]) (.cons p2 (.cons p19 (.cons p113 (.cons p2861 .nil)))) (by decide +kernel)
private theorem p8599594151 : Nat.Prime 8599594151 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 2), (7, 1), (24570269, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p24570269 .nil)))) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p6779 : Nat.Prime 6779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3389, 1)]) (.cons p2 (.cons p3389 .nil)) (by decide +kernel)
private theorem p8599595357 : Nat.Prime 8599595357 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (11, 2), (2621, 1), (6779, 1)]) (.cons p2 (.cons p11 (.cons p2621 (.cons p6779 .nil)))) (by decide +kernel)
private theorem row23182 : Covered 23182 23183 :=
  one (certified_pair (j:=23182) (d:=603) p8599594151 p8599595357 (by decide +kernel))
private theorem p10969817 : Nat.Prime 10969817 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (43, 1), (223, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p43 (.cons p223 .nil))))) (by decide +kernel)
private theorem p614309753 : Nat.Prime 614309753 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (10969817, 1)]) (.cons p2 (.cons p7 (.cons p10969817 .nil))) (by decide +kernel)
private theorem p8600336543 : Nat.Prime 8600336543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (614309753, 1)]) (.cons p2 (.cons p7 (.cons p614309753 .nil))) (by decide +kernel)
private theorem p17231 : Nat.Prime 17231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1723, 1)]) (.cons p2 (.cons p5 (.cons p1723 .nil))) (by decide +kernel)
private theorem p430016837 : Nat.Prime 430016837 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (367, 1), (17231, 1)]) (.cons p2 (.cons p17 (.cons p367 (.cons p17231 .nil)))) (by decide +kernel)
private theorem p8600336741 : Nat.Prime 8600336741 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (430016837, 1)]) (.cons p2 (.cons p5 (.cons p430016837 .nil))) (by decide +kernel)
private theorem row23183 : Covered 23183 23184 :=
  one (certified_pair (j:=23183) (d:=99) p8600336543 p8600336741 (by decide +kernel))
private theorem p21851 : Nat.Prime 21851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p43439789 : Nat.Prime 43439789 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (71, 1), (21851, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p21851 .nil)))) (by decide +kernel)
private theorem p8601078223 : Nat.Prime 8601078223 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (43439789, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43439789 .nil)))) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p5749 : Nat.Prime 5749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p8601078901 : Nat.Prime 8601078901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (4987, 1), (5749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4987 (.cons p5749 .nil))))) (by decide +kernel)
private theorem row23184 : Covered 23184 23185 :=
  one (certified_pair (j:=23184) (d:=339) p8601078223 p8601078901 (by decide +kernel))
private theorem p4637 : Nat.Prime 4637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p61 .nil))) (by decide +kernel)
private theorem p8601820481 : Nat.Prime 8601820481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (11, 1), (17, 1), (31, 1), (4637, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p31 (.cons p4637 .nil)))))) (by decide +kernel)
private theorem p135151 : Nat.Prime 135151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p8601820547 : Nat.Prime 8601820547 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 2), (263, 1), (135151, 1)]) (.cons p2 (.cons p11 (.cons p263 (.cons p135151 .nil)))) (by decide +kernel)
private theorem row23185 : Covered 23185 23186 :=
  one (certified_pair (j:=23185) (d:=33) p8601820481 p8601820547 (by decide +kernel))
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p56951 : Nat.Prime 56951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (17, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem p8602562453 : Nat.Prime 8602562453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (3433, 1), (56951, 1)]) (.cons p2 (.cons p11 (.cons p3433 (.cons p56951 .nil)))) (by decide +kernel)
private theorem p3089 : Nat.Prime 3089 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p55603 : Nat.Prime 55603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (3089, 1)]) (.cons p2 (.cons p3 (.cons p3089 .nil))) (by decide +kernel)
private theorem p8602562543 : Nat.Prime 8602562543 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (43, 1), (257, 1), (55603, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p257 (.cons p55603 .nil))))) (by decide +kernel)
private theorem row23186 : Covered 23186 23187 :=
  one (certified_pair (j:=23186) (d:=45) p8602562453 p8602562543 (by decide +kernel))
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2833763 : Nat.Prime 2833763 :=
  certified_prime (a:=2) (f:=[(2, 1), (1151, 1), (1231, 1)]) (.cons p2 (.cons p1151 (.cons p1231 .nil))) (by decide +kernel)
private theorem p8603304469 : Nat.Prime 8603304469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1), (2833763, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p2833763 .nil))))) (by decide +kernel)
private theorem p13267 : Nat.Prime 13267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p18013 : Nat.Prime 18013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p108079 : Nat.Prime 108079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (18013, 1)]) (.cons p2 (.cons p3 (.cons p18013 .nil))) (by decide +kernel)
private theorem p8603304559 : Nat.Prime 8603304559 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13267, 1), (108079, 1)]) (.cons p2 (.cons p3 (.cons p13267 (.cons p108079 .nil)))) (by decide +kernel)
private theorem row23187 : Covered 23187 23188 :=
  one (certified_pair (j:=23187) (d:=45) p8603304469 p8603304559 (by decide +kernel))
private theorem p155893 : Nat.Prime 155893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1181 .nil)))) (by decide +kernel)
private theorem p8604046457 : Nat.Prime 8604046457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (6899, 1), (155893, 1)]) (.cons p2 (.cons p6899 (.cons p155893 .nil))) (by decide +kernel)
private theorem p40763 : Nat.Prime 40763 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (229, 1)]) (.cons p2 (.cons p89 (.cons p229 .nil))) (by decide +kernel)
private theorem p81527 : Nat.Prime 81527 :=
  certified_prime (a:=5) (f:=[(2, 1), (40763, 1)]) (.cons p2 (.cons p40763 .nil)) (by decide +kernel)
private theorem p652217 : Nat.Prime 652217 :=
  certified_prime (a:=3) (f:=[(2, 3), (81527, 1)]) (.cons p2 (.cons p81527 .nil)) (by decide +kernel)
private theorem p4302023333 : Nat.Prime 4302023333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (97, 1), (652217, 1)]) (.cons p2 (.cons p17 (.cons p97 (.cons p652217 .nil)))) (by decide +kernel)
private theorem p8604046667 : Nat.Prime 8604046667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4302023333, 1)]) (.cons p2 (.cons p4302023333 .nil)) (by decide +kernel)
private theorem row23188 : Covered 23188 23189 :=
  one (certified_pair (j:=23188) (d:=105) p8604046457 p8604046667 (by decide +kernel))
private theorem p78225341 : Nat.Prime 78225341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (131, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p131 (.cons p409 .nil))))) (by decide +kernel)
private theorem p8604787511 : Nat.Prime 8604787511 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (78225341, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p78225341 .nil)))) (by decide +kernel)
private theorem p379333 : Nat.Prime 379333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (41, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p257 .nil)))) (by decide +kernel)
private theorem p8604789773 : Nat.Prime 8604789773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (53, 1), (107, 1), (379333, 1)]) (.cons p2 (.cons p53 (.cons p107 (.cons p379333 .nil)))) (by decide +kernel)
private theorem row23189 : Covered 23189 23190 :=
  one (certified_pair (j:=23189) (d:=1131) p8604787511 p8604789773 (by decide +kernel))
private theorem p17417 : Nat.Prime 17417 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (311, 1)]) (.cons p2 (.cons p7 (.cons p311 .nil))) (by decide +kernel)
private theorem p8605530697 : Nat.Prime 8605530697 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (173, 1), (17417, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p173 (.cons p17417 .nil)))))) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p53507 : Nat.Prime 53507 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (863, 1)]) (.cons p2 (.cons p31 (.cons p863 .nil))) (by decide +kernel)
private theorem p8605530811 : Nat.Prime 8605530811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (1787, 1), (53507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1787 (.cons p53507 .nil))))) (by decide +kernel)
private theorem row23190 : Covered 23190 23191 :=
  one (certified_pair (j:=23190) (d:=57) p8605530697 p8605530811 (by decide +kernel))
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p50723 : Nat.Prime 50723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3623, 1)]) (.cons p2 (.cons p7 (.cons p3623 .nil))) (by decide +kernel)
private theorem p4303136429 : Nat.Prime 4303136429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (127, 1), (167, 1), (50723, 1)]) (.cons p2 (.cons p127 (.cons p167 (.cons p50723 .nil)))) (by decide +kernel)
private theorem p8606272859 : Nat.Prime 8606272859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4303136429, 1)]) (.cons p2 (.cons p4303136429 .nil)) (by decide +kernel)
private theorem p25013 : Nat.Prime 25013 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (37, 1)]) (.cons p2 (.cons p13 (.cons p37 .nil))) (by decide +kernel)
private theorem p8606272937 : Nat.Prime 8606272937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (41, 1), (1049, 1), (25013, 1)]) (.cons p2 (.cons p41 (.cons p1049 (.cons p25013 .nil)))) (by decide +kernel)
private theorem row23191 : Covered 23191 23192 :=
  one (certified_pair (j:=23191) (d:=39) p8606272859 p8606272937 (by decide +kernel))
private theorem p11415139 : Nat.Prime 11415139 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (41, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p947 .nil))))) (by decide +kernel)
private theorem p8607014807 : Nat.Prime 8607014807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (29, 1), (11415139, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p11415139 .nil)))) (by decide +kernel)
private theorem p8607015341 : Nat.Prime 8607015341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (17, 2), (83, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p83 (.cons p233 .nil))))))) (by decide +kernel)
private theorem row23192 : Covered 23192 23193 :=
  one (certified_pair (j:=23192) (d:=267) p8607014807 p8607015341 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p35803 : Nat.Prime 35803 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 4), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8607757261 : Nat.Prime 8607757261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (4007, 1), (35803, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4007 (.cons p35803 .nil))))) (by decide +kernel)
private theorem p86491 : Nat.Prime 86491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (31, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8607757303 : Nat.Prime 8607757303 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (19, 1), (97, 1), (86491, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 (.cons p86491 .nil))))) (by decide +kernel)
private theorem row23193 : Covered 23193 23194 :=
  one (certified_pair (j:=23193) (d:=21) p8607757261 p8607757303 (by decide +kernel))
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p1302739 : Nat.Prime 1302739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (7487, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p7487 .nil)))) (by decide +kernel)
private theorem p614892809 : Nat.Prime 614892809 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (1302739, 1)]) (.cons p2 (.cons p59 (.cons p1302739 .nil))) (by decide +kernel)
private theorem p8608499327 : Nat.Prime 8608499327 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (7, 1), (614892809, 1)]) (.cons p2 (.cons p7 (.cons p614892809 .nil))) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2865679 : Nat.Prime 2865679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p3163 .nil)))) (by decide +kernel)
private theorem p8608499717 : Nat.Prime 8608499717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (751, 1), (2865679, 1)]) (.cons p2 (.cons p751 (.cons p2865679 .nil))) (by decide +kernel)
private theorem row23194 : Covered 23194 23195 :=
  one (certified_pair (j:=23194) (d:=195) p8608499327 p8608499717 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p8609241587 : Nat.Prime 8609241587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (349, 1), (631, 1), (1777, 1)]) (.cons p2 (.cons p11 (.cons p349 (.cons p631 (.cons p1777 .nil))))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p13327 : Nat.Prime 13327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p2221 .nil))) (by decide +kernel)
private theorem p8609242001 : Nat.Prime 8609242001 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 3), (17, 1), (19, 1), (13327, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p13327 .nil))))) (by decide +kernel)
private theorem row23195 : Covered 23195 23196 :=
  one (certified_pair (j:=23195) (d:=207) p8609241587 p8609242001 (by decide +kernel))
private theorem p15467 : Nat.Prime 15467 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p8609983957 : Nat.Prime 8609983957 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (47, 2), (15467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p15467 .nil))))) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p8609984239 : Nat.Prime 8609984239 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (3221, 1), (9479, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p3221 (.cons p9479 .nil))))) (by decide +kernel)
private theorem row23196 : Covered 23196 23197 :=
  one (certified_pair (j:=23196) (d:=141) p8609983957 p8609984239 (by decide +kernel))
private theorem p391396633 : Nat.Prime 391396633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (1187, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1187 (.cons p1249 .nil))))) (by decide +kernel)
private theorem p8610725927 : Nat.Prime 8610725927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (391396633, 1)]) (.cons p2 (.cons p11 (.cons p391396633 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p17207 : Nat.Prime 17207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1229, 1)]) (.cons p2 (.cons p7 (.cons p1229 .nil))) (by decide +kernel)
private theorem p8610726941 : Nat.Prime 8610726941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (131, 1), (191, 1), (17207, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p191 (.cons p17207 .nil))))) (by decide +kernel)
private theorem row23197 : Covered 23197 23198 :=
  one (certified_pair (j:=23197) (d:=507) p8610725927 p8610726941 (by decide +kernel))
private theorem p2152867069 : Nat.Prime 2152867069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (23, 2), (43, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p43 (.cons p239 .nil)))))) (by decide +kernel)
private theorem p8611468277 : Nat.Prime 8611468277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2152867069, 1)]) (.cons p2 (.cons p2152867069 .nil)) (by decide +kernel)
private theorem p8597 : Nat.Prime 8597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p307 .nil))) (by decide +kernel)
private theorem p326687 : Nat.Prime 326687 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (8597, 1)]) (.cons p2 (.cons p19 (.cons p8597 .nil))) (by decide +kernel)
private theorem p2152867331 : Nat.Prime 2152867331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (659, 1), (326687, 1)]) (.cons p2 (.cons p5 (.cons p659 (.cons p326687 .nil)))) (by decide +kernel)
private theorem p4305734663 : Nat.Prime 4305734663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2152867331, 1)]) (.cons p2 (.cons p2152867331 .nil)) (by decide +kernel)
private theorem p8611469327 : Nat.Prime 8611469327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4305734663, 1)]) (.cons p2 (.cons p4305734663 .nil)) (by decide +kernel)
private theorem row23198 : Covered 23198 23199 :=
  one (certified_pair (j:=23198) (d:=525) p8611468277 p8611469327 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1285021 : Nat.Prime 1285021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (11, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p8612210743 : Nat.Prime 8612210743 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1117, 1), (1285021, 1)]) (.cons p2 (.cons p3 (.cons p1117 (.cons p1285021 .nil)))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11041297 : Nat.Prime 11041297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (17, 1), (1933, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p1933 .nil))))) (by decide +kernel)
private theorem p8612211661 : Nat.Prime 8612211661 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (11041297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p11041297 .nil))))) (by decide +kernel)
private theorem row23199 : Covered 23199 23200 :=
  one (certified_pair (j:=23199) (d:=459) p8612210743 p8612211661 (by decide +kernel))
private theorem p84449 : Nat.Prime 84449 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p8612953511 : Nat.Prime 8612953511 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (47, 1), (84449, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p47 (.cons p84449 .nil)))))) (by decide +kernel)
private theorem p141233 : Nat.Prime 141233 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p17795359 : Nat.Prime 17795359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (141233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p141233 .nil)))) (by decide +kernel)
private theorem p8612953757 : Nat.Prime 8612953757 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (11, 2), (17795359, 1)]) (.cons p2 (.cons p11 (.cons p17795359 .nil))) (by decide +kernel)
private theorem row23200 : Covered 23200 23201 :=
  one (certified_pair (j:=23200) (d:=123) p8612953511 p8612953757 (by decide +kernel))
private theorem p4306847981 : Nat.Prime 4306847981 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (23, 1), (31, 1), (149, 1), (2027, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 (.cons p149 (.cons p2027 .nil)))))) (by decide +kernel)
private theorem p8613695963 : Nat.Prime 8613695963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4306847981, 1)]) (.cons p2 (.cons p4306847981 .nil)) (by decide +kernel)
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p8613696233 : Nat.Prime 8613696233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (29, 1), (41, 1), (179, 1), (5059, 1)]) (.cons p2 (.cons p29 (.cons p41 (.cons p179 (.cons p5059 .nil))))) (by decide +kernel)
private theorem row23201 : Covered 23201 23202 :=
  one (certified_pair (j:=23201) (d:=135) p8613695963 p8613696233 (by decide +kernel))
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p47317 : Nat.Prime 47317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (3943, 1)]) (.cons p2 (.cons p3 (.cons p3943 .nil))) (by decide +kernel)
private theorem p8614438387 : Nat.Prime 8614438387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (1597, 1), (47317, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1597 (.cons p47317 .nil))))) (by decide +kernel)
private theorem p652609 : Nat.Prime 652609 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (11, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p103 .nil)))) (by decide +kernel)
private theorem p8614438801 : Nat.Prime 8614438801 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (652609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p652609 .nil))))) (by decide +kernel)
private theorem row23202 : Covered 23202 23203 :=
  one (certified_pair (j:=23202) (d:=207) p8614438387 p8614438801 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p125659 : Nat.Prime 125659 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p8615181041 : Nat.Prime 8615181041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (857, 1), (125659, 1)]) (.cons p2 (.cons p5 (.cons p857 (.cons p125659 .nil)))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p33181 : Nat.Prime 33181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 .nil))))) (by decide +kernel)
private theorem p8615181203 : Nat.Prime 8615181203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (131, 1), (991, 1), (33181, 1)]) (.cons p2 (.cons p131 (.cons p991 (.cons p33181 .nil)))) (by decide +kernel)
private theorem row23203 : Covered 23203 23204 :=
  one (certified_pair (j:=23203) (d:=81) p8615181041 p8615181203 (by decide +kernel))
private theorem p10729 : Nat.Prime 10729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p16061 : Nat.Prime 16061 :=
  certified_prime (a:=12) (f:=[(2, 2), (5, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p8615923451 : Nat.Prime 8615923451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (10729, 1), (16061, 1)]) (.cons p2 (.cons p5 (.cons p10729 (.cons p16061 .nil)))) (by decide +kernel)
private theorem p59273 : Nat.Prime 59273 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (239, 1)]) (.cons p2 (.cons p31 (.cons p239 .nil))) (by decide +kernel)
private theorem p13632791 : Nat.Prime 13632791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (59273, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p59273 .nil)))) (by decide +kernel)
private theorem p8615923913 : Nat.Prime 8615923913 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (79, 1), (13632791, 1)]) (.cons p2 (.cons p79 (.cons p13632791 .nil))) (by decide +kernel)
private theorem row23204 : Covered 23204 23205 :=
  one (certified_pair (j:=23204) (d:=231) p8615923451 p8615923913 (by decide +kernel))
private theorem p7411 : Nat.Prime 7411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p8616665947 : Nat.Prime 8616665947 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (31, 1), (47, 1), (7411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p31 (.cons p47 (.cons p7411 .nil))))))) (by decide +kernel)
private theorem p12973 : Nat.Prime 12973 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p8616666601 : Nat.Prime 8616666601 :=
  certified_prime_with_fuel (fuel:=34) (a:=47) (f:=[(2, 3), (3, 4), (5, 2), (41, 1), (12973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p12973 .nil))))) (by decide +kernel)
private theorem row23205 : Covered 23205 23206 :=
  one (certified_pair (j:=23205) (d:=327) p8616665947 p8616666601 (by decide +kernel))
private theorem p17166151 : Nat.Prime 17166151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (37, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p1031 .nil))))) (by decide +kernel)
private theorem p8617407803 : Nat.Prime 8617407803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (251, 1), (17166151, 1)]) (.cons p2 (.cons p251 (.cons p17166151 .nil))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7927 : Nat.Prime 7927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p67943 : Nat.Prime 67943 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p211 .nil)))) (by decide +kernel)
private theorem p135887 : Nat.Prime 135887 :=
  certified_prime (a:=5) (f:=[(2, 1), (67943, 1)]) (.cons p2 (.cons p67943 .nil)) (by decide +kernel)
private theorem p8617409993 : Nat.Prime 8617409993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7927, 1), (135887, 1)]) (.cons p2 (.cons p7927 (.cons p135887 .nil))) (by decide +kernel)
private theorem row23206 : Covered 23206 23207 :=
  one (certified_pair (j:=23206) (d:=1095) p8617407803 p8617409993 (by decide +kernel))
private theorem p8618151011 : Nat.Prime 8618151011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (331, 1), (431, 1), (863, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p331 (.cons p431 (.cons p863 .nil)))))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p17189 : Nat.Prime 17189 :=
  certified_prime (a:=2) (f:=[(2, 2), (4297, 1)]) (.cons p2 (.cons p4297 .nil)) (by decide +kernel)
private theorem p269317253 : Nat.Prime 269317253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3917, 1), (17189, 1)]) (.cons p2 (.cons p3917 (.cons p17189 .nil))) (by decide +kernel)
private theorem p8618152097 : Nat.Prime 8618152097 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (269317253, 1)]) (.cons p2 (.cons p269317253 .nil)) (by decide +kernel)
private theorem row23207 : Covered 23207 23208 :=
  one (certified_pair (j:=23207) (d:=543) p8618151011 p8618152097 (by decide +kernel))
private theorem p8273 : Nat.Prime 8273 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p8618894131 : Nat.Prime 8618894131 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 2), (41, 1), (8273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p41 (.cons p8273 .nil))))))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p59853433 : Nat.Prime 59853433 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (967, 1), (2579, 1)]) (.cons p2 (.cons p3 (.cons p967 (.cons p2579 .nil)))) (by decide +kernel)
private theorem p8618894353 : Nat.Prime 8618894353 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 2), (59853433, 1)]) (.cons p2 (.cons p3 (.cons p59853433 .nil))) (by decide +kernel)
private theorem row23208 : Covered 23208 23209 :=
  one (certified_pair (j:=23208) (d:=111) p8618894131 p8618894353 (by decide +kernel))
private theorem p8619636323 : Nat.Prime 8619636323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (293, 1), (1031, 1), (1297, 1)]) (.cons p2 (.cons p11 (.cons p293 (.cons p1031 (.cons p1297 .nil))))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p8599 : Nat.Prime 8599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p1433 .nil))) (by decide +kernel)
private theorem p8619637601 : Nat.Prime 8619637601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 2), (7, 1), (179, 1), (8599, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p179 (.cons p8599 .nil))))) (by decide +kernel)
private theorem row23209 : Covered 23209 23210 :=
  one (certified_pair (j:=23209) (d:=639) p8619636323 p8619637601 (by decide +kernel))
private theorem p7509041 : Nat.Prime 7509041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (11, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p23 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p8620379069 : Nat.Prime 8620379069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (7509041, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p7509041 .nil)))) (by decide +kernel)
private theorem p3535841 : Nat.Prime 3535841 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 2), (11, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem p8620380359 : Nat.Prime 8620380359 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (23, 1), (53, 1), (3535841, 1)]) (.cons p2 (.cons p23 (.cons p53 (.cons p3535841 .nil)))) (by decide +kernel)
private theorem row23210 : Covered 23210 23211 :=
  one (certified_pair (j:=23210) (d:=645) p8620379069 p8620380359 (by decide +kernel))
private theorem p718426789 : Nat.Prime 718426789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (173, 1), (401, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p401 (.cons p863 .nil))))) (by decide +kernel)
private theorem p8621121469 : Nat.Prime 8621121469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (718426789, 1)]) (.cons p2 (.cons p3 (.cons p718426789 .nil))) (by decide +kernel)
private theorem p16421 : Nat.Prime 16421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p821 .nil))) (by decide +kernel)
private theorem p4861 : Nat.Prime 4861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p29167 : Nat.Prime 29167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4861, 1)]) (.cons p2 (.cons p3 (.cons p4861 .nil))) (by decide +kernel)
private theorem p8621123527 : Nat.Prime 8621123527 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (16421, 1), (29167, 1)]) (.cons p2 (.cons p3 (.cons p16421 (.cons p29167 .nil)))) (by decide +kernel)
private theorem row23211 : Covered 23211 23212 :=
  one (certified_pair (j:=23211) (d:=1029) p8621121469 p8621123527 (by decide +kernel))
private theorem p25309 : Nat.Prime 25309 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 2), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4310932589 : Nat.Prime 4310932589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (97, 1), (439, 1), (25309, 1)]) (.cons p2 (.cons p97 (.cons p439 (.cons p25309 .nil)))) (by decide +kernel)
private theorem p8621865179 : Nat.Prime 8621865179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4310932589, 1)]) (.cons p2 (.cons p4310932589 .nil)) (by decide +kernel)
private theorem p25889 : Nat.Prime 25889 :=
  certified_prime (a:=3) (f:=[(2, 5), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p8621865449 : Nat.Prime 8621865449 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (313, 1), (25889, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p313 (.cons p25889 .nil))))) (by decide +kernel)
private theorem row23212 : Covered 23212 23213 :=
  one (certified_pair (j:=23212) (d:=135) p8621865179 p8621865449 (by decide +kernel))
private theorem p3571 : Nat.Prime 3571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p8622608021 : Nat.Prime 8622608021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (37, 1), (251, 1), (3571, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p251 (.cons p3571 .nil)))))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p13309 : Nat.Prime 13309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p8622608303 : Nat.Prime 8622608303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (11, 1), (601, 1), (13309, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p601 (.cons p13309 .nil))))) (by decide +kernel)
private theorem row23213 : Covered 23213 23214 :=
  one (certified_pair (j:=23213) (d:=141) p8622608021 p8622608303 (by decide +kernel))
private theorem p359306273 : Nat.Prime 359306273 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (613, 1), (1409, 1)]) (.cons p2 (.cons p13 (.cons p613 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p8623350553 : Nat.Prime 8623350553 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (359306273, 1)]) (.cons p2 (.cons p3 (.cons p359306273 .nil))) (by decide +kernel)
private theorem p9539 : Nat.Prime 9539 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p19079 : Nat.Prime 19079 :=
  certified_prime (a:=7) (f:=[(2, 1), (9539, 1)]) (.cons p2 (.cons p9539 .nil)) (by decide +kernel)
private theorem p343423 : Nat.Prime 343423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19079, 1)]) (.cons p2 (.cons p3 (.cons p19079 .nil))) (by decide +kernel)
private theorem p8623351531 : Nat.Prime 8623351531 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 4), (5, 1), (31, 1), (343423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p343423 .nil))))) (by decide +kernel)
private theorem row23214 : Covered 23214 23215 :=
  one (certified_pair (j:=23214) (d:=489) p8623350553 p8623351531 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p572269 : Nat.Prime 572269 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (103, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p463 .nil)))) (by decide +kernel)
private theorem p8624093831 : Nat.Prime 8624093831 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (137, 1), (572269, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p137 (.cons p572269 .nil))))) (by decide +kernel)
private theorem p7210781 : Nat.Prime 7210781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (89, 1), (4051, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p4051 .nil)))) (by decide +kernel)
private theorem p8624094077 : Nat.Prime 8624094077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (7210781, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p7210781 .nil)))) (by decide +kernel)
private theorem row23215 : Covered 23215 23216 :=
  one (certified_pair (j:=23215) (d:=123) p8624093831 p8624094077 (by decide +kernel))
private theorem p8389919 : Nat.Prime 8389919 :=
  certified_prime (a:=13) (f:=[(2, 1), (59, 1), (97, 1), (733, 1)]) (.cons p2 (.cons p59 (.cons p97 (.cons p733 .nil)))) (by decide +kernel)
private theorem p8624836733 : Nat.Prime 8624836733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (257, 1), (8389919, 1)]) (.cons p2 (.cons p257 (.cons p8389919 .nil))) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p44457923 : Nat.Prime 44457923 :=
  certified_prime (a:=2) (f:=[(2, 1), (4519, 1), (4919, 1)]) (.cons p2 (.cons p4519 (.cons p4919 .nil))) (by decide +kernel)
private theorem p8624837063 : Nat.Prime 8624837063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (97, 1), (44457923, 1)]) (.cons p2 (.cons p97 (.cons p44457923 .nil))) (by decide +kernel)
private theorem row23216 : Covered 23216 23217 :=
  one (certified_pair (j:=23216) (d:=165) p8624836733 p8624837063 (by decide +kernel))
private theorem p3159553 : Nat.Prime 3159553 :=
  certified_prime (a:=10) (f:=[(2, 9), (3, 1), (11, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8625579691 : Nat.Prime 8625579691 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (3159553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p3159553 .nil)))))) (by decide +kernel)
private theorem p39933241 : Nat.Prime 39933241 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (43, 1), (71, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p71 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p8625580057 : Nat.Prime 8625580057 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (39933241, 1)]) (.cons p2 (.cons p3 (.cons p39933241 .nil))) (by decide +kernel)
private theorem row23217 : Covered 23217 23218 :=
  one (certified_pair (j:=23217) (d:=183) p8625579691 p8625580057 (by decide +kernel))
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p22277 : Nat.Prime 22277 :=
  certified_prime (a:=2) (f:=[(2, 2), (5569, 1)]) (.cons p2 (.cons p5569 .nil)) (by decide +kernel)
private theorem p38723 : Nat.Prime 38723 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1019, 1)]) (.cons p2 (.cons p19 (.cons p1019 .nil))) (by decide +kernel)
private theorem p8626322711 : Nat.Prime 8626322711 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (22277, 1), (38723, 1)]) (.cons p2 (.cons p5 (.cons p22277 (.cons p38723 .nil)))) (by decide +kernel)
private theorem p35747 : Nat.Prime 35747 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (293, 1)]) (.cons p2 (.cons p61 (.cons p293 .nil))) (by decide +kernel)
private theorem p8626323053 : Nat.Prime 8626323053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (43, 1), (61, 1), (35747, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p61 (.cons p35747 .nil))))) (by decide +kernel)
private theorem row23218 : Covered 23218 23219 :=
  one (certified_pair (j:=23218) (d:=171) p8626322711 p8626323053 (by decide +kernel))
private theorem p227531 : Nat.Prime 227531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p373 .nil)))) (by decide +kernel)
private theorem p8627065397 : Nat.Prime 8627065397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (9479, 1), (227531, 1)]) (.cons p2 (.cons p9479 (.cons p227531 .nil))) (by decide +kernel)
private theorem p16567 : Nat.Prime 16567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p251 .nil)))) (by decide +kernel)
private theorem p8627066447 : Nat.Prime 8627066447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (31, 1), (37, 1), (227, 1), (16567, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p227 (.cons p16567 .nil))))) (by decide +kernel)
private theorem row23219 : Covered 23219 23220 :=
  one (certified_pair (j:=23219) (d:=525) p8627065397 p8627066447 (by decide +kernel))
private theorem p673837 : Nat.Prime 673837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p241 .nil)))) (by decide +kernel)
private theorem p8627808949 : Nat.Prime 8627808949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (97, 1), (673837, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 (.cons p673837 .nil))))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p3709 : Nat.Prime 3709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p8627809039 : Nat.Prime 8627809039 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 1), (229, 1), (1693, 1), (3709, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p1693 (.cons p3709 .nil))))) (by decide +kernel)
private theorem row23220 : Covered 23220 23221 :=
  one (certified_pair (j:=23220) (d:=45) p8627808949 p8627809039 (by decide +kernel))
private theorem p8011 : Nat.Prime 8011 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p8628551969 : Nat.Prime 8628551969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (97, 1), (347, 1), (8011, 1)]) (.cons p2 (.cons p97 (.cons p347 (.cons p8011 .nil)))) (by decide +kernel)
private theorem p5861 : Nat.Prime 5861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p293 .nil))) (by decide +kernel)
private theorem p105499 : Nat.Prime 105499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5861, 1)]) (.cons p2 (.cons p3 (.cons p5861 .nil))) (by decide +kernel)
private theorem p616325159 : Nat.Prime 616325159 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (127, 1), (105499, 1)]) (.cons p2 (.cons p23 (.cons p127 (.cons p105499 .nil)))) (by decide +kernel)
private theorem p8628552227 : Nat.Prime 8628552227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (616325159, 1)]) (.cons p2 (.cons p7 (.cons p616325159 .nil))) (by decide +kernel)
private theorem row23221 : Covered 23221 23222 :=
  one (certified_pair (j:=23221) (d:=129) p8628551969 p8628552227 (by decide +kernel))
private theorem p40357 : Nat.Prime 40357 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (19, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1078661897 : Nat.Prime 1078661897 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (257, 1), (40357, 1)]) (.cons p2 (.cons p13 (.cons p257 (.cons p40357 .nil)))) (by decide +kernel)
private theorem p8629295177 : Nat.Prime 8629295177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1078661897, 1)]) (.cons p2 (.cons p1078661897 .nil)) (by decide +kernel)
private theorem p1018807 : Nat.Prime 1018807 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (277, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p613 .nil)))) (by decide +kernel)
private theorem p8629295291 : Nat.Prime 8629295291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 2), (1018807, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1018807 .nil))))) (by decide +kernel)
private theorem row23222 : Covered 23222 23223 :=
  one (certified_pair (j:=23222) (d:=57) p8629295177 p8629295291 (by decide +kernel))
private theorem p11237029 : Nat.Prime 11237029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 2), (71, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 (.cons p109 .nil))))) (by decide +kernel)
private theorem p8630038273 : Nat.Prime 8630038273 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 8), (3, 1), (11237029, 1)]) (.cons p2 (.cons p3 (.cons p11237029 .nil))) (by decide +kernel)
private theorem p95889317 : Nat.Prime 95889317 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (61, 1), (23117, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p23117 .nil)))) (by decide +kernel)
private theorem p8630038531 : Nat.Prime 8630038531 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (95889317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p95889317 .nil)))) (by decide +kernel)
private theorem row23223 : Covered 23223 23224 :=
  one (certified_pair (j:=23223) (d:=129) p8630038273 p8630038531 (by decide +kernel))
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p8630781281 : Nat.Prime 8630781281 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (23, 1), (101, 1), (2111, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p101 (.cons p2111 .nil)))))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p29173 : Nat.Prime 29173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p1050229 : Nat.Prime 1050229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29173, 1)]) (.cons p2 (.cons p3 (.cons p29173 .nil))) (by decide +kernel)
private theorem p8630781923 : Nat.Prime 8630781923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (587, 1), (1050229, 1)]) (.cons p2 (.cons p7 (.cons p587 (.cons p1050229 .nil)))) (by decide +kernel)
private theorem row23224 : Covered 23224 23225 :=
  one (certified_pair (j:=23224) (d:=321) p8630781281 p8630781923 (by decide +kernel))
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p30181 : Nat.Prime 30181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 .nil)))) (by decide +kernel)
private theorem p616537469 : Nat.Prime 616537469 :=
  certified_prime (a:=2) (f:=[(2, 2), (5107, 1), (30181, 1)]) (.cons p2 (.cons p5107 (.cons p30181 .nil))) (by decide +kernel)
private theorem p8631524567 : Nat.Prime 8631524567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (616537469, 1)]) (.cons p2 (.cons p7 (.cons p616537469 .nil))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p8631525101 : Nat.Prime 8631525101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (23, 1), (311, 1), (1097, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p311 (.cons p1097 .nil)))))) (by decide +kernel)
private theorem row23225 : Covered 23225 23226 :=
  one (certified_pair (j:=23225) (d:=267) p8631524567 p8631525101 (by decide +kernel))
private theorem p33458401 : Nat.Prime 33458401 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 3), (5, 2), (1549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p8632267459 : Nat.Prime 8632267459 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (33458401, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p33458401 .nil)))) (by decide +kernel)
private theorem p21481 : Nat.Prime 21481 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 .nil)))) (by decide +kernel)
private theorem p8632268737 : Nat.Prime 8632268737 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (13, 1), (23, 1), (21481, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 (.cons p21481 .nil)))))) (by decide +kernel)
private theorem row23226 : Covered 23226 23227 :=
  one (certified_pair (j:=23226) (d:=639) p8632267459 p8632268737 (by decide +kernel))
private theorem p35869 : Nat.Prime 35869 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p143477 : Nat.Prime 143477 :=
  certified_prime (a:=2) (f:=[(2, 2), (35869, 1)]) (.cons p2 (.cons p35869 .nil)) (by decide +kernel)
private theorem p8633011091 : Nat.Prime 8633011091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (547, 1), (143477, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p547 (.cons p143477 .nil))))) (by decide +kernel)
private theorem p539563231 : Nat.Prime 539563231 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (37, 1), (311, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p311 (.cons p521 .nil)))))) (by decide +kernel)
private theorem p8633011697 : Nat.Prime 8633011697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (539563231, 1)]) (.cons p2 (.cons p539563231 .nil)) (by decide +kernel)
private theorem row23227 : Covered 23227 23228 :=
  one (certified_pair (j:=23227) (d:=303) p8633011091 p8633011697 (by decide +kernel))
private theorem p283837 : Nat.Prime 283837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (31, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p109 .nil))))) (by decide +kernel)
private theorem p8633753867 : Nat.Prime 8633753867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (67, 1), (227, 1), (283837, 1)]) (.cons p2 (.cons p67 (.cons p227 (.cons p283837 .nil)))) (by decide +kernel)
private theorem p16001 : Nat.Prime 16001 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p67447 : Nat.Prime 67447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1249, 1)]) (.cons p2 (.cons p3 (.cons p1249 .nil))) (by decide +kernel)
private theorem p8633755577 : Nat.Prime 8633755577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (16001, 1), (67447, 1)]) (.cons p2 (.cons p16001 (.cons p67447 .nil))) (by decide +kernel)
private theorem row23228 : Covered 23228 23229 :=
  one (certified_pair (j:=23228) (d:=855) p8633753867 p8633755577 (by decide +kernel))
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p8634497527 : Nat.Prime 8634497527 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (29, 1), (37, 1), (167, 1), (2677, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p167 (.cons p2677 .nil)))))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p18329 : Nat.Prime 18329 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p8634498637 : Nat.Prime 8634498637 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (1061, 1), (18329, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1061 (.cons p18329 .nil))))) (by decide +kernel)
private theorem row23229 : Covered 23229 23230 :=
  one (certified_pair (j:=23229) (d:=555) p8634497527 p8634498637 (by decide +kernel))
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8177311 : Nat.Prime 8177311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (43, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p2113 .nil))))) (by decide +kernel)
private theorem p49063867 : Nat.Prime 49063867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (8177311, 1)]) (.cons p2 (.cons p3 (.cons p8177311 .nil))) (by decide +kernel)
private theorem p196255469 : Nat.Prime 196255469 :=
  certified_prime (a:=2) (f:=[(2, 2), (49063867, 1)]) (.cons p2 (.cons p49063867 .nil)) (by decide +kernel)
private theorem p8635240637 : Nat.Prime 8635240637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (196255469, 1)]) (.cons p2 (.cons p11 (.cons p196255469 .nil))) (by decide +kernel)
private theorem p52529 : Nat.Prime 52529 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p8635242311 : Nat.Prime 8635242311 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (967, 1), (52529, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p967 (.cons p52529 .nil))))) (by decide +kernel)
private theorem row23230 : Covered 23230 23231 :=
  one (certified_pair (j:=23230) (d:=837) p8635240637 p8635242311 (by decide +kernel))
private theorem p10903 : Nat.Prime 10903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p43613 : Nat.Prime 43613 :=
  certified_prime (a:=2) (f:=[(2, 2), (10903, 1)]) (.cons p2 (.cons p10903 .nil)) (by decide +kernel)
private theorem p8635984583 : Nat.Prime 8635984583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (181, 1), (547, 1), (43613, 1)]) (.cons p2 (.cons p181 (.cons p547 (.cons p43613 .nil)))) (by decide +kernel)
private theorem p21143 : Nat.Prime 21143 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (31, 2)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p2158996303 : Nat.Prime 2158996303 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 3), (31, 1), (61, 1), (21143, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p61 (.cons p21143 .nil))))) (by decide +kernel)
private theorem p8635985213 : Nat.Prime 8635985213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2158996303, 1)]) (.cons p2 (.cons p2158996303 .nil)) (by decide +kernel)
private theorem row23231 : Covered 23231 23232 :=
  one (certified_pair (j:=23231) (d:=315) p8635984583 p8635985213 (by decide +kernel))
private theorem p135913 : Nat.Prime 135913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p809 .nil)))) (by decide +kernel)
private theorem p8636727499 : Nat.Prime 8636727499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (89, 1), (135913, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p89 (.cons p135913 .nil)))))) (by decide +kernel)
private theorem p18397 : Nat.Prime 18397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p8636729209 : Nat.Prime 8636729209 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (31, 1), (631, 1), (18397, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p631 (.cons p18397 .nil))))) (by decide +kernel)
private theorem row23232 : Covered 23232 23233 :=
  one (certified_pair (j:=23232) (d:=855) p8636727499 p8636729209 (by decide +kernel))
private theorem p8637471761 : Nat.Prime 8637471761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (337, 1), (421, 1), (761, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p421 (.cons p761 .nil))))) (by decide +kernel)
private theorem p48481 : Nat.Prime 48481 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p8637471923 : Nat.Prime 8637471923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (229, 1), (389, 1), (48481, 1)]) (.cons p2 (.cons p229 (.cons p389 (.cons p48481 .nil)))) (by decide +kernel)
private theorem row23233 : Covered 23233 23234 :=
  one (certified_pair (j:=23233) (d:=81) p8637471761 p8637471923 (by decide +kernel))
private theorem p9613 : Nat.Prime 9613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p38453 : Nat.Prime 38453 :=
  certified_prime (a:=2) (f:=[(2, 2), (9613, 1)]) (.cons p2 (.cons p9613 .nil)) (by decide +kernel)
private theorem p76907 : Nat.Prime 76907 :=
  certified_prime (a:=2) (f:=[(2, 1), (38453, 1)]) (.cons p2 (.cons p38453 .nil)) (by decide +kernel)
private theorem p461443 : Nat.Prime 461443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (76907, 1)]) (.cons p2 (.cons p3 (.cons p76907 .nil))) (by decide +kernel)
private theorem p4614431 : Nat.Prime 4614431 :=
  certified_prime (a:=31) (f:=[(2, 1), (5, 1), (461443, 1)]) (.cons p2 (.cons p5 (.cons p461443 .nil))) (by decide +kernel)
private theorem p27686587 : Nat.Prime 27686587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4614431, 1)]) (.cons p2 (.cons p3 (.cons p4614431 .nil))) (by decide +kernel)
private theorem p166119523 : Nat.Prime 166119523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (27686587, 1)]) (.cons p2 (.cons p3 (.cons p27686587 .nil))) (by decide +kernel)
private theorem p8638215197 : Nat.Prime 8638215197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (166119523, 1)]) (.cons p2 (.cons p13 (.cons p166119523 .nil))) (by decide +kernel)
private theorem p53569 : Nat.Prime 53569 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 3), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p80627 : Nat.Prime 80627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p443 .nil)))) (by decide +kernel)
private theorem p8638215527 : Nat.Prime 8638215527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (53569, 1), (80627, 1)]) (.cons p2 (.cons p53569 (.cons p80627 .nil))) (by decide +kernel)
private theorem row23234 : Covered 23234 23235 :=
  one (certified_pair (j:=23234) (d:=165) p8638215197 p8638215527 (by decide +kernel))
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p8638958899 : Nat.Prime 8638958899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (223, 1), (599, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p599 (.cons p3593 .nil))))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p179978311 : Nat.Prime 179978311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (1291, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1291 (.cons p1549 .nil))))) (by decide +kernel)
private theorem p8638958929 : Nat.Prime 8638958929 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (179978311, 1)]) (.cons p2 (.cons p3 (.cons p179978311 .nil))) (by decide +kernel)
private theorem row23235 : Covered 23235 23236 :=
  one (certified_pair (j:=23235) (d:=15) p8638958899 p8638958929 (by decide +kernel))
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p8639702429 : Nat.Prime 8639702429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (2777, 1), (4831, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p2777 (.cons p4831 .nil))))) (by decide +kernel)
private theorem p12101 : Nat.Prime 12101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p8639702567 : Nat.Prime 8639702567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (23, 1), (83, 1), (12101, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p23 (.cons p83 (.cons p12101 .nil)))))) (by decide +kernel)
private theorem row23236 : Covered 23236 23237 :=
  one (certified_pair (j:=23236) (d:=69) p8639702429 p8639702567 (by decide +kernel))
private theorem p11621 : Nat.Prime 11621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p540027871 : Nat.Prime 540027871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1549, 1), (11621, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1549 (.cons p11621 .nil))))) (by decide +kernel)
private theorem p8640445937 : Nat.Prime 8640445937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (540027871, 1)]) (.cons p2 (.cons p540027871 .nil)) (by decide +kernel)
private theorem p8640446291 : Nat.Prime 8640446291 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (439, 1), (479, 1), (587, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p439 (.cons p479 (.cons p587 .nil)))))) (by decide +kernel)
private theorem row23237 : Covered 23237 23238 :=
  one (certified_pair (j:=23237) (d:=177) p8640445937 p8640446291 (by decide +kernel))
private theorem p261379 : Nat.Prime 261379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p8641189741 : Nat.Prime 8641189741 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (29, 1), (261379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p261379 .nil)))))) (by decide +kernel)
private theorem p160022033 : Nat.Prime 160022033 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (127, 1), (1291, 1)]) (.cons p2 (.cons p61 (.cons p127 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p8641189783 : Nat.Prime 8641189783 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (160022033, 1)]) (.cons p2 (.cons p3 (.cons p160022033 .nil))) (by decide +kernel)
private theorem row23238 : Covered 23238 23239 :=
  one (certified_pair (j:=23238) (d:=21) p8641189741 p8641189783 (by decide +kernel))
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p56687 : Nat.Prime 56687 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (4049, 1)]) (.cons p2 (.cons p7 (.cons p4049 .nil))) (by decide +kernel)
private theorem p8641933151 : Nat.Prime 8641933151 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 2), (3049, 1), (56687, 1)]) (.cons p2 (.cons p5 (.cons p3049 (.cons p56687 .nil)))) (by decide +kernel)
private theorem p21577 : Nat.Prime 21577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p100129 : Nat.Prime 100129 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p8641933733 : Nat.Prime 8641933733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (21577, 1), (100129, 1)]) (.cons p2 (.cons p21577 (.cons p100129 .nil))) (by decide +kernel)
private theorem row23239 : Covered 23239 23240 :=
  one (certified_pair (j:=23239) (d:=291) p8641933151 p8641933733 (by decide +kernel))
private theorem p21397 : Nat.Prime 21397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p1783 .nil))) (by decide +kernel)
private theorem p11554381 : Nat.Prime 11554381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (21397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21397 .nil)))) (by decide +kernel)
private theorem p8642676989 : Nat.Prime 8642676989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (11554381, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p11554381 .nil)))) (by decide +kernel)
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p634651 : Nat.Prime 634651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (4231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4231 .nil)))) (by decide +kernel)
private theorem p8642677319 : Nat.Prime 8642677319 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (619, 1), (634651, 1)]) (.cons p2 (.cons p11 (.cons p619 (.cons p634651 .nil)))) (by decide +kernel)
private theorem row23240 : Covered 23240 23241 :=
  one (certified_pair (j:=23240) (d:=165) p8642676989 p8642677319 (by decide +kernel))
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p486679 : Nat.Prime 486679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (2797, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2797 .nil)))) (by decide +kernel)
private theorem p4866791 : Nat.Prime 4866791 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (486679, 1)]) (.cons p2 (.cons p5 (.cons p486679 .nil))) (by decide +kernel)
private theorem p8643420817 : Nat.Prime 8643420817 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (37, 1), (4866791, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p4866791 .nil)))) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p30650429 : Nat.Prime 30650429 :=
  certified_prime (a:=2) (f:=[(2, 2), (2357, 1), (3251, 1)]) (.cons p2 (.cons p2357 (.cons p3251 .nil))) (by decide +kernel)
private theorem p8643420979 : Nat.Prime 8643420979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (30650429, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p30650429 .nil)))) (by decide +kernel)
private theorem row23241 : Covered 23241 23242 :=
  one (certified_pair (j:=23241) (d:=81) p8643420817 p8643420979 (by decide +kernel))
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p101653 : Nat.Prime 101653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (43, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p197 .nil)))) (by decide +kernel)
private theorem p8644164509 : Nat.Prime 8644164509 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (3037, 1), (101653, 1)]) (.cons p2 (.cons p7 (.cons p3037 (.cons p101653 .nil)))) (by decide +kernel)
private theorem p19937 : Nat.Prime 19937 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p89 .nil))) (by decide +kernel)
private theorem p36131 : Nat.Prime 36131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3613, 1)]) (.cons p2 (.cons p5 (.cons p3613 .nil))) (by decide +kernel)
private theorem p216787 : Nat.Prime 216787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (36131, 1)]) (.cons p2 (.cons p3 (.cons p36131 .nil))) (by decide +kernel)
private theorem p8644164839 : Nat.Prime 8644164839 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (19937, 1), (216787, 1)]) (.cons p2 (.cons p19937 (.cons p216787 .nil))) (by decide +kernel)
private theorem row23242 : Covered 23242 23243 :=
  one (certified_pair (j:=23242) (d:=165) p8644164509 p8644164839 (by decide +kernel))
private theorem p8644908443 : Nat.Prime 8644908443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 2), (967, 1), (15467, 1)]) (.cons p2 (.cons p17 (.cons p967 (.cons p15467 .nil)))) (by decide +kernel)
private theorem p4649 : Nat.Prime 4649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p216122713 : Nat.Prime 216122713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (149, 1), (4649, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p149 (.cons p4649 .nil))))) (by decide +kernel)
private theorem p8644908521 : Nat.Prime 8644908521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (216122713, 1)]) (.cons p2 (.cons p5 (.cons p216122713 .nil))) (by decide +kernel)
private theorem row23243 : Covered 23243 23244 :=
  one (certified_pair (j:=23243) (d:=39) p8644908443 p8644908521 (by decide +kernel))
private theorem p9883 : Nat.Prime 9883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2668411 : Nat.Prime 2668411 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (9883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9883 .nil)))) (by decide +kernel)
private theorem p1440941941 : Nat.Prime 1440941941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (2668411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2668411 .nil)))) (by decide +kernel)
private theorem p8645651647 : Nat.Prime 8645651647 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (1440941941, 1)]) (.cons p2 (.cons p3 (.cons p1440941941 .nil))) (by decide +kernel)
private theorem p722639 : Nat.Prime 722639 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (71, 1), (727, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p727 .nil)))) (by decide +kernel)
private theorem p8645652997 : Nat.Prime 8645652997 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (997, 1), (722639, 1)]) (.cons p2 (.cons p3 (.cons p997 (.cons p722639 .nil)))) (by decide +kernel)
private theorem row23244 : Covered 23244 23245 :=
  one (certified_pair (j:=23244) (d:=675) p8645651647 p8645652997 (by decide +kernel))
private theorem p4663 : Nat.Prime 4663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p115891 : Nat.Prime 115891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3863 .nil)))) (by decide +kernel)
private theorem p8646395729 : Nat.Prime 8646395729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (4663, 1), (115891, 1)]) (.cons p2 (.cons p4663 (.cons p115891 .nil))) (by decide +kernel)
private theorem p6037 : Nat.Prime 6037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p4973 : Nat.Prime 4973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p179029 : Nat.Prime 179029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4973, 1)]) (.cons p2 (.cons p3 (.cons p4973 .nil))) (by decide +kernel)
private theorem p716117 : Nat.Prime 716117 :=
  certified_prime (a:=2) (f:=[(2, 2), (179029, 1)]) (.cons p2 (.cons p179029 .nil)) (by decide +kernel)
private theorem p8646396659 : Nat.Prime 8646396659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6037, 1), (716117, 1)]) (.cons p2 (.cons p6037 (.cons p716117 .nil))) (by decide +kernel)
private theorem row23245 : Covered 23245 23246 :=
  one (certified_pair (j:=23245) (d:=465) p8646395729 p8646396659 (by decide +kernel))
private theorem p1080892481 : Nat.Prime 1080892481 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (1039, 1), (3251, 1)]) (.cons p2 (.cons p5 (.cons p1039 (.cons p3251 .nil)))) (by decide +kernel)
private theorem p8647139849 : Nat.Prime 8647139849 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1080892481, 1)]) (.cons p2 (.cons p1080892481 .nil)) (by decide +kernel)
private theorem p89669 : Nat.Prime 89669 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (773, 1)]) (.cons p2 (.cons p29 (.cons p773 .nil))) (by decide +kernel)
private theorem p8647140347 : Nat.Prime 8647140347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (3709, 1), (89669, 1)]) (.cons p2 (.cons p13 (.cons p3709 (.cons p89669 .nil)))) (by decide +kernel)
private theorem row23246 : Covered 23246 23247 :=
  one (certified_pair (j:=23246) (d:=249) p8647139849 p8647140347 (by decide +kernel))
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p205901989 : Nat.Prime 205901989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (71, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p71 (.cons p3607 .nil))))) (by decide +kernel)
private theorem p8647883539 : Nat.Prime 8647883539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (205901989, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p205901989 .nil)))) (by decide +kernel)
private theorem p9008213 : Nat.Prime 9008213 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (79, 1), (983, 1)]) (.cons p2 (.cons p29 (.cons p79 (.cons p983 .nil)))) (by decide +kernel)
private theorem p180164261 : Nat.Prime 180164261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (9008213, 1)]) (.cons p2 (.cons p5 (.cons p9008213 .nil))) (by decide +kernel)
private theorem p8647884529 : Nat.Prime 8647884529 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 4), (3, 1), (180164261, 1)]) (.cons p2 (.cons p3 (.cons p180164261 .nil))) (by decide +kernel)
private theorem row23247 : Covered 23247 23248 :=
  one (certified_pair (j:=23247) (d:=495) p8647883539 p8647884529 (by decide +kernel))
private theorem p1023991 : Nat.Prime 1023991 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (29, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p8648627987 : Nat.Prime 8648627987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (103, 1), (1023991, 1)]) (.cons p2 (.cons p41 (.cons p103 (.cons p1023991 .nil)))) (by decide +kernel)
private theorem p12373 : Nat.Prime 12373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p1031 .nil))) (by decide +kernel)
private theorem p8648628017 : Nat.Prime 8648628017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (79, 2), (12373, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p12373 .nil)))) (by decide +kernel)
private theorem row23248 : Covered 23248 23249 :=
  one (certified_pair (j:=23248) (d:=15) p8648627987 p8648628017 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p8649371807 : Nat.Prime 8649371807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (997, 1), (1733, 1), (2503, 1)]) (.cons p2 (.cons p997 (.cons p1733 (.cons p2503 .nil)))) (by decide +kernel)
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p76031 : Nat.Prime 76031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7603, 1)]) (.cons p2 (.cons p5 (.cons p7603 .nil))) (by decide +kernel)
private theorem p152063 : Nat.Prime 152063 :=
  certified_prime (a:=5) (f:=[(2, 1), (76031, 1)]) (.cons p2 (.cons p76031 .nil)) (by decide +kernel)
private theorem p304127 : Nat.Prime 304127 :=
  certified_prime (a:=5) (f:=[(2, 1), (152063, 1)]) (.cons p2 (.cons p152063 .nil)) (by decide +kernel)
private theorem p27371431 : Nat.Prime 27371431 :=
  certified_prime (a:=33) (f:=[(2, 1), (3, 2), (5, 1), (304127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p304127 .nil)))) (by decide +kernel)
private theorem p8649372197 : Nat.Prime 8649372197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (79, 1), (27371431, 1)]) (.cons p2 (.cons p79 (.cons p27371431 .nil))) (by decide +kernel)
private theorem row23249 : Covered 23249 23250 :=
  one (certified_pair (j:=23249) (d:=195) p8649371807 p8649372197 (by decide +kernel))
private theorem p15991 : Nat.Prime 15991 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1055407 : Nat.Prime 1055407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (15991, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p15991 .nil)))) (by decide +kernel)
private theorem p1441685963 : Nat.Prime 1441685963 :=
  certified_prime (a:=2) (f:=[(2, 1), (683, 1), (1055407, 1)]) (.cons p2 (.cons p683 (.cons p1055407 .nil))) (by decide +kernel)
private theorem p8650115779 : Nat.Prime 8650115779 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1441685963, 1)]) (.cons p2 (.cons p3 (.cons p1441685963 .nil))) (by decide +kernel)
private theorem p8650116289 : Nat.Prime 8650116289 :=
  certified_prime_with_fuel (fuel:=34) (a:=28) (f:=[(2, 6), (3, 2), (11, 1), (29, 1), (179, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p179 (.cons p263 .nil)))))) (by decide +kernel)
private theorem row23250 : Covered 23250 23251 :=
  one (certified_pair (j:=23250) (d:=255) p8650115779 p8650116289 (by decide +kernel))
private theorem p15123881 : Nat.Prime 15123881 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (17, 1), (23, 1), (967, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p967 .nil))))) (by decide +kernel)
private theorem p8650859933 : Nat.Prime 8650859933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (15123881, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p15123881 .nil)))) (by decide +kernel)
private theorem p41479 : Nat.Prime 41479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p223 .nil)))) (by decide +kernel)
private theorem p393220921 : Nat.Prime 393220921 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (5, 1), (79, 1), (41479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p41479 .nil))))) (by decide +kernel)
private theorem p8650860263 : Nat.Prime 8650860263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (393220921, 1)]) (.cons p2 (.cons p11 (.cons p393220921 .nil))) (by decide +kernel)
private theorem row23251 : Covered 23251 23252 :=
  one (certified_pair (j:=23251) (d:=165) p8650859933 p8650860263 (by decide +kernel))
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p24509 : Nat.Prime 24509 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (557, 1)]) (.cons p2 (.cons p11 (.cons p557 .nil))) (by decide +kernel)
private theorem p343127 : Nat.Prime 343127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (24509, 1)]) (.cons p2 (.cons p7 (.cons p24509 .nil))) (by decide +kernel)
private theorem p8651604179 : Nat.Prime 8651604179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (1801, 1), (343127, 1)]) (.cons p2 (.cons p7 (.cons p1801 (.cons p343127 .nil)))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p41594251 : Nat.Prime 41594251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (31, 1), (1789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1789 .nil))))) (by decide +kernel)
private theorem p8651604209 : Nat.Prime 8651604209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (41594251, 1)]) (.cons p2 (.cons p13 (.cons p41594251 .nil))) (by decide +kernel)
private theorem row23252 : Covered 23252 23253 :=
  one (certified_pair (j:=23252) (d:=15) p8651604179 p8651604209 (by decide +kernel))
private theorem p244003 : Nat.Prime 244003 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (3697, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3697 .nil)))) (by decide +kernel)
private theorem p7320091 : Nat.Prime 7320091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (244003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p244003 .nil)))) (by decide +kernel)
private theorem p8652347563 : Nat.Prime 8652347563 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (197, 1), (7320091, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p7320091 .nil)))) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p8807 : Nat.Prime 8807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p8652349081 : Nat.Prime 8652349081 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (2729, 1), (8807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2729 (.cons p8807 .nil))))) (by decide +kernel)
private theorem row23253 : Covered 23253 23254 :=
  one (certified_pair (j:=23253) (d:=759) p8652347563 p8652349081 (by decide +kernel))
private theorem p23801 : Nat.Prime 23801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8653091561 : Nat.Prime 8653091561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (61, 1), (149, 1), (23801, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p149 (.cons p23801 .nil))))) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p19001 : Nat.Prime 19001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p8653093403 : Nat.Prime 8653093403 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (109, 1), (2089, 1), (19001, 1)]) (.cons p2 (.cons p109 (.cons p2089 (.cons p19001 .nil)))) (by decide +kernel)
private theorem row23254 : Covered 23254 23255 :=
  one (certified_pair (j:=23254) (d:=921) p8653091561 p8653093403 (by decide +kernel))
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p15259 : Nat.Prime 15259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p2543 .nil))) (by decide +kernel)
private theorem p56713 : Nat.Prime 56713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p139 .nil)))) (by decide +kernel)
private theorem p8653836671 : Nat.Prime 8653836671 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 1), (5, 1), (15259, 1), (56713, 1)]) (.cons p2 (.cons p5 (.cons p15259 (.cons p56713 .nil)))) (by decide +kernel)
private theorem p8653836677 : Nat.Prime 8653836677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (193, 2), (241, 2)]) (.cons p2 (.cons p193 (.cons p241 .nil))) (by decide +kernel)
private theorem row23255 : Covered 23255 23256 :=
  one (certified_pair (j:=23255) (d:=3) p8653836671 p8653836677 (by decide +kernel))
private theorem p17573 : Nat.Prime 17573 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (191, 1)]) (.cons p2 (.cons p23 (.cons p191 .nil))) (by decide +kernel)
private theorem p456899 : Nat.Prime 456899 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17573, 1)]) (.cons p2 (.cons p13 (.cons p17573 .nil))) (by decide +kernel)
private theorem p8654580859 : Nat.Prime 8654580859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (41, 1), (456899, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p41 (.cons p456899 .nil)))))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8654580937 : Nat.Prime 8654580937 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (61, 1), (829, 1), (2377, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p829 (.cons p2377 .nil))))) (by decide +kernel)
private theorem row23256 : Covered 23256 23257 :=
  one (certified_pair (j:=23256) (d:=39) p8654580859 p8654580937 (by decide +kernel))
private theorem p7873 : Nat.Prime 7873 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p15269 : Nat.Prime 15269 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (347, 1)]) (.cons p2 (.cons p11 (.cons p347 .nil))) (by decide +kernel)
private theorem p2163831067 : Nat.Prime 2163831067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7873, 1), (15269, 1)]) (.cons p2 (.cons p3 (.cons p7873 (.cons p15269 .nil)))) (by decide +kernel)
private theorem p8655324269 : Nat.Prime 8655324269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2163831067, 1)]) (.cons p2 (.cons p2163831067 .nil)) (by decide +kernel)
private theorem p7188809 : Nat.Prime 7188809 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (151, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p151 (.cons p541 .nil)))) (by decide +kernel)
private theorem p4327663019 : Nat.Prime 4327663019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (7188809, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p7188809 .nil)))) (by decide +kernel)
private theorem p8655326039 : Nat.Prime 8655326039 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (4327663019, 1)]) (.cons p2 (.cons p4327663019 .nil)) (by decide +kernel)
private theorem row23257 : Covered 23257 23258 :=
  one (certified_pair (j:=23257) (d:=885) p8655324269 p8655326039 (by decide +kernel))
private theorem p77286331 : Nat.Prime 77286331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 2), (47, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p8656069073 : Nat.Prime 8656069073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (77286331, 1)]) (.cons p2 (.cons p7 (.cons p77286331 .nil))) (by decide +kernel)
private theorem p6815803 : Nat.Prime 6815803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (97, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p239 .nil))))) (by decide +kernel)
private theorem p8656069811 : Nat.Prime 8656069811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (6815803, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p6815803 .nil)))) (by decide +kernel)
private theorem row23258 : Covered 23258 23259 :=
  one (certified_pair (j:=23258) (d:=369) p8656069073 p8656069811 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p17159 : Nat.Prime 17159 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (373, 1)]) (.cons p2 (.cons p23 (.cons p373 .nil))) (by decide +kernel)
private theorem p34319 : Nat.Prime 34319 :=
  certified_prime (a:=19) (f:=[(2, 1), (17159, 1)]) (.cons p2 (.cons p17159 .nil)) (by decide +kernel)
private theorem p68639 : Nat.Prime 68639 :=
  certified_prime (a:=7) (f:=[(2, 1), (34319, 1)]) (.cons p2 (.cons p34319 .nil)) (by decide +kernel)
private theorem p137279 : Nat.Prime 137279 :=
  certified_prime (a:=7) (f:=[(2, 1), (68639, 1)]) (.cons p2 (.cons p68639 .nil)) (by decide +kernel)
private theorem p8656813741 : Nat.Prime 8656813741 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (1051, 1), (137279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1051 (.cons p137279 .nil))))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p8656813783 : Nat.Prime 8656813783 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (4211, 1), (6011, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4211 (.cons p6011 .nil))))) (by decide +kernel)
private theorem row23259 : Covered 23259 23260 :=
  one (certified_pair (j:=23259) (d:=21) p8656813741 p8656813783 (by decide +kernel))
private theorem p113915233 : Nat.Prime 113915233 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (17, 1), (53, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 (.cons p439 .nil))))) (by decide +kernel)
private theorem p8657557709 : Nat.Prime 8657557709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (113915233, 1)]) (.cons p2 (.cons p19 (.cons p113915233 .nil))) (by decide +kernel)
private theorem p980027 : Nat.Prime 980027 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1), (277, 1)]) (.cons p2 (.cons p29 (.cons p61 (.cons p277 .nil)))) (by decide +kernel)
private theorem p8657558519 : Nat.Prime 8657558519 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (7, 1), (631, 1), (980027, 1)]) (.cons p2 (.cons p7 (.cons p631 (.cons p980027 .nil)))) (by decide +kernel)
private theorem row23260 : Covered 23260 23261 :=
  one (certified_pair (j:=23260) (d:=405) p8657557709 p8657558519 (by decide +kernel))
private theorem p26029 : Nat.Prime 26029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p572639 : Nat.Prime 572639 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (26029, 1)]) (.cons p2 (.cons p11 (.cons p26029 .nil))) (by decide +kernel)
private theorem p51537511 : Nat.Prime 51537511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (572639, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p572639 .nil)))) (by decide +kernel)
private theorem p309225067 : Nat.Prime 309225067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (51537511, 1)]) (.cons p2 (.cons p3 (.cons p51537511 .nil))) (by decide +kernel)
private theorem p8658301877 : Nat.Prime 8658301877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (309225067, 1)]) (.cons p2 (.cons p7 (.cons p309225067 .nil))) (by decide +kernel)
private theorem p13879 : Nat.Prime 13879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p8658303119 : Nat.Prime 8658303119 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (271, 1), (1151, 1), (13879, 1)]) (.cons p2 (.cons p271 (.cons p1151 (.cons p13879 .nil)))) (by decide +kernel)
private theorem row23261 : Covered 23261 23262 :=
  one (certified_pair (j:=23261) (d:=621) p8658301877 p8658303119 (by decide +kernel))
private theorem p15349 : Nat.Prime 15349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p1279 .nil))) (by decide +kernel)
private theorem p8659046257 : Nat.Prime 8659046257 :=
  certified_prime_with_fuel (fuel:=34) (a:=37) (f:=[(2, 4), (3, 1), (7, 1), (23, 1), (73, 1), (15349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p73 (.cons p15349 .nil)))))) (by decide +kernel)
private theorem p8659047571 : Nat.Prime 8659047571 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (73, 1), (1873, 1), (2111, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p1873 (.cons p2111 .nil)))))) (by decide +kernel)
private theorem row23262 : Covered 23262 23263 :=
  one (certified_pair (j:=23262) (d:=657) p8659046257 p8659047571 (by decide +kernel))
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p541236931 : Nat.Prime 541236931 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (179, 1), (7753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p179 (.cons p7753 .nil)))))) (by decide +kernel)
private theorem p8659790897 : Nat.Prime 8659790897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (541236931, 1)]) (.cons p2 (.cons p541236931 .nil)) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p409369 : Nat.Prime 409369 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (37, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p461 .nil)))) (by decide +kernel)
private theorem p8659791827 : Nat.Prime 8659791827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (1511, 1), (409369, 1)]) (.cons p2 (.cons p7 (.cons p1511 (.cons p409369 .nil)))) (by decide +kernel)
private theorem row23263 : Covered 23263 23264 :=
  one (certified_pair (j:=23263) (d:=465) p8659790897 p8659791827 (by decide +kernel))
private theorem p4396211 : Nat.Prime 4396211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (4831, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p4831 .nil))))) (by decide +kernel)
private theorem p8660535671 : Nat.Prime 8660535671 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (197, 1), (4396211, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p4396211 .nil)))) (by decide +kernel)
private theorem p59467 : Nat.Prime 59467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p8660536013 : Nat.Prime 8660536013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (1583, 1), (59467, 1)]) (.cons p2 (.cons p23 (.cons p1583 (.cons p59467 .nil)))) (by decide +kernel)
private theorem row23264 : Covered 23264 23265 :=
  one (certified_pair (j:=23264) (d:=171) p8660535671 p8660536013 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p106417 : Nat.Prime 106417 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (739, 1)]) (.cons p2 (.cons p3 (.cons p739 .nil))) (by decide +kernel)
private theorem p8661279631 : Nat.Prime 8661279631 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2713, 1), (106417, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2713 (.cons p106417 .nil))))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p47147 : Nat.Prime 47147 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2143, 1)]) (.cons p2 (.cons p11 (.cons p2143 .nil))) (by decide +kernel)
private theorem p8661281077 : Nat.Prime 8661281077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 8), (7, 1), (47147, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47147 .nil)))) (by decide +kernel)
private theorem row23265 : Covered 23265 23266 :=
  one (certified_pair (j:=23265) (d:=723) p8661279631 p8661281077 (by decide +kernel))
private theorem p8662024577 : Nat.Prime 8662024577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (43, 1), (541, 1), (2909, 1)]) (.cons p2 (.cons p43 (.cons p541 (.cons p2909 .nil)))) (by decide +kernel)
private theorem p191969 : Nat.Prime 191969 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (857, 1)]) (.cons p2 (.cons p7 (.cons p857 .nil))) (by decide +kernel)
private theorem p8662025219 : Nat.Prime 8662025219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (293, 1), (191969, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p293 (.cons p191969 .nil))))) (by decide +kernel)
private theorem row23266 : Covered 23266 23267 :=
  one (certified_pair (j:=23266) (d:=321) p8662024577 p8662025219 (by decide +kernel))
private theorem p169327 : Nat.Prime 169327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p409 .nil)))) (by decide +kernel)
private theorem p8662769321 : Nat.Prime 8662769321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (1279, 1), (169327, 1)]) (.cons p2 (.cons p5 (.cons p1279 (.cons p169327 .nil)))) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p8662769627 : Nat.Prime 8662769627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (4019, 1), (5309, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p4019 (.cons p5309 .nil))))) (by decide +kernel)
private theorem row23267 : Covered 23267 23268 :=
  one (certified_pair (j:=23267) (d:=153) p8662769321 p8662769627 (by decide +kernel))
private theorem p28901 : Nat.Prime 28901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 2)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p57803 : Nat.Prime 57803 :=
  certified_prime (a:=2) (f:=[(2, 1), (28901, 1)]) (.cons p2 (.cons p28901 .nil)) (by decide +kernel)
private theorem p8663513641 : Nat.Prime 8663513641 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (1249, 1), (57803, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1249 (.cons p57803 .nil))))) (by decide +kernel)
private theorem p110849 : Nat.Prime 110849 :=
  certified_prime (a:=3) (f:=[(2, 8), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p111070699 : Nat.Prime 111070699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (167, 1), (110849, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p110849 .nil)))) (by decide +kernel)
private theorem p8663514523 : Nat.Prime 8663514523 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (111070699, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p111070699 .nil)))) (by decide +kernel)
private theorem row23268 : Covered 23268 23269 :=
  one (certified_pair (j:=23268) (d:=441) p8663513641 p8663514523 (by decide +kernel))
private theorem p23761 : Nat.Prime 23761 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p8664258563 : Nat.Prime 8664258563 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (7927, 1), (23761, 1)]) (.cons p2 (.cons p23 (.cons p7927 (.cons p23761 .nil)))) (by decide +kernel)
private theorem p14341 : Nat.Prime 14341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 .nil)))) (by decide +kernel)
private theorem p27075809 : Nat.Prime 27075809 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1), (14341, 1)]) (.cons p2 (.cons p59 (.cons p14341 .nil))) (by decide +kernel)
private theorem p8664258881 : Nat.Prime 8664258881 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (27075809, 1)]) (.cons p2 (.cons p5 (.cons p27075809 .nil))) (by decide +kernel)
private theorem row23269 : Covered 23269 23270 :=
  one (certified_pair (j:=23269) (d:=159) p8664258563 p8664258881 (by decide +kernel))
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p27851 : Nat.Prime 27851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (557, 1)]) (.cons p2 (.cons p5 (.cons p557 .nil))) (by decide +kernel)
private theorem p8665003121 : Nat.Prime 8665003121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (3889, 1), (27851, 1)]) (.cons p2 (.cons p5 (.cons p3889 (.cons p27851 .nil)))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p88093 : Nat.Prime 88093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2447, 1)]) (.cons p2 (.cons p3 (.cons p2447 .nil))) (by decide +kernel)
private theorem p8665003667 : Nat.Prime 8665003667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (263, 1), (88093, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p263 (.cons p88093 .nil))))) (by decide +kernel)
private theorem row23270 : Covered 23270 23271 :=
  one (certified_pair (j:=23270) (d:=273) p8665003121 p8665003667 (by decide +kernel))
private theorem p1025047 : Nat.Prime 1025047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (31, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p167 .nil))))) (by decide +kernel)
private theorem p8665747339 : Nat.Prime 8665747339 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (1409, 1), (1025047, 1)]) (.cons p2 (.cons p3 (.cons p1409 (.cons p1025047 .nil)))) (by decide +kernel)
private theorem p52951 : Nat.Prime 52951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p353 .nil)))) (by decide +kernel)
private theorem p8665748857 : Nat.Prime 8665748857 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (2273, 1), (52951, 1)]) (.cons p2 (.cons p3 (.cons p2273 (.cons p52951 .nil)))) (by decide +kernel)
private theorem row23271 : Covered 23271 23272 :=
  one (certified_pair (j:=23271) (d:=759) p8665747339 p8665748857 (by decide +kernel))
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p41227 : Nat.Prime 41227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6871, 1)]) (.cons p2 (.cons p3 (.cons p6871 .nil))) (by decide +kernel)
private theorem p52553 : Nat.Prime 52553 :=
  certified_prime (a:=3) (f:=[(2, 3), (6569, 1)]) (.cons p2 (.cons p6569 .nil)) (by decide +kernel)
private theorem p105107 : Nat.Prime 105107 :=
  certified_prime (a:=2) (f:=[(2, 1), (52553, 1)]) (.cons p2 (.cons p52553 .nil)) (by decide +kernel)
private theorem p8666492579 : Nat.Prime 8666492579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41227, 1), (105107, 1)]) (.cons p2 (.cons p41227 (.cons p105107 .nil))) (by decide +kernel)
private theorem p7757 : Nat.Prime 7757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p277 .nil))) (by decide +kernel)
private theorem p24620719 : Nat.Prime 24620719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 2), (7757, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p7757 .nil)))) (by decide +kernel)
private theorem p8666493089 : Nat.Prime 8666493089 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (24620719, 1)]) (.cons p2 (.cons p11 (.cons p24620719 .nil))) (by decide +kernel)
private theorem row23272 : Covered 23272 23273 :=
  one (certified_pair (j:=23272) (d:=255) p8666492579 p8666493089 (by decide +kernel))
private theorem p212297 : Nat.Prime 212297 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (223, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p223 .nil)))) (by decide +kernel)
private theorem p8667237323 : Nat.Prime 8667237323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (137, 1), (149, 1), (212297, 1)]) (.cons p2 (.cons p137 (.cons p149 (.cons p212297 .nil)))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p47843 : Nat.Prime 47843 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1259, 1)]) (.cons p2 (.cons p19 (.cons p1259 .nil))) (by decide +kernel)
private theorem p8667237881 : Nat.Prime 8667237881 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (647, 1), (47843, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p647 (.cons p47843 .nil))))) (by decide +kernel)
private theorem row23273 : Covered 23273 23274 :=
  one (certified_pair (j:=23273) (d:=279) p8667237323 p8667237881 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p146221 : Nat.Prime 146221 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (2437, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2437 .nil)))) (by decide +kernel)
private theorem p7603493 : Nat.Prime 7603493 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (146221, 1)]) (.cons p2 (.cons p13 (.cons p146221 .nil))) (by decide +kernel)
private theorem p8667982021 : Nat.Prime 8667982021 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (7603493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p7603493 .nil))))) (by decide +kernel)
private theorem p16605331 : Nat.Prime 16605331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (107, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p107 (.cons p739 .nil)))))) (by decide +kernel)
private theorem p8667982783 : Nat.Prime 8667982783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (29, 1), (16605331, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p16605331 .nil)))) (by decide +kernel)
private theorem row23274 : Covered 23274 23275 :=
  one (certified_pair (j:=23274) (d:=381) p8667982021 p8667982783 (by decide +kernel))
private theorem p8668726769 : Nat.Prime 8668726769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (17, 1), (491, 1), (4993, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p491 (.cons p4993 .nil))))) (by decide +kernel)
private theorem p13544887 : Nat.Prime 13544887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (37, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p97 .nil))))) (by decide +kernel)
private theorem p541795481 : Nat.Prime 541795481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13544887, 1)]) (.cons p2 (.cons p5 (.cons p13544887 .nil))) (by decide +kernel)
private theorem p4334363849 : Nat.Prime 4334363849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (541795481, 1)]) (.cons p2 (.cons p541795481 .nil)) (by decide +kernel)
private theorem p8668727699 : Nat.Prime 8668727699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4334363849, 1)]) (.cons p2 (.cons p4334363849 .nil)) (by decide +kernel)
private theorem row23275 : Covered 23275 23276 :=
  one (certified_pair (j:=23275) (d:=465) p8668726769 p8668727699 (by decide +kernel))
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p10650457 : Nat.Prime 10650457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (53, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p2791 .nil)))) (by decide +kernel)
private theorem p8669471999 : Nat.Prime 8669471999 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (37, 1), (10650457, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p10650457 .nil)))) (by decide +kernel)
private theorem p8741 : Nat.Prime 8741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p17483 : Nat.Prime 17483 :=
  certified_prime (a:=2) (f:=[(2, 1), (8741, 1)]) (.cons p2 (.cons p8741 .nil)) (by decide +kernel)
private theorem p4021091 : Nat.Prime 4021091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (17483, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p17483 .nil)))) (by decide +kernel)
private theorem p8669472197 : Nat.Prime 8669472197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (4021091, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p4021091 .nil)))) (by decide +kernel)
private theorem row23276 : Covered 23276 23277 :=
  one (certified_pair (j:=23276) (d:=99) p8669471999 p8669472197 (by decide +kernel))
private theorem p3515903 : Nat.Prime 3515903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (29, 1), (4663, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p4663 .nil)))) (by decide +kernel)
private theorem p8670216799 : Nat.Prime 8670216799 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (137, 1), (3515903, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p3515903 .nil)))) (by decide +kernel)
private theorem p11844559 : Nat.Prime 11844559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (163, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p163 (.cons p367 .nil))))) (by decide +kernel)
private theorem p8670217189 : Nat.Prime 8670217189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (11844559, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p11844559 .nil)))) (by decide +kernel)
private theorem row23277 : Covered 23277 23278 :=
  one (certified_pair (j:=23277) (d:=195) p8670216799 p8670217189 (by decide +kernel))
private theorem p19813 : Nat.Prime 19813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p20645147 : Nat.Prime 20645147 :=
  certified_prime (a:=2) (f:=[(2, 1), (521, 1), (19813, 1)]) (.cons p2 (.cons p521 (.cons p19813 .nil))) (by decide +kernel)
private theorem p123870883 : Nat.Prime 123870883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (20645147, 1)]) (.cons p2 (.cons p3 (.cons p20645147 .nil))) (by decide +kernel)
private theorem p8670961811 : Nat.Prime 8670961811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (123870883, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p123870883 .nil)))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p8670962033 : Nat.Prime 8670962033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (307, 1), (1039, 1), (1699, 1)]) (.cons p2 (.cons p307 (.cons p1039 (.cons p1699 .nil)))) (by decide +kernel)
private theorem row23278 : Covered 23278 23279 :=
  one (certified_pair (j:=23278) (d:=111) p8670961811 p8670962033 (by decide +kernel))
private theorem p216792671 : Nat.Prime 216792671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (43, 1), (47, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 (.cons p47 (.cons p631 .nil)))))) (by decide +kernel)
private theorem p433585343 : Nat.Prime 433585343 :=
  certified_prime (a:=5) (f:=[(2, 1), (216792671, 1)]) (.cons p2 (.cons p216792671 .nil)) (by decide +kernel)
private theorem p8671706861 : Nat.Prime 8671706861 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (433585343, 1)]) (.cons p2 (.cons p5 (.cons p433585343 .nil))) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p97459 : Nat.Prime 97459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p439 .nil)))) (by decide +kernel)
private theorem p8671706903 : Nat.Prime 8671706903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (2617, 1), (97459, 1)]) (.cons p2 (.cons p17 (.cons p2617 (.cons p97459 .nil)))) (by decide +kernel)
private theorem row23279 : Covered 23279 23280 :=
  one (certified_pair (j:=23279) (d:=21) p8671706861 p8671706903 (by decide +kernel))
private theorem p289081729 : Nat.Prime 289081729 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (13, 1), (97, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97 (.cons p199 .nil))))) (by decide +kernel)
private theorem p8672451871 : Nat.Prime 8672451871 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (289081729, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p289081729 .nil)))) (by decide +kernel)
private theorem p8672451877 : Nat.Prime 8672451877 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 2), (11, 2), (17, 2), (83, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p83 .nil))))) (by decide +kernel)
private theorem row23280 : Covered 23280 23281 :=
  one (certified_pair (j:=23280) (d:=3) p8672451871 p8672451877 (by decide +kernel))
private theorem p24697 : Nat.Prime 24697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2321519 : Nat.Prime 2321519 :=
  certified_prime (a:=7) (f:=[(2, 1), (47, 1), (24697, 1)]) (.cons p2 (.cons p47 (.cons p24697 .nil))) (by decide +kernel)
private theorem p4643039 : Nat.Prime 4643039 :=
  certified_prime (a:=7) (f:=[(2, 1), (2321519, 1)]) (.cons p2 (.cons p2321519 .nil)) (by decide +kernel)
private theorem p8673196853 : Nat.Prime 8673196853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (467, 1), (4643039, 1)]) (.cons p2 (.cons p467 (.cons p4643039 .nil))) (by decide +kernel)
private theorem p1245791 : Nat.Prime 1245791 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (37, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p8673196943 : Nat.Prime 8673196943 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 2), (1245791, 1)]) (.cons p2 (.cons p59 (.cons p1245791 .nil))) (by decide +kernel)
private theorem row23281 : Covered 23281 23282 :=
  one (certified_pair (j:=23281) (d:=45) p8673196853 p8673196943 (by decide +kernel))
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p124297 : Nat.Prime 124297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (5179, 1)]) (.cons p2 (.cons p3 (.cons p5179 .nil))) (by decide +kernel)
private theorem p8673941849 : Nat.Prime 8673941849 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (61, 1), (124297, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p61 (.cons p124297 .nil))))) (by decide +kernel)
private theorem p6571 : Nat.Prime 6571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p735953 : Nat.Prime 735953 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (6571, 1)]) (.cons p2 (.cons p7 (.cons p6571 .nil))) (by decide +kernel)
private theorem p8673942059 : Nat.Prime 8673942059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (71, 1), (83, 1), (735953, 1)]) (.cons p2 (.cons p71 (.cons p83 (.cons p735953 .nil)))) (by decide +kernel)
private theorem row23282 : Covered 23282 23283 :=
  one (certified_pair (j:=23282) (d:=105) p8673941849 p8673942059 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p79613 : Nat.Prime 79613 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1531, 1)]) (.cons p2 (.cons p13 (.cons p1531 .nil))) (by decide +kernel)
private theorem p159227 : Nat.Prime 159227 :=
  certified_prime (a:=2) (f:=[(2, 1), (79613, 1)]) (.cons p2 (.cons p79613 .nil)) (by decide +kernel)
private theorem p8674686961 : Nat.Prime 8674686961 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (227, 1), (159227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 (.cons p159227 .nil))))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1174477 : Nat.Prime 1174477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (97, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p8674687123 : Nat.Prime 8674687123 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (1231, 1), (1174477, 1)]) (.cons p2 (.cons p3 (.cons p1231 (.cons p1174477 .nil)))) (by decide +kernel)
private theorem row23283 : Covered 23283 23284 :=
  one (certified_pair (j:=23283) (d:=81) p8674686961 p8674687123 (by decide +kernel))
private theorem p25673 : Nat.Prime 25673 :=
  certified_prime (a:=3) (f:=[(2, 3), (3209, 1)]) (.cons p2 (.cons p3209 .nil)) (by decide +kernel)
private theorem p770191 : Nat.Prime 770191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (25673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p25673 .nil)))) (by decide +kernel)
private theorem p16944203 : Nat.Prime 16944203 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (770191, 1)]) (.cons p2 (.cons p11 (.cons p770191 .nil))) (by decide +kernel)
private theorem p8675431937 : Nat.Prime 8675431937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 9), (16944203, 1)]) (.cons p2 (.cons p16944203 .nil)) (by decide +kernel)
private theorem p46091 : Nat.Prime 46091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p419 .nil)))) (by decide +kernel)
private theorem p4337716193 : Nat.Prime 4337716193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (17, 1), (173, 1), (46091, 1)]) (.cons p2 (.cons p17 (.cons p173 (.cons p46091 .nil)))) (by decide +kernel)
private theorem p8675432387 : Nat.Prime 8675432387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4337716193, 1)]) (.cons p2 (.cons p4337716193 .nil)) (by decide +kernel)
private theorem row23284 : Covered 23284 23285 :=
  one (certified_pair (j:=23284) (d:=225) p8675431937 p8675432387 (by decide +kernel))
private theorem p7643 : Nat.Prime 7643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3821, 1)]) (.cons p2 (.cons p3821 .nil)) (by decide +kernel)
private theorem p321007 : Nat.Prime 321007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (7643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7643 .nil)))) (by decide +kernel)
private theorem p8676177197 : Nat.Prime 8676177197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (233, 1), (321007, 1)]) (.cons p2 (.cons p29 (.cons p233 (.cons p321007 .nil)))) (by decide +kernel)
private theorem p22171 : Nat.Prime 22171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p739 .nil)))) (by decide +kernel)
private theorem p39133 : Nat.Prime 39133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (1087, 1)]) (.cons p2 (.cons p3 (.cons p1087 .nil))) (by decide +kernel)
private theorem p8676177431 : Nat.Prime 8676177431 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 1), (5, 1), (22171, 1), (39133, 1)]) (.cons p2 (.cons p5 (.cons p22171 (.cons p39133 .nil)))) (by decide +kernel)
private theorem row23285 : Covered 23285 23286 :=
  one (certified_pair (j:=23285) (d:=117) p8676177197 p8676177431 (by decide +kernel))
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p160683749 : Nat.Prime 160683749 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (311, 1), (3491, 1)]) (.cons p2 (.cons p37 (.cons p311 (.cons p3491 .nil)))) (by decide +kernel)
private theorem p8676922447 : Nat.Prime 8676922447 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (160683749, 1)]) (.cons p2 (.cons p3 (.cons p160683749 .nil))) (by decide +kernel)
private theorem p61231 : Nat.Prime 61231 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p157 .nil))))) (by decide +kernel)
private theorem p8676922549 : Nat.Prime 8676922549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (241, 1), (61231, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 (.cons p61231 .nil))))) (by decide +kernel)
private theorem row23286 : Covered 23286 23287 :=
  one (certified_pair (j:=23286) (d:=51) p8676922447 p8676922549 (by decide +kernel))
private theorem p3711577 : Nat.Prime 3711577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (17, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p827 .nil))))) (by decide +kernel)
private theorem p8677667027 : Nat.Prime 8677667027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (167, 1), (3711577, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p3711577 .nil)))) (by decide +kernel)
private theorem p10267 : Nat.Prime 10267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p8677668401 : Nat.Prime 8677668401 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 2), (2113, 1), (10267, 1)]) (.cons p2 (.cons p5 (.cons p2113 (.cons p10267 .nil)))) (by decide +kernel)
private theorem row23287 : Covered 23287 23288 :=
  one (certified_pair (j:=23287) (d:=687) p8677667027 p8677668401 (by decide +kernel))
private theorem p14173 : Nat.Prime 14173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p1181 .nil))) (by decide +kernel)
private theorem p10091177 : Nat.Prime 10091177 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (14173, 1)]) (.cons p2 (.cons p89 (.cons p14173 .nil))) (by decide +kernel)
private theorem p8678412221 : Nat.Prime 8678412221 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (43, 1), (10091177, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p10091177 .nil)))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p7846667 : Nat.Prime 7846667 :=
  certified_prime (a:=2) (f:=[(2, 1), (1303, 1), (3011, 1)]) (.cons p2 (.cons p1303 (.cons p3011 .nil))) (by decide +kernel)
private theorem p8678413703 : Nat.Prime 8678413703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (79, 1), (7846667, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p7846667 .nil)))) (by decide +kernel)
private theorem row23288 : Covered 23288 23289 :=
  one (certified_pair (j:=23288) (d:=741) p8678412221 p8678413703 (by decide +kernel))
private theorem p20521 : Nat.Prime 20521 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1436471 : Nat.Prime 1436471 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (20521, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p20521 .nil)))) (by decide +kernel)
private theorem p8679157783 : Nat.Prime 8679157783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (53, 1), (1436471, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 (.cons p1436471 .nil))))) (by decide +kernel)
private theorem p672803 : Nat.Prime 672803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p113 (.cons p229 .nil)))) (by decide +kernel)
private theorem p8679158701 : Nat.Prime 8679158701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (43, 1), (672803, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p672803 .nil))))) (by decide +kernel)
private theorem row23289 : Covered 23289 23290 :=
  one (certified_pair (j:=23289) (d:=459) p8679157783 p8679158701 (by decide +kernel))
private theorem p8679903257 : Nat.Prime 8679903257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (61, 1), (157, 1), (193, 1), (587, 1)]) (.cons p2 (.cons p61 (.cons p157 (.cons p193 (.cons p587 .nil))))) (by decide +kernel)
private theorem p173598077 : Nat.Prime 173598077 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (317, 1), (1733, 1)]) (.cons p2 (.cons p79 (.cons p317 (.cons p1733 .nil)))) (by decide +kernel)
private theorem p8679903851 : Nat.Prime 8679903851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (173598077, 1)]) (.cons p2 (.cons p5 (.cons p173598077 .nil))) (by decide +kernel)
private theorem row23290 : Covered 23290 23291 :=
  one (certified_pair (j:=23290) (d:=297) p8679903257 p8679903851 (by decide +kernel))
private theorem p18236657 : Nat.Prime 18236657 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (239, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p239 (.cons p251 .nil)))) (by decide +kernel)
private theorem p8680648733 : Nat.Prime 8680648733 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (7, 1), (17, 1), (18236657, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p18236657 .nil)))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p434032453 : Nat.Prime 434032453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (383, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 (.cons p1499 .nil))))) (by decide +kernel)
private theorem p4340324531 : Nat.Prime 4340324531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (434032453, 1)]) (.cons p2 (.cons p5 (.cons p434032453 .nil))) (by decide +kernel)
private theorem p8680649063 : Nat.Prime 8680649063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4340324531, 1)]) (.cons p2 (.cons p4340324531 .nil)) (by decide +kernel)
private theorem row23291 : Covered 23291 23292 :=
  one (certified_pair (j:=23291) (d:=165) p8680648733 p8680649063 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p22307 : Nat.Prime 22307 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (587, 1)]) (.cons p2 (.cons p19 (.cons p587 .nil))) (by decide +kernel)
private theorem p8681393647 : Nat.Prime 8681393647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (7207, 1), (22307, 1)]) (.cons p2 (.cons p3 (.cons p7207 (.cons p22307 .nil)))) (by decide +kernel)
private theorem p145417 : Nat.Prime 145417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p83 .nil)))) (by decide +kernel)
private theorem p8681394901 : Nat.Prime 8681394901 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 2), (3, 1), (5, 2), (199, 1), (145417, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 (.cons p145417 .nil))))) (by decide +kernel)
private theorem row23292 : Covered 23292 23293 :=
  one (certified_pair (j:=23292) (d:=627) p8681393647 p8681394901 (by decide +kernel))
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p490849 : Nat.Prime 490849 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5113, 1)]) (.cons p2 (.cons p3 (.cons p5113 .nil))) (by decide +kernel)
private theorem p5890189 : Nat.Prime 5890189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (490849, 1)]) (.cons p2 (.cons p3 (.cons p490849 .nil))) (by decide +kernel)
private theorem p8682138587 : Nat.Prime 8682138587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (67, 1), (5890189, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p5890189 .nil)))) (by decide +kernel)
private theorem p293633 : Nat.Prime 293633 :=
  certified_prime (a:=5) (f:=[(2, 8), (31, 1), (37, 1)]) (.cons p2 (.cons p31 (.cons p37 .nil))) (by decide +kernel)
private theorem p38759557 : Nat.Prime 38759557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (293633, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p293633 .nil)))) (by decide +kernel)
private theorem p1085267597 : Nat.Prime 1085267597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (38759557, 1)]) (.cons p2 (.cons p7 (.cons p38759557 .nil))) (by decide +kernel)
private theorem p8682140777 : Nat.Prime 8682140777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1085267597, 1)]) (.cons p2 (.cons p1085267597 .nil)) (by decide +kernel)
private theorem row23293 : Covered 23293 23294 :=
  one (certified_pair (j:=23293) (d:=1095) p8682138587 p8682140777 (by decide +kernel))
private theorem p15131 : Nat.Prime 15131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p90787 : Nat.Prime 90787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (15131, 1)]) (.cons p2 (.cons p3 (.cons p15131 .nil))) (by decide +kernel)
private theorem p544723 : Nat.Prime 544723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (90787, 1)]) (.cons p2 (.cons p3 (.cons p90787 .nil))) (by decide +kernel)
private theorem p8682884621 : Nat.Prime 8682884621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (797, 1), (544723, 1)]) (.cons p2 (.cons p5 (.cons p797 (.cons p544723 .nil)))) (by decide +kernel)
private theorem p282407 : Nat.Prime 282407 :=
  certified_prime (a:=5) (f:=[(2, 1), (337, 1), (419, 1)]) (.cons p2 (.cons p337 (.cons p419 .nil))) (by decide +kernel)
private theorem p8682885623 : Nat.Prime 8682885623 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (15373, 1), (282407, 1)]) (.cons p2 (.cons p15373 (.cons p282407 .nil))) (by decide +kernel)
private theorem row23294 : Covered 23294 23295 :=
  one (certified_pair (j:=23294) (d:=501) p8682884621 p8682885623 (by decide +kernel))
private theorem p14329423 : Nat.Prime 14329423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (97, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p97 (.cons p283 .nil))))) (by decide +kernel)
private theorem p8683630339 : Nat.Prime 8683630339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (14329423, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p14329423 .nil)))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p3768937 : Nat.Prime 3768937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (2963, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p2963 .nil)))) (by decide +kernel)
private theorem p8683630849 : Nat.Prime 8683630849 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 8), (3, 2), (3768937, 1)]) (.cons p2 (.cons p3 (.cons p3768937 .nil))) (by decide +kernel)
private theorem row23295 : Covered 23295 23296 :=
  one (certified_pair (j:=23295) (d:=255) p8683630339 p8683630849 (by decide +kernel))
private theorem p7759 : Nat.Prime 7759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p1381103 : Nat.Prime 1381103 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (7759, 1)]) (.cons p2 (.cons p89 (.cons p7759 .nil))) (by decide +kernel)
private theorem p2171093917 : Nat.Prime 2171093917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (131, 1), (1381103, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p1381103 .nil)))) (by decide +kernel)
private theorem p8684375669 : Nat.Prime 8684375669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2171093917, 1)]) (.cons p2 (.cons p2171093917 .nil)) (by decide +kernel)
private theorem p8684376527 : Nat.Prime 8684376527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 3), (17, 1), (73, 1), (101, 2)]) (.cons p2 (.cons p7 (.cons p17 (.cons p73 (.cons p101 .nil))))) (by decide +kernel)
private theorem row23296 : Covered 23296 23297 :=
  one (certified_pair (j:=23296) (d:=429) p8684375669 p8684376527 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p8685121271 : Nat.Prime 8685121271 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (197, 1), (571, 1), (1103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p197 (.cons p571 (.cons p1103 .nil)))))) (by decide +kernel)
private theorem p119039 : Nat.Prime 119039 :=
  certified_prime (a:=7) (f:=[(2, 1), (53, 1), (1123, 1)]) (.cons p2 (.cons p53 (.cons p1123 .nil))) (by decide +kernel)
private theorem p238079 : Nat.Prime 238079 :=
  certified_prime (a:=7) (f:=[(2, 1), (119039, 1)]) (.cons p2 (.cons p119039 .nil)) (by decide +kernel)
private theorem p114277921 : Nat.Prime 114277921 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (238079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p238079 .nil)))) (by decide +kernel)
private theorem p8685121997 : Nat.Prime 8685121997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (114277921, 1)]) (.cons p2 (.cons p19 (.cons p114277921 .nil))) (by decide +kernel)
private theorem row23297 : Covered 23297 23298 :=
  one (certified_pair (j:=23297) (d:=363) p8685121271 p8685121997 (by decide +kernel))
private theorem p35393 : Nat.Prime 35393 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p1447644487 : Nat.Prime 1447644487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (401, 1), (35393, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p401 (.cons p35393 .nil))))) (by decide +kernel)
private theorem p8685866923 : Nat.Prime 8685866923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1447644487, 1)]) (.cons p2 (.cons p3 (.cons p1447644487 .nil))) (by decide +kernel)
private theorem p12289 : Nat.Prime 12289 :=
  certified_prime (a:=11) (f:=[(2, 12), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3809591 : Nat.Prime 3809591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (12289, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p12289 .nil)))) (by decide +kernel)
private theorem p8685867481 : Nat.Prime 8685867481 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (3809591, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p3809591 .nil))))) (by decide +kernel)
private theorem row23298 : Covered 23298 23299 :=
  one (certified_pair (j:=23298) (d:=279) p8685866923 p8685867481 (by decide +kernel))
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p28933 : Nat.Prime 28933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p2411 .nil))) (by decide +kernel)
private theorem p4691 : Nat.Prime 4691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p37529 : Nat.Prime 37529 :=
  certified_prime (a:=3) (f:=[(2, 3), (4691, 1)]) (.cons p2 (.cons p4691 .nil)) (by decide +kernel)
private theorem p8686612457 : Nat.Prime 8686612457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (28933, 1), (37529, 1)]) (.cons p2 (.cons p28933 (.cons p37529 .nil))) (by decide +kernel)
private theorem p12098347 : Nat.Prime 12098347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (109, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109 (.cons p1423 .nil))))) (by decide +kernel)
private theorem p8686613147 : Nat.Prime 8686613147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (359, 1), (12098347, 1)]) (.cons p2 (.cons p359 (.cons p12098347 .nil))) (by decide +kernel)
private theorem row23299 : Covered 23299 23300 :=
  one (certified_pair (j:=23299) (d:=345) p8686612457 p8686613147 (by decide +kernel))
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p8687358311 : Nat.Prime 8687358311 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (61, 1), (2887, 1), (4933, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p2887 (.cons p4933 .nil))))) (by decide +kernel)
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p410323 : Nat.Prime 410323 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (6217, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6217 .nil)))) (by decide +kernel)
private theorem p8687358557 : Nat.Prime 8687358557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (67, 1), (79, 1), (410323, 1)]) (.cons p2 (.cons p67 (.cons p79 (.cons p410323 .nil)))) (by decide +kernel)
private theorem row23300 : Covered 23300 23301 :=
  one (certified_pair (j:=23300) (d:=123) p8687358311 p8687358557 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9733 : Nat.Prime 9733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p811 .nil))) (by decide +kernel)
private theorem p8688104053 : Nat.Prime 8688104053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (1019, 1), (9733, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1019 (.cons p9733 .nil))))) (by decide +kernel)
private theorem p3120727 : Nat.Prime 3120727 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p49931633 : Nat.Prime 49931633 :=
  certified_prime (a:=3) (f:=[(2, 4), (3120727, 1)]) (.cons p2 (.cons p3120727 .nil)) (by decide +kernel)
private theorem p8688104143 : Nat.Prime 8688104143 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (29, 1), (49931633, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p49931633 .nil)))) (by decide +kernel)
private theorem row23301 : Covered 23301 23302 :=
  one (certified_pair (j:=23301) (d:=45) p8688104053 p8688104143 (by decide +kernel))
private theorem p18211 : Nat.Prime 18211 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p607 .nil)))) (by decide +kernel)
private theorem p509909 : Nat.Prime 509909 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (18211, 1)]) (.cons p2 (.cons p7 (.cons p18211 .nil))) (by decide +kernel)
private theorem p868884937 : Nat.Prime 868884937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (71, 1), (509909, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p509909 .nil)))) (by decide +kernel)
private theorem p8688849371 : Nat.Prime 8688849371 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (868884937, 1)]) (.cons p2 (.cons p5 (.cons p868884937 .nil))) (by decide +kernel)
private theorem p25253 : Nat.Prime 25253 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (107, 1)]) (.cons p2 (.cons p59 (.cons p107 .nil))) (by decide +kernel)
private theorem p8688850217 : Nat.Prime 8688850217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (41, 1), (1049, 1), (25253, 1)]) (.cons p2 (.cons p41 (.cons p1049 (.cons p25253 .nil)))) (by decide +kernel)
private theorem row23302 : Covered 23302 23303 :=
  one (certified_pair (j:=23302) (d:=423) p8688849371 p8688850217 (by decide +kernel))
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p369487 : Nat.Prime 369487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1579 .nil)))) (by decide +kernel)
private theorem p8689595267 : Nat.Prime 8689595267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (1069, 1), (369487, 1)]) (.cons p2 (.cons p11 (.cons p1069 (.cons p369487 .nil)))) (by decide +kernel)
private theorem p2951629 : Nat.Prime 2951629 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (223, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p8689595777 : Nat.Prime 8689595777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (23, 1), (2951629, 1)]) (.cons p2 (.cons p23 (.cons p2951629 .nil))) (by decide +kernel)
private theorem row23303 : Covered 23303 23304 :=
  one (certified_pair (j:=23303) (d:=255) p8689595267 p8689595777 (by decide +kernel))
private theorem p38115529 : Nat.Prime 38115529 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (11, 1), (353, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p353 (.cons p409 .nil))))) (by decide +kernel)
private theorem p8690340613 : Nat.Prime 8690340613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (38115529, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p38115529 .nil)))) (by decide +kernel)
private theorem p13411 : Nat.Prime 13411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p643729 : Nat.Prime 643729 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (13411, 1)]) (.cons p2 (.cons p3 (.cons p13411 .nil))) (by decide +kernel)
private theorem p19311871 : Nat.Prime 19311871 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (643729, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p643729 .nil)))) (by decide +kernel)
private theorem p8690341951 : Nat.Prime 8690341951 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (19311871, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19311871 .nil)))) (by decide +kernel)
private theorem row23304 : Covered 23304 23305 :=
  one (certified_pair (j:=23304) (d:=669) p8690340613 p8690341951 (by decide +kernel))
private theorem p1083947 : Nat.Prime 1083947 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (17483, 1)]) (.cons p2 (.cons p31 (.cons p17483 .nil))) (by decide +kernel)
private theorem p8691087047 : Nat.Prime 8691087047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (211, 1), (1083947, 1)]) (.cons p2 (.cons p19 (.cons p211 (.cons p1083947 .nil)))) (by decide +kernel)
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p86910871 : Nat.Prime 86910871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (809, 1), (3581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p809 (.cons p3581 .nil))))) (by decide +kernel)
private theorem p8691087101 : Nat.Prime 8691087101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (86910871, 1)]) (.cons p2 (.cons p5 (.cons p86910871 .nil))) (by decide +kernel)
private theorem row23305 : Covered 23305 23306 :=
  one (certified_pair (j:=23305) (d:=27) p8691087047 p8691087101 (by decide +kernel))
private theorem p24976531 : Nat.Prime 24976531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (97, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p2861 .nil))))) (by decide +kernel)
private theorem p149859187 : Nat.Prime 149859187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (24976531, 1)]) (.cons p2 (.cons p3 (.cons p24976531 .nil))) (by decide +kernel)
private theorem p8691832847 : Nat.Prime 8691832847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (149859187, 1)]) (.cons p2 (.cons p29 (.cons p149859187 .nil))) (by decide +kernel)
private theorem p99709 : Nat.Prime 99709 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (1187, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p8691832949 : Nat.Prime 8691832949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (31, 1), (37, 1), (99709, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p37 (.cons p99709 .nil))))) (by decide +kernel)
private theorem row23306 : Covered 23306 23307 :=
  one (certified_pair (j:=23306) (d:=51) p8691832847 p8691832949 (by decide +kernel))
private theorem p91781 : Nat.Prime 91781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p353 .nil)))) (by decide +kernel)
private theorem p8692578511 : Nat.Prime 8692578511 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (41, 1), (91781, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p41 (.cons p91781 .nil))))))) (by decide +kernel)
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p122839 : Nat.Prime 122839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p347 .nil)))) (by decide +kernel)
private theorem p8692578997 : Nat.Prime 8692578997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5897, 1), (122839, 1)]) (.cons p2 (.cons p3 (.cons p5897 (.cons p122839 .nil)))) (by decide +kernel)
private theorem row23307 : Covered 23307 23308 :=
  one (certified_pair (j:=23307) (d:=243) p8692578511 p8692578997 (by decide +kernel))
private theorem p1457633 : Nat.Prime 1457633 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (41, 1), (101, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p101 .nil)))) (by decide +kernel)
private theorem p8745799 : Nat.Prime 8745799 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (1457633, 1)]) (.cons p2 (.cons p3 (.cons p1457633 .nil))) (by decide +kernel)
private theorem p8693324207 : Nat.Prime 8693324207 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (71, 1), (8745799, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p8745799 .nil)))) (by decide +kernel)
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7681 : Nat.Prime 7681 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8693325077 : Nat.Prime 8693325077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (97, 1), (2917, 1), (7681, 1)]) (.cons p2 (.cons p97 (.cons p2917 (.cons p7681 .nil)))) (by decide +kernel)
private theorem row23308 : Covered 23308 23309 :=
  one (certified_pair (j:=23308) (d:=435) p8693324207 p8693325077 (by decide +kernel))
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p5162749 : Nat.Prime 5162749 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (211, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p2039 .nil)))) (by decide +kernel)
private theorem p8694069317 : Nat.Prime 8694069317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (421, 1), (5162749, 1)]) (.cons p2 (.cons p421 (.cons p5162749 .nil))) (by decide +kernel)
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7351 : Nat.Prime 7351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p8694071807 : Nat.Prime 8694071807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (3673, 1), (7351, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p3673 (.cons p7351 .nil))))) (by decide +kernel)
private theorem row23309 : Covered 23309 23310 :=
  one (certified_pair (j:=23309) (d:=1245) p8694069317 p8694071807 (by decide +kernel))
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p15629 : Nat.Prime 15629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3907, 1)]) (.cons p2 (.cons p3907 .nil)) (by decide +kernel)
private theorem p31259 : Nat.Prime 31259 :=
  certified_prime (a:=2) (f:=[(2, 1), (15629, 1)]) (.cons p2 (.cons p15629 .nil)) (by decide +kernel)
private theorem p8694815887 : Nat.Prime 8694815887 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (17, 1), (101, 1), (31259, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 (.cons p31259 .nil))))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p42697 : Nat.Prime 42697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p144913619 : Nat.Prime 144913619 :=
  certified_prime (a:=2) (f:=[(2, 1), (1697, 1), (42697, 1)]) (.cons p2 (.cons p1697 (.cons p42697 .nil))) (by decide +kernel)
private theorem p8694817141 : Nat.Prime 8694817141 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (144913619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p144913619 .nil)))) (by decide +kernel)
private theorem row23310 : Covered 23310 23311 :=
  one (certified_pair (j:=23310) (d:=627) p8694815887 p8694817141 (by decide +kernel))
private theorem p8695561883 : Nat.Prime 8695561883 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (179, 1), (191, 1), (491, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p179 (.cons p191 (.cons p491 .nil)))))) (by decide +kernel)
private theorem p7819751 : Nat.Prime 7819751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (31, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p8695563113 : Nat.Prime 8695563113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (139, 1), (7819751, 1)]) (.cons p2 (.cons p139 (.cons p7819751 .nil))) (by decide +kernel)
private theorem row23311 : Covered 23311 23312 :=
  one (certified_pair (j:=23311) (d:=615) p8695561883 p8695563113 (by decide +kernel))
private theorem p123191 : Nat.Prime 123191 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (97, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p127 .nil)))) (by decide +kernel)
private theorem p985529 : Nat.Prime 985529 :=
  certified_prime (a:=3) (f:=[(2, 3), (123191, 1)]) (.cons p2 (.cons p123191 .nil)) (by decide +kernel)
private theorem p4348153949 : Nat.Prime 4348153949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1103, 1), (985529, 1)]) (.cons p2 (.cons p1103 (.cons p985529 .nil))) (by decide +kernel)
private theorem p8696307899 : Nat.Prime 8696307899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4348153949, 1)]) (.cons p2 (.cons p4348153949 .nil)) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p532601 : Nat.Prime 532601 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (2663, 1)]) (.cons p2 (.cons p5 (.cons p2663 .nil))) (by decide +kernel)
private theorem p8696309129 : Nat.Prime 8696309129 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (157, 1), (532601, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p532601 .nil)))) (by decide +kernel)
private theorem row23312 : Covered 23312 23313 :=
  one (certified_pair (j:=23312) (d:=615) p8696307899 p8696309129 (by decide +kernel))
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p192677 : Nat.Prime 192677 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p151 .nil)))) (by decide +kernel)
private theorem p8697054427 : Nat.Prime 8697054427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7523, 1), (192677, 1)]) (.cons p2 (.cons p3 (.cons p7523 (.cons p192677 .nil)))) (by decide +kernel)
private theorem p22441 : Nat.Prime 22441 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p32943389 : Nat.Prime 32943389 :=
  certified_prime (a:=2) (f:=[(2, 2), (367, 1), (22441, 1)]) (.cons p2 (.cons p367 (.cons p22441 .nil))) (by decide +kernel)
private theorem p8697054697 : Nat.Prime 8697054697 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (32943389, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p32943389 .nil)))) (by decide +kernel)
private theorem row23313 : Covered 23313 23314 :=
  one (certified_pair (j:=23313) (d:=135) p8697054427 p8697054697 (by decide +kernel))
private theorem p255217 : Nat.Prime 255217 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (13, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p409 .nil)))) (by decide +kernel)
private theorem p2552171 : Nat.Prime 2552171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (255217, 1)]) (.cons p2 (.cons p5 (.cons p255217 .nil))) (by decide +kernel)
private theorem p5104343 : Nat.Prime 5104343 :=
  certified_prime (a:=5) (f:=[(2, 1), (2552171, 1)]) (.cons p2 (.cons p2552171 .nil)) (by decide +kernel)
private theorem p2174450119 : Nat.Prime 2174450119 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (71, 1), (5104343, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p5104343 .nil)))) (by decide +kernel)
private theorem p8697800477 : Nat.Prime 8697800477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2174450119, 1)]) (.cons p2 (.cons p2174450119 .nil)) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8697800807 : Nat.Prime 8697800807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (107, 1), (131, 1), (449, 1), (691, 1)]) (.cons p2 (.cons p107 (.cons p131 (.cons p449 (.cons p691 .nil))))) (by decide +kernel)
private theorem row23314 : Covered 23314 23315 :=
  one (certified_pair (j:=23314) (d:=165) p8697800477 p8697800807 (by decide +kernel))
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p6451 : Nat.Prime 6451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p38707 : Nat.Prime 38707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6451, 1)]) (.cons p2 (.cons p3 (.cons p6451 .nil))) (by decide +kernel)
private theorem p8698546697 : Nat.Prime 8698546697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (4013, 1), (38707, 1)]) (.cons p2 (.cons p7 (.cons p4013 (.cons p38707 .nil)))) (by decide +kernel)
private theorem p280327 : Nat.Prime 280327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (2459, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2459 .nil)))) (by decide +kernel)
private theorem p8698546811 : Nat.Prime 8698546811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (107, 1), (280327, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p107 (.cons p280327 .nil))))) (by decide +kernel)
private theorem row23315 : Covered 23315 23316 :=
  one (certified_pair (j:=23315) (d:=57) p8698546697 p8698546811 (by decide +kernel))
private theorem p25890751 : Nat.Prime 25890751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 3), (37, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p311 .nil))))) (by decide +kernel)
private theorem p8699292337 : Nat.Prime 8699292337 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (25890751, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p25890751 .nil)))) (by decide +kernel)
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p161098027 : Nat.Prime 161098027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (137, 1), (8521, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p137 (.cons p8521 .nil))))) (by decide +kernel)
private theorem p8699293459 : Nat.Prime 8699293459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (161098027, 1)]) (.cons p2 (.cons p3 (.cons p161098027 .nil))) (by decide +kernel)
private theorem row23316 : Covered 23316 23317 :=
  one (certified_pair (j:=23316) (d:=561) p8699292337 p8699293459 (by decide +kernel))
private theorem p39703 : Nat.Prime 39703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p509 .nil)))) (by decide +kernel)
private theorem p621431357 : Nat.Prime 621431357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (43, 1), (39703, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p43 (.cons p39703 .nil))))) (by decide +kernel)
private theorem p8700038999 : Nat.Prime 8700038999 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (621431357, 1)]) (.cons p2 (.cons p7 (.cons p621431357 .nil))) (by decide +kernel)
private theorem p1299289 : Nat.Prime 1299289 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (43, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p2175009787 : Nat.Prime 2175009787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (31, 1), (1299289, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1299289 .nil)))) (by decide +kernel)
private theorem p8700039149 : Nat.Prime 8700039149 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2175009787, 1)]) (.cons p2 (.cons p2175009787 .nil)) (by decide +kernel)
private theorem row23317 : Covered 23317 23318 :=
  one (certified_pair (j:=23317) (d:=75) p8700038999 p8700039149 (by decide +kernel))
private theorem p76387 : Nat.Prime 76387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p439 .nil)))) (by decide +kernel)
private theorem p2175196213 : Nat.Prime 2175196213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (113, 1), (76387, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p76387 .nil))))) (by decide +kernel)
private theorem p8700784853 : Nat.Prime 8700784853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2175196213, 1)]) (.cons p2 (.cons p2175196213 .nil)) (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p20693 : Nat.Prime 20693 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (739, 1)]) (.cons p2 (.cons p7 (.cons p739 .nil))) (by decide +kernel)
private theorem p8700785711 : Nat.Prime 8700785711 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (2213, 1), (20693, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2213 (.cons p20693 .nil))))) (by decide +kernel)
private theorem row23318 : Covered 23318 23319 :=
  one (certified_pair (j:=23318) (d:=429) p8700784853 p8700785711 (by decide +kernel))
private theorem p90640951 : Nat.Prime 90640951 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (29, 1), (67, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p67 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p8701531297 : Nat.Prime 8701531297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (90640951, 1)]) (.cons p2 (.cons p3 (.cons p90640951 .nil))) (by decide +kernel)
private theorem p40351 : Nat.Prime 40351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 .nil)))) (by decide +kernel)
private theorem p8701531747 : Nat.Prime 8701531747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (127, 1), (283, 1), (40351, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p283 (.cons p40351 .nil))))) (by decide +kernel)
private theorem row23319 : Covered 23319 23320 :=
  one (certified_pair (j:=23319) (d:=225) p8701531297 p8701531747 (by decide +kernel))
private theorem p918737 : Nat.Prime 918737 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (631, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p631 .nil)))) (by decide +kernel)
private theorem p4351138433 : Nat.Prime 4351138433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (37, 1), (918737, 1)]) (.cons p2 (.cons p37 (.cons p918737 .nil))) (by decide +kernel)
private theorem p8702276867 : Nat.Prime 8702276867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4351138433, 1)]) (.cons p2 (.cons p4351138433 .nil)) (by decide +kernel)
private theorem p1359731 : Nat.Prime 1359731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (227, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p227 (.cons p599 .nil)))) (by decide +kernel)
private theorem p27194621 : Nat.Prime 27194621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1359731, 1)]) (.cons p2 (.cons p5 (.cons p1359731 .nil))) (by decide +kernel)
private theorem p8702278721 : Nat.Prime 8702278721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (27194621, 1)]) (.cons p2 (.cons p5 (.cons p27194621 .nil))) (by decide +kernel)
private theorem row23320 : Covered 23320 23321 :=
  one (certified_pair (j:=23320) (d:=927) p8702276867 p8702278721 (by decide +kernel))
private theorem p165331 : Nat.Prime 165331 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p167 .nil))))) (by decide +kernel)
private theorem p155411141 : Nat.Prime 155411141 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (47, 1), (165331, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p165331 .nil)))) (by decide +kernel)
private theorem p8703023897 : Nat.Prime 8703023897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (155411141, 1)]) (.cons p2 (.cons p7 (.cons p155411141 .nil))) (by decide +kernel)
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p1560241 : Nat.Prime 1560241 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (5, 1), (11, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p197 .nil))))) (by decide +kernel)
private theorem p8703024299 : Nat.Prime 8703024299 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2789, 1), (1560241, 1)]) (.cons p2 (.cons p2789 (.cons p1560241 .nil))) (by decide +kernel)
private theorem row23321 : Covered 23321 23322 :=
  one (certified_pair (j:=23321) (d:=201) p8703023897 p8703024299 (by decide +kernel))
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p8703770281 : Nat.Prime 8703770281 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (41, 1), (223, 1), (7933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p223 (.cons p7933 .nil)))))) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2878231 : Nat.Prime 2878231 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p2593 .nil))))) (by decide +kernel)
private theorem p207232633 : Nat.Prime 207232633 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 2), (2878231, 1)]) (.cons p2 (.cons p3 (.cons p2878231 .nil))) (by decide +kernel)
private theorem p8703770587 : Nat.Prime 8703770587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (207232633, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p207232633 .nil)))) (by decide +kernel)
private theorem row23322 : Covered 23322 23323 :=
  one (certified_pair (j:=23322) (d:=153) p8703770281 p8703770587 (by decide +kernel))
private theorem p126851 : Nat.Prime 126851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (43, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p59 .nil)))) (by decide +kernel)
private theorem p18520247 : Nat.Prime 18520247 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (126851, 1)]) (.cons p2 (.cons p73 (.cons p126851 .nil))) (by decide +kernel)
private theorem p8704516091 : Nat.Prime 8704516091 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (47, 1), (18520247, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p18520247 .nil)))) (by decide +kernel)
private theorem p90191 : Nat.Prime 90191 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (29, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p311 .nil)))) (by decide +kernel)
private theorem p2344967 : Nat.Prime 2344967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (90191, 1)]) (.cons p2 (.cons p13 (.cons p90191 .nil))) (by decide +kernel)
private theorem p1088064689 : Nat.Prime 1088064689 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (2344967, 1)]) (.cons p2 (.cons p29 (.cons p2344967 .nil))) (by decide +kernel)
private theorem p8704517513 : Nat.Prime 8704517513 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1088064689, 1)]) (.cons p2 (.cons p1088064689 .nil)) (by decide +kernel)
private theorem row23323 : Covered 23323 23324 :=
  one (certified_pair (j:=23323) (d:=711) p8704516091 p8704517513 (by decide +kernel))
private theorem p9239 : Nat.Prime 9239 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p31 (.cons p149 .nil))) (by decide +kernel)
private theorem p8705262971 : Nat.Prime 8705262971 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (59, 1), (1597, 1), (9239, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p1597 (.cons p9239 .nil))))) (by decide +kernel)
private theorem p94343 : Nat.Prime 94343 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (1097, 1)]) (.cons p2 (.cons p43 (.cons p1097 .nil))) (by decide +kernel)
private theorem p188687 : Nat.Prime 188687 :=
  certified_prime (a:=5) (f:=[(2, 1), (94343, 1)]) (.cons p2 (.cons p94343 .nil)) (by decide +kernel)
private theorem p8705263433 : Nat.Prime 8705263433 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (73, 1), (79, 1), (188687, 1)]) (.cons p2 (.cons p73 (.cons p79 (.cons p188687 .nil)))) (by decide +kernel)
private theorem row23324 : Covered 23324 23325 :=
  one (certified_pair (j:=23324) (d:=231) p8705262971 p8705263433 (by decide +kernel))
private theorem p154691 : Nat.Prime 154691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (499, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p499 .nil)))) (by decide +kernel)
private theorem p145100159 : Nat.Prime 145100159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (67, 1), (154691, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p154691 .nil)))) (by decide +kernel)
private theorem p8706009541 : Nat.Prime 8706009541 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (145100159, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p145100159 .nil)))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p8706009727 : Nat.Prime 8706009727 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (23, 1), (89, 1), (277, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p89 (.cons p277 (.cons p853 .nil)))))) (by decide +kernel)
private theorem row23325 : Covered 23325 23326 :=
  one (certified_pair (j:=23325) (d:=93) p8706009541 p8706009727 (by decide +kernel))
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p533633 : Nat.Prime 533633 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (379, 1)]) (.cons p2 (.cons p11 (.cons p379 .nil))) (by decide +kernel)
private theorem p8706756029 : Nat.Prime 8706756029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (4079, 1), (533633, 1)]) (.cons p2 (.cons p4079 (.cons p533633 .nil))) (by decide +kernel)
private theorem p38651 : Nat.Prime 38651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (773, 1)]) (.cons p2 (.cons p5 (.cons p773 .nil))) (by decide +kernel)
private theorem p8706756167 : Nat.Prime 8706756167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (163, 1), (691, 1), (38651, 1)]) (.cons p2 (.cons p163 (.cons p691 (.cons p38651 .nil)))) (by decide +kernel)
private theorem row23326 : Covered 23326 23327 :=
  one (certified_pair (j:=23326) (d:=69) p8706756029 p8706756167 (by decide +kernel))
private theorem p200569 : Nat.Prime 200569 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (61, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p137 .nil)))) (by decide +kernel)
private theorem p8707502567 : Nat.Prime 8707502567 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (443, 1), (200569, 1)]) (.cons p2 (.cons p7 (.cons p443 (.cons p200569 .nil)))) (by decide +kernel)
private theorem p277309 : Nat.Prime 277309 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (7703, 1)]) (.cons p2 (.cons p3 (.cons p7703 .nil))) (by decide +kernel)
private theorem p435375131 : Nat.Prime 435375131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1), (277309, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p277309 .nil)))) (by decide +kernel)
private theorem p8707502621 : Nat.Prime 8707502621 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (435375131, 1)]) (.cons p2 (.cons p5 (.cons p435375131 .nil))) (by decide +kernel)
private theorem row23327 : Covered 23327 23328 :=
  one (certified_pair (j:=23327) (d:=27) p8707502567 p8707502621 (by decide +kernel))
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p8708249113 : Nat.Prime 8708249113 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (47, 2), (83, 1), (1979, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p83 (.cons p1979 .nil))))) (by decide +kernel)
private theorem p23887 : Nat.Prime 23887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p2961989 : Nat.Prime 2961989 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (23887, 1)]) (.cons p2 (.cons p31 (.cons p23887 .nil))) (by decide +kernel)
private theorem p5923979 : Nat.Prime 5923979 :=
  certified_prime (a:=2) (f:=[(2, 1), (2961989, 1)]) (.cons p2 (.cons p2961989 .nil)) (by decide +kernel)
private theorem p8708249131 : Nat.Prime 8708249131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (5923979, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5923979 .nil))))) (by decide +kernel)
private theorem row23328 : Covered 23328 23329 :=
  one (certified_pair (j:=23328) (d:=9) p8708249113 p8708249131 (by decide +kernel))
private theorem p91867 : Nat.Prime 91867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p251 .nil)))) (by decide +kernel)
private theorem p2756011 : Nat.Prime 2756011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (91867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p91867 .nil)))) (by decide +kernel)
private theorem p8708994761 : Nat.Prime 8708994761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (79, 1), (2756011, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p2756011 .nil)))) (by decide +kernel)
private theorem p15199 : Nat.Prime 15199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p149 .nil)))) (by decide +kernel)
private theorem p143249 : Nat.Prime 143249 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1279, 1)]) (.cons p2 (.cons p7 (.cons p1279 .nil))) (by decide +kernel)
private theorem p286499 : Nat.Prime 286499 :=
  certified_prime (a:=2) (f:=[(2, 1), (143249, 1)]) (.cons p2 (.cons p143249 .nil)) (by decide +kernel)
private theorem p8708996603 : Nat.Prime 8708996603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (15199, 1), (286499, 1)]) (.cons p2 (.cons p15199 (.cons p286499 .nil))) (by decide +kernel)
private theorem row23329 : Covered 23329 23330 :=
  one (certified_pair (j:=23329) (d:=921) p8708994761 p8708996603 (by decide +kernel))
private theorem p26111 : Nat.Prime 26111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p166783 : Nat.Prime 166783 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p8709741827 : Nat.Prime 8709741827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (26111, 1), (166783, 1)]) (.cons p2 (.cons p26111 (.cons p166783 .nil))) (by decide +kernel)
private theorem p29017 : Nat.Prime 29017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8709742721 : Nat.Prime 8709742721 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 7), (5, 1), (7, 1), (67, 1), (29017, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p29017 .nil))))) (by decide +kernel)
private theorem row23330 : Covered 23330 23331 :=
  one (certified_pair (j:=23330) (d:=447) p8709741827 p8709742721 (by decide +kernel))
private theorem p6917 : Nat.Prime 6917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p207511 : Nat.Prime 207511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (6917, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6917 .nil)))) (by decide +kernel)
private theorem p1245067 : Nat.Prime 1245067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (207511, 1)]) (.cons p2 (.cons p3 (.cons p207511 .nil))) (by decide +kernel)
private theorem p8710488733 : Nat.Prime 8710488733 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (53, 1), (1245067, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p1245067 .nil))))) (by decide +kernel)
private theorem p14419 : Nat.Prime 14419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p8710489063 : Nat.Prime 8710489063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 5), (11, 1), (113, 1), (14419, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 (.cons p14419 .nil))))) (by decide +kernel)
private theorem row23331 : Covered 23331 23332 :=
  one (certified_pair (j:=23331) (d:=165) p8710488733 p8710489063 (by decide +kernel))
private theorem p525533 : Nat.Prime 525533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (137, 2)]) (.cons p2 (.cons p7 (.cons p137 .nil))) (by decide +kernel)
private theorem p16817057 : Nat.Prime 16817057 :=
  certified_prime (a:=3) (f:=[(2, 5), (525533, 1)]) (.cons p2 (.cons p525533 .nil)) (by decide +kernel)
private theorem p8711235527 : Nat.Prime 8711235527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (16817057, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p16817057 .nil)))) (by decide +kernel)
private theorem p435561779 : Nat.Prime 435561779 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (2269, 1), (2341, 1)]) (.cons p2 (.cons p41 (.cons p2269 (.cons p2341 .nil)))) (by decide +kernel)
private theorem p8711235581 : Nat.Prime 8711235581 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (5, 1), (435561779, 1)]) (.cons p2 (.cons p5 (.cons p435561779 .nil))) (by decide +kernel)
private theorem row23332 : Covered 23332 23333 :=
  one (certified_pair (j:=23332) (d:=27) p8711235527 p8711235581 (by decide +kernel))
private theorem p6151 : Nat.Prime 6151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p8711981153 : Nat.Prime 8711981153 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (6151, 1), (6323, 1)]) (.cons p2 (.cons p7 (.cons p6151 (.cons p6323 .nil)))) (by decide +kernel)
private theorem p57139 : Nat.Prime 57139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p107 .nil)))) (by decide +kernel)
private theorem p8711983331 : Nat.Prime 8711983331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (193, 1), (57139, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p193 (.cons p57139 .nil))))) (by decide +kernel)
private theorem row23333 : Covered 23333 23334 :=
  one (certified_pair (j:=23333) (d:=1089) p8711981153 p8711983331 (by decide +kernel))
private theorem p782393 : Nat.Prime 782393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (7523, 1)]) (.cons p2 (.cons p13 (.cons p7523 .nil))) (by decide +kernel)
private theorem p25036577 : Nat.Prime 25036577 :=
  certified_prime (a:=3) (f:=[(2, 5), (782393, 1)]) (.cons p2 (.cons p782393 .nil)) (by decide +kernel)
private theorem p8712728797 : Nat.Prime 8712728797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (25036577, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p25036577 .nil)))) (by decide +kernel)
private theorem p28219 : Nat.Prime 28219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4703, 1)]) (.cons p2 (.cons p3 (.cons p4703 .nil))) (by decide +kernel)
private theorem p8712729127 : Nat.Prime 8712729127 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (17, 1), (1009, 1), (28219, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1009 (.cons p28219 .nil))))) (by decide +kernel)
private theorem row23334 : Covered 23334 23335 :=
  one (certified_pair (j:=23334) (d:=165) p8712728797 p8712729127 (by decide +kernel))
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p20873 : Nat.Prime 20873 :=
  certified_prime (a:=3) (f:=[(2, 3), (2609, 1)]) (.cons p2 (.cons p2609 .nil)) (by decide +kernel)
private theorem p8713475597 : Nat.Prime 8713475597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (877, 1), (20873, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p877 (.cons p20873 .nil))))) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p219649 : Nat.Prime 219649 :=
  certified_prime (a:=7) (f:=[(2, 9), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8713475831 : Nat.Prime 8713475831 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (3967, 1), (219649, 1)]) (.cons p2 (.cons p5 (.cons p3967 (.cons p219649 .nil)))) (by decide +kernel)
private theorem row23335 : Covered 23335 23336 :=
  one (certified_pair (j:=23335) (d:=117) p8713475597 p8713475831 (by decide +kernel))
private theorem p19867 : Nat.Prime 19867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p8714222477 : Nat.Prime 8714222477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (53, 1), (2069, 1), (19867, 1)]) (.cons p2 (.cons p53 (.cons p2069 (.cons p19867 .nil)))) (by decide +kernel)
private theorem p17359009 : Nat.Prime 17359009 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (19, 1), (31, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p307 .nil))))) (by decide +kernel)
private theorem p8714222519 : Nat.Prime 8714222519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (251, 1), (17359009, 1)]) (.cons p2 (.cons p251 (.cons p17359009 .nil))) (by decide +kernel)
private theorem row23336 : Covered 23336 23337 :=
  one (certified_pair (j:=23336) (d:=21) p8714222477 p8714222519 (by decide +kernel))
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p7517 : Nat.Prime 7517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1879, 1)]) (.cons p2 (.cons p1879 .nil)) (by decide +kernel)
private theorem p8714969257 : Nat.Prime 8714969257 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (67, 1), (103, 1), (7517, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p103 (.cons p7517 .nil)))))) (by decide +kernel)
private theorem p40163 : Nat.Prime 40163 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (467, 1)]) (.cons p2 (.cons p43 (.cons p467 .nil))) (by decide +kernel)
private theorem p8714969371 : Nat.Prime 8714969371 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (2411, 1), (40163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2411 (.cons p40163 .nil))))) (by decide +kernel)
private theorem row23337 : Covered 23337 23338 :=
  one (certified_pair (j:=23337) (d:=57) p8714969257 p8714969371 (by decide +kernel))
private theorem p684337 : Nat.Prime 684337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (53, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p269 .nil)))) (by decide +kernel)
private theorem p8715716033 : Nat.Prime 8715716033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (199, 1), (684337, 1)]) (.cons p2 (.cons p199 (.cons p684337 .nil))) (by decide +kernel)
private theorem p552677 : Nat.Prime 552677 :=
  certified_prime (a:=2) (f:=[(2, 2), (233, 1), (593, 1)]) (.cons p2 (.cons p233 (.cons p593 .nil))) (by decide +kernel)
private theorem p8715716291 : Nat.Prime 8715716291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (83, 1), (552677, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p83 (.cons p552677 .nil))))) (by decide +kernel)
private theorem row23338 : Covered 23338 23339 :=
  one (certified_pair (j:=23338) (d:=129) p8715716033 p8715716291 (by decide +kernel))
private theorem p15541 : Nat.Prime 15541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p652723 : Nat.Prime 652723 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (15541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p15541 .nil)))) (by decide +kernel)
private theorem p8716462943 : Nat.Prime 8716462943 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (607, 1), (652723, 1)]) (.cons p2 (.cons p11 (.cons p607 (.cons p652723 .nil)))) (by decide +kernel)
private theorem p8179 : Nat.Prime 8179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p32717 : Nat.Prime 32717 :=
  certified_prime (a:=2) (f:=[(2, 2), (8179, 1)]) (.cons p2 (.cons p8179 .nil)) (by decide +kernel)
private theorem p8716463141 : Nat.Prime 8716463141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (173, 1), (32717, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p173 (.cons p32717 .nil)))))) (by decide +kernel)
private theorem row23339 : Covered 23339 23340 :=
  one (certified_pair (j:=23339) (d:=99) p8716462943 p8716463141 (by decide +kernel))
private theorem p60617 : Nat.Prime 60617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7577, 1)]) (.cons p2 (.cons p7577 .nil)) (by decide +kernel)
private theorem p8717209537 : Nat.Prime 8717209537 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (107, 1), (60617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p60617 .nil))))) (by decide +kernel)
private theorem p58313 : Nat.Prime 58313 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (197, 1)]) (.cons p2 (.cons p37 (.cons p197 .nil))) (by decide +kernel)
private theorem p8717210371 : Nat.Prime 8717210371 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (151, 1), (58313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p151 (.cons p58313 .nil)))))) (by decide +kernel)
private theorem row23340 : Covered 23340 23341 :=
  one (certified_pair (j:=23340) (d:=417) p8717209537 p8717210371 (by decide +kernel))
private theorem p198641 : Nat.Prime 198641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p191 .nil)))) (by decide +kernel)
private theorem p83826503 : Nat.Prime 83826503 :=
  certified_prime (a:=5) (f:=[(2, 1), (211, 1), (198641, 1)]) (.cons p2 (.cons p211 (.cons p198641 .nil))) (by decide +kernel)
private theorem p2179489079 : Nat.Prime 2179489079 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (83826503, 1)]) (.cons p2 (.cons p13 (.cons p83826503 .nil))) (by decide +kernel)
private theorem p4358978159 : Nat.Prime 4358978159 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2179489079, 1)]) (.cons p2 (.cons p2179489079 .nil)) (by decide +kernel)
private theorem p8717956319 : Nat.Prime 8717956319 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (4358978159, 1)]) (.cons p2 (.cons p4358978159 .nil)) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p31601 : Nat.Prime 31601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p8717957477 : Nat.Prime 8717957477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (4057, 1), (31601, 1)]) (.cons p2 (.cons p17 (.cons p4057 (.cons p31601 .nil)))) (by decide +kernel)
private theorem row23341 : Covered 23341 23342 :=
  one (certified_pair (j:=23341) (d:=579) p8717956319 p8717957477 (by decide +kernel))
private theorem p17299 : Nat.Prime 17299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 2)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1245529 : Nat.Prime 1245529 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (17299, 1)]) (.cons p2 (.cons p3 (.cons p17299 .nil))) (by decide +kernel)
private theorem p8718703001 : Nat.Prime 8718703001 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (5, 3), (7, 1), (1245529, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1245529 .nil)))) (by decide +kernel)
private theorem p1276157 : Nat.Prime 1276157 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (17, 1), (383, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p383 .nil)))) (by decide +kernel)
private theorem p71464793 : Nat.Prime 71464793 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1276157, 1)]) (.cons p2 (.cons p7 (.cons p1276157 .nil))) (by decide +kernel)
private theorem p8718704747 : Nat.Prime 8718704747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (71464793, 1)]) (.cons p2 (.cons p61 (.cons p71464793 .nil))) (by decide +kernel)
private theorem row23342 : Covered 23342 23343 :=
  one (certified_pair (j:=23342) (d:=873) p8718703001 p8718704747 (by decide +kernel))
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p9953711 : Nat.Prime 9953711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (3329, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p3329 .nil))))) (by decide +kernel)
private theorem p1453241807 : Nat.Prime 1453241807 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (9953711, 1)]) (.cons p2 (.cons p73 (.cons p9953711 .nil))) (by decide +kernel)
private theorem p8719450843 : Nat.Prime 8719450843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1453241807, 1)]) (.cons p2 (.cons p3 (.cons p1453241807 .nil))) (by decide +kernel)
private theorem p24220697 : Nat.Prime 24220697 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (181, 1), (389, 1)]) (.cons p2 (.cons p43 (.cons p181 (.cons p389 .nil)))) (by decide +kernel)
private theorem p8719450921 : Nat.Prime 8719450921 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (24220697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24220697 .nil)))) (by decide +kernel)
private theorem row23343 : Covered 23343 23344 :=
  one (certified_pair (j:=23343) (d:=39) p8719450843 p8719450921 (by decide +kernel))
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8720197727 : Nat.Prime 8720197727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (109, 1), (5347, 1), (7481, 1)]) (.cons p2 (.cons p109 (.cons p5347 (.cons p7481 .nil)))) (by decide +kernel)
private theorem p265957 : Nat.Prime 265957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p599 .nil)))) (by decide +kernel)
private theorem p8720198117 : Nat.Prime 8720198117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (1171, 1), (265957, 1)]) (.cons p2 (.cons p7 (.cons p1171 (.cons p265957 .nil)))) (by decide +kernel)
private theorem row23344 : Covered 23344 23345 :=
  one (certified_pair (j:=23344) (d:=195) p8720197727 p8720198117 (by decide +kernel))
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p649073 : Nat.Prime 649073 :=
  certified_prime (a:=3) (f:=[(2, 4), (113, 1), (359, 1)]) (.cons p2 (.cons p113 (.cons p359 .nil))) (by decide +kernel)
private theorem p8720944829 : Nat.Prime 8720944829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3359, 1), (649073, 1)]) (.cons p2 (.cons p3359 (.cons p649073 .nil))) (by decide +kernel)
private theorem p8720945159 : Nat.Prime 8720945159 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (17, 1), (137, 1), (1249, 1), (1499, 1)]) (.cons p2 (.cons p17 (.cons p137 (.cons p1249 (.cons p1499 .nil))))) (by decide +kernel)
private theorem row23345 : Covered 23345 23346 :=
  one (certified_pair (j:=23345) (d:=165) p8720944829 p8720945159 (by decide +kernel))
private theorem p8721691453 : Nat.Prime 8721691453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (223, 1), (719, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p719 (.cons p1511 .nil))))) (by decide +kernel)
private theorem p8721692743 : Nat.Prime 8721692743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (127, 1), (443, 1), (3691, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p443 (.cons p3691 .nil)))))) (by decide +kernel)
private theorem row23346 : Covered 23346 23347 :=
  one (certified_pair (j:=23346) (d:=645) p8721691453 p8721692743 (by decide +kernel))
private theorem p157229 : Nat.Prime 157229 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1709, 1)]) (.cons p2 (.cons p23 (.cons p1709 .nil))) (by decide +kernel)
private theorem p2830123 : Nat.Prime 2830123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (157229, 1)]) (.cons p2 (.cons p3 (.cons p157229 .nil))) (by decide +kernel)
private theorem p8722439087 : Nat.Prime 8722439087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (67, 1), (2830123, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p2830123 .nil)))) (by decide +kernel)
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p1235473 : Nat.Prime 1235473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (3677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3677 .nil)))) (by decide +kernel)
private theorem p8722439381 : Nat.Prime 8722439381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (353, 1), (1235473, 1)]) (.cons p2 (.cons p5 (.cons p353 (.cons p1235473 .nil)))) (by decide +kernel)
private theorem row23347 : Covered 23347 23348 :=
  one (certified_pair (j:=23347) (d:=147) p8722439087 p8722439381 (by decide +kernel))
private theorem p9341 : Nat.Prime 9341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p467 .nil))) (by decide +kernel)
private theorem p8723186261 : Nat.Prime 8723186261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (881, 1), (9341, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p881 (.cons p9341 .nil))))) (by decide +kernel)
private theorem p38942797 : Nat.Prime 38942797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (139, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p139 (.cons p631 .nil))))) (by decide +kernel)
private theorem p623084753 : Nat.Prime 623084753 :=
  certified_prime (a:=3) (f:=[(2, 4), (38942797, 1)]) (.cons p2 (.cons p38942797 .nil)) (by decide +kernel)
private theorem p8723186543 : Nat.Prime 8723186543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (623084753, 1)]) (.cons p2 (.cons p7 (.cons p623084753 .nil))) (by decide +kernel)
private theorem row23348 : Covered 23348 23349 :=
  one (certified_pair (j:=23348) (d:=141) p8723186261 p8723186543 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p22453 : Nat.Prime 22453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p1871 .nil))) (by decide +kernel)
private theorem p8723933527 : Nat.Prime 8723933527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (29, 2), (22453, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p22453 .nil)))))) (by decide +kernel)
private theorem p93097 : Nat.Prime 93097 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p8723933677 : Nat.Prime 8723933677 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (19, 1), (137, 1), (93097, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p137 (.cons p93097 .nil))))) (by decide +kernel)
private theorem row23349 : Covered 23349 23350 :=
  one (certified_pair (j:=23349) (d:=75) p8723933527 p8723933677 (by decide +kernel))
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p65109557 : Nat.Prime 65109557 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 2), (3229, 1)]) (.cons p2 (.cons p71 (.cons p3229 .nil))) (by decide +kernel)
private theorem p8724680639 : Nat.Prime 8724680639 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (67, 1), (65109557, 1)]) (.cons p2 (.cons p67 (.cons p65109557 .nil))) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p311595751 : Nat.Prime 311595751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 3), (79, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p1753 .nil))))) (by decide +kernel)
private theorem p8724681029 : Nat.Prime 8724681029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (311595751, 1)]) (.cons p2 (.cons p7 (.cons p311595751 .nil))) (by decide +kernel)
private theorem row23350 : Covered 23350 23351 :=
  one (certified_pair (j:=23350) (d:=195) p8724680639 p8724681029 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p245759 : Nat.Prime 245759 :=
  certified_prime (a:=13) (f:=[(2, 1), (103, 1), (1193, 1)]) (.cons p2 (.cons p103 (.cons p1193 .nil))) (by decide +kernel)
private theorem p8725427537 : Nat.Prime 8725427537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (317, 1), (245759, 1)]) (.cons p2 (.cons p7 (.cons p317 (.cons p245759 .nil)))) (by decide +kernel)
private theorem p70439 : Nat.Prime 70439 :=
  certified_prime (a:=13) (f:=[(2, 1), (41, 1), (859, 1)]) (.cons p2 (.cons p41 (.cons p859 .nil))) (by decide +kernel)
private theorem p986147 : Nat.Prime 986147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (70439, 1)]) (.cons p2 (.cons p7 (.cons p70439 .nil))) (by decide +kernel)
private theorem p4362714329 : Nat.Prime 4362714329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (79, 1), (986147, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p986147 .nil)))) (by decide +kernel)
private theorem p8725428659 : Nat.Prime 8725428659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4362714329, 1)]) (.cons p2 (.cons p4362714329 .nil)) (by decide +kernel)
private theorem row23351 : Covered 23351 23352 :=
  one (certified_pair (j:=23351) (d:=561) p8725427537 p8725428659 (by decide +kernel))
private theorem p5212769 : Nat.Prime 5212769 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (59, 1), (251, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p251 .nil)))) (by decide +kernel)
private theorem p8726175307 : Nat.Prime 8726175307 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (31, 1), (5212769, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p5212769 .nil)))) (by decide +kernel)
private theorem p5477 : Nat.Prime 5477 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p8726175481 : Nat.Prime 8726175481 :=
  certified_prime_with_fuel (fuel:=34) (a:=38) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (17, 1), (71, 1), (5477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p71 (.cons p5477 .nil))))))) (by decide +kernel)
private theorem row23352 : Covered 23352 23353 :=
  one (certified_pair (j:=23352) (d:=87) p8726175307 p8726175481 (by decide +kernel))
private theorem p17957 : Nat.Prime 17957 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 2)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p8726922431 : Nat.Prime 8726922431 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (2113, 1), (17957, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p2113 (.cons p17957 .nil))))) (by decide +kernel)
private theorem p2181730753 : Nat.Prime 2181730753 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (37, 1), (167, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p167 (.cons p613 .nil))))) (by decide +kernel)
private theorem p8726923013 : Nat.Prime 8726923013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2181730753, 1)]) (.cons p2 (.cons p2181730753 .nil)) (by decide +kernel)
private theorem row23353 : Covered 23353 23354 :=
  one (certified_pair (j:=23353) (d:=291) p8726922431 p8726923013 (by decide +kernel))
private theorem p58537 : Nat.Prime 58537 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p234149 : Nat.Prime 234149 :=
  certified_prime (a:=2) (f:=[(2, 2), (58537, 1)]) (.cons p2 (.cons p58537 .nil)) (by decide +kernel)
private theorem p8727669827 : Nat.Prime 8727669827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (18637, 1), (234149, 1)]) (.cons p2 (.cons p18637 (.cons p234149 .nil))) (by decide +kernel)
private theorem p8727670337 : Nat.Prime 8727670337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (7, 1), (11, 1), (491, 1), (3607, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p491 (.cons p3607 .nil))))) (by decide +kernel)
private theorem row23354 : Covered 23354 23355 :=
  one (certified_pair (j:=23354) (d:=255) p8727669827 p8727670337 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p31319 : Nat.Prime 31319 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2237, 1)]) (.cons p2 (.cons p7 (.cons p2237 .nil))) (by decide +kernel)
private theorem p8728417387 : Nat.Prime 8728417387 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 1), (3, 3), (13, 1), (397, 1), (31319, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p397 (.cons p31319 .nil))))) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p44927 : Nat.Prime 44927 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (3209, 1)]) (.cons p2 (.cons p7 (.cons p3209 .nil))) (by decide +kernel)
private theorem p8728417561 : Nat.Prime 8728417561 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (1619, 1), (44927, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1619 (.cons p44927 .nil))))) (by decide +kernel)
private theorem row23355 : Covered 23355 23356 :=
  one (certified_pair (j:=23355) (d:=87) p8728417387 p8728417561 (by decide +kernel))
private theorem p19441 : Nat.Prime 19441 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8729164529 : Nat.Prime 8729164529 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (211, 1), (19441, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p211 (.cons p19441 .nil))))) (by decide +kernel)
private theorem p328411 : Nat.Prime 328411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p89 .nil))))) (by decide +kernel)
private theorem p9852331 : Nat.Prime 9852331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (328411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p328411 .nil)))) (by decide +kernel)
private theorem p8729165267 : Nat.Prime 8729165267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (443, 1), (9852331, 1)]) (.cons p2 (.cons p443 (.cons p9852331 .nil))) (by decide +kernel)
private theorem row23356 : Covered 23356 23357 :=
  one (certified_pair (j:=23356) (d:=369) p8729164529 p8729165267 (by decide +kernel))
private theorem p4023001 : Nat.Prime 4023001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 3), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p8729912171 : Nat.Prime 8729912171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (4023001, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p4023001 .nil))))) (by decide +kernel)
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p13163 : Nat.Prime 13163 :=
  certified_prime (a:=2) (f:=[(2, 1), (6581, 1)]) (.cons p2 (.cons p6581 .nil)) (by decide +kernel)
private theorem p26615587 : Nat.Prime 26615587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (337, 1), (13163, 1)]) (.cons p2 (.cons p3 (.cons p337 (.cons p13163 .nil)))) (by decide +kernel)
private theorem p8729912537 : Nat.Prime 8729912537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (41, 1), (26615587, 1)]) (.cons p2 (.cons p41 (.cons p26615587 .nil))) (by decide +kernel)
private theorem row23357 : Covered 23357 23358 :=
  one (certified_pair (j:=23357) (d:=183) p8729912171 p8729912537 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p28429 : Nat.Prime 28429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p103 .nil)))) (by decide +kernel)
private theorem p8730659617 : Nat.Prime 8730659617 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (457, 1), (28429, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p457 (.cons p28429 .nil))))) (by decide +kernel)
private theorem p43793 : Nat.Prime 43793 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8730660067 : Nat.Prime 8730660067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (149, 1), (223, 1), (43793, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p223 (.cons p43793 .nil))))) (by decide +kernel)
private theorem row23358 : Covered 23358 23359 :=
  one (certified_pair (j:=23358) (d:=225) p8730659617 p8730660067 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p873140707 : Nat.Prime 873140707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (19, 1), (79, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p79 (.cons p1901 .nil)))))) (by decide +kernel)
private theorem p8731407071 : Nat.Prime 8731407071 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (873140707, 1)]) (.cons p2 (.cons p5 (.cons p873140707 .nil))) (by decide +kernel)
private theorem p2718371 : Nat.Prime 2718371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (53, 1), (223, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p53 (.cons p223 .nil))))) (by decide +kernel)
private theorem p8731407653 : Nat.Prime 8731407653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (73, 1), (2718371, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p2718371 .nil)))) (by decide +kernel)
private theorem row23359 : Covered 23359 23360 :=
  one (certified_pair (j:=23359) (d:=291) p8731407071 p8731407653 (by decide +kernel))
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p70420601 : Nat.Prime 70420601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (79, 1), (4457, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p4457 .nil)))) (by decide +kernel)
private theorem p4366077263 : Nat.Prime 4366077263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (70420601, 1)]) (.cons p2 (.cons p31 (.cons p70420601 .nil))) (by decide +kernel)
private theorem p8732154527 : Nat.Prime 8732154527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4366077263, 1)]) (.cons p2 (.cons p4366077263 .nil)) (by decide +kernel)
private theorem p20407 : Nat.Prime 20407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p179 .nil)))) (by decide +kernel)
private theorem p8732155301 : Nat.Prime 8732155301 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (389, 1), (20407, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p389 (.cons p20407 .nil))))) (by decide +kernel)
private theorem row23360 : Covered 23360 23361 :=
  one (certified_pair (j:=23360) (d:=387) p8732154527 p8732155301 (by decide +kernel))
private theorem p17911 : Nat.Prime 17911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p1455483683 : Nat.Prime 1455483683 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (991, 1), (17911, 1)]) (.cons p2 (.cons p41 (.cons p991 (.cons p17911 .nil)))) (by decide +kernel)
private theorem p8732902099 : Nat.Prime 8732902099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1455483683, 1)]) (.cons p2 (.cons p3 (.cons p1455483683 .nil))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p561529 : Nat.Prime 561529 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p709 .nil)))) (by decide +kernel)
private theorem p2246117 : Nat.Prime 2246117 :=
  certified_prime (a:=2) (f:=[(2, 2), (561529, 1)]) (.cons p2 (.cons p561529 .nil)) (by decide +kernel)
private theorem p8732902897 : Nat.Prime 8732902897 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 4), (3, 5), (2246117, 1)]) (.cons p2 (.cons p3 (.cons p2246117 .nil))) (by decide +kernel)
private theorem row23361 : Covered 23361 23362 :=
  one (certified_pair (j:=23361) (d:=399) p8732902099 p8732902897 (by decide +kernel))
private theorem p4962301 : Nat.Prime 4962301 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (17, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p139 .nil)))))) (by decide +kernel)
private theorem p49623011 : Nat.Prime 49623011 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (4962301, 1)]) (.cons p2 (.cons p5 (.cons p4962301 .nil))) (by decide +kernel)
private theorem p8733649937 : Nat.Prime 8733649937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11, 1), (49623011, 1)]) (.cons p2 (.cons p11 (.cons p49623011 .nil))) (by decide +kernel)
private theorem p39749 : Nat.Prime 39749 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (523, 1)]) (.cons p2 (.cons p19 (.cons p523 .nil))) (by decide +kernel)
private theorem p873365029 : Nat.Prime 873365029 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (1831, 1), (39749, 1)]) (.cons p2 (.cons p3 (.cons p1831 (.cons p39749 .nil)))) (by decide +kernel)
private theorem p8733650291 : Nat.Prime 8733650291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (873365029, 1)]) (.cons p2 (.cons p5 (.cons p873365029 .nil))) (by decide +kernel)
private theorem row23362 : Covered 23362 23363 :=
  one (certified_pair (j:=23362) (d:=177) p8733649937 p8733650291 (by decide +kernel))
private theorem p24397759 : Nat.Prime 24397759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (29, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p607 .nil)))))) (by decide +kernel)
private theorem p8734397723 : Nat.Prime 8734397723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (179, 1), (24397759, 1)]) (.cons p2 (.cons p179 (.cons p24397759 .nil))) (by decide +kernel)
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p13781 : Nat.Prime 13781 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8734397801 : Nat.Prime 8734397801 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (3169, 1), (13781, 1)]) (.cons p2 (.cons p5 (.cons p3169 (.cons p13781 .nil)))) (by decide +kernel)
private theorem row23363 : Covered 23363 23364 :=
  one (certified_pair (j:=23363) (d:=39) p8734397723 p8734397801 (by decide +kernel))
private theorem p4789 : Nat.Prime 4789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p105359 : Nat.Prime 105359 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (4789, 1)]) (.cons p2 (.cons p11 (.cons p4789 .nil))) (by decide +kernel)
private theorem p210719 : Nat.Prime 210719 :=
  certified_prime (a:=11) (f:=[(2, 1), (105359, 1)]) (.cons p2 (.cons p105359 .nil)) (by decide +kernel)
private theorem p8735145427 : Nat.Prime 8735145427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (47, 1), (210719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p210719 .nil))))) (by decide +kernel)
private theorem p181982197 : Nat.Prime 181982197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (59, 1), (7789, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p7789 .nil))))) (by decide +kernel)
private theorem p8735145457 : Nat.Prime 8735145457 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (181982197, 1)]) (.cons p2 (.cons p3 (.cons p181982197 .nil))) (by decide +kernel)
private theorem row23364 : Covered 23364 23365 :=
  one (certified_pair (j:=23364) (d:=15) p8735145427 p8735145457 (by decide +kernel))
private theorem p5813 : Nat.Prime 5813 :=
  certified_prime (a:=2) (f:=[(2, 2), (1453, 1)]) (.cons p2 (.cons p1453 .nil)) (by decide +kernel)
private theorem p189910711 : Nat.Prime 189910711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (11, 2), (5813, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p5813 .nil))))) (by decide +kernel)
private theorem p8735892707 : Nat.Prime 8735892707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (189910711, 1)]) (.cons p2 (.cons p23 (.cons p189910711 .nil))) (by decide +kernel)
private theorem p8735893601 : Nat.Prime 8735893601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 2), (7, 1), (151, 1), (10331, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p151 (.cons p10331 .nil))))) (by decide +kernel)
private theorem row23365 : Covered 23365 23366 :=
  one (certified_pair (j:=23365) (d:=447) p8735892707 p8735893601 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p13277569 : Nat.Prime 13277569 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (71, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p487 .nil)))) (by decide +kernel)
private theorem p8736640403 : Nat.Prime 8736640403 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (13277569, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p13277569 .nil)))) (by decide +kernel)
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p133213 : Nat.Prime 133213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p653 .nil)))) (by decide +kernel)
private theorem p8736641393 : Nat.Prime 8736641393 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (4099, 1), (133213, 1)]) (.cons p2 (.cons p4099 (.cons p133213 .nil))) (by decide +kernel)
private theorem row23366 : Covered 23366 23367 :=
  one (certified_pair (j:=23366) (d:=495) p8736640403 p8736641393 (by decide +kernel))
private theorem p4208761 : Nat.Prime 4208761 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 5), (5, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p433 .nil)))) (by decide +kernel)
private theorem p8737387837 : Nat.Prime 8737387837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (173, 1), (4208761, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p4208761 .nil)))) (by decide +kernel)
private theorem p62459 : Nat.Prime 62459 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (17, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p167 .nil)))) (by decide +kernel)
private theorem p8737389511 : Nat.Prime 8737389511 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (4663, 1), (62459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4663 (.cons p62459 .nil))))) (by decide +kernel)
private theorem row23367 : Covered 23367 23368 :=
  one (certified_pair (j:=23367) (d:=837) p8737387837 p8737389511 (by decide +kernel))
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8963 : Nat.Prime 8963 :=
  certified_prime (a:=2) (f:=[(2, 1), (4481, 1)]) (.cons p2 (.cons p4481 .nil)) (by decide +kernel)
private theorem p15233 : Nat.Prime 15233 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p8738136257 : Nat.Prime 8738136257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (8963, 1), (15233, 1)]) (.cons p2 (.cons p8963 (.cons p15233 .nil))) (by decide +kernel)
private theorem p20173 : Nat.Prime 20173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 2)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p336082181 : Nat.Prime 336082181 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (17, 1), (20173, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p20173 .nil))))) (by decide +kernel)
private theorem p8738136707 : Nat.Prime 8738136707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (336082181, 1)]) (.cons p2 (.cons p13 (.cons p336082181 .nil))) (by decide +kernel)
private theorem row23368 : Covered 23368 23369 :=
  one (certified_pair (j:=23368) (d:=225) p8738136257 p8738136707 (by decide +kernel))
private theorem p8738884103 : Nat.Prime 8738884103 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (67, 1), (269, 1), (1097, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p67 (.cons p269 (.cons p1097 .nil)))))) (by decide +kernel)
private theorem p2217991 : Nat.Prime 2217991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (4349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p4349 .nil))))) (by decide +kernel)
private theorem p8738884541 : Nat.Prime 8738884541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (197, 1), (2217991, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p2217991 .nil)))) (by decide +kernel)
private theorem row23369 : Covered 23369 23370 :=
  one (certified_pair (j:=23369) (d:=219) p8738884103 p8738884541 (by decide +kernel))
private theorem p8739631699 : Nat.Prime 8739631699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1), (313, 1), (3673, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 (.cons p313 (.cons p3673 .nil)))))) (by decide +kernel)
private theorem p288551 : Nat.Prime 288551 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 2), (29, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p199 .nil)))) (by decide +kernel)
private theorem p8739632689 : Nat.Prime 8739632689 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (631, 1), (288551, 1)]) (.cons p2 (.cons p3 (.cons p631 (.cons p288551 .nil)))) (by decide +kernel)
private theorem row23370 : Covered 23370 23371 :=
  one (certified_pair (j:=23370) (d:=495) p8739631699 p8739632689 (by decide +kernel))
private theorem p187417 : Nat.Prime 187417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (19, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p137 .nil)))) (by decide +kernel)
private theorem p8740379213 : Nat.Prime 8740379213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (89, 1), (131, 1), (187417, 1)]) (.cons p2 (.cons p89 (.cons p131 (.cons p187417 .nil)))) (by decide +kernel)
private theorem p20359 : Nat.Prime 20359 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p488617 : Nat.Prime 488617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (20359, 1)]) (.cons p2 (.cons p3 (.cons p20359 .nil))) (by decide +kernel)
private theorem p101632337 : Nat.Prime 101632337 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (488617, 1)]) (.cons p2 (.cons p13 (.cons p488617 .nil))) (by decide +kernel)
private theorem p8740380983 : Nat.Prime 8740380983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (43, 1), (101632337, 1)]) (.cons p2 (.cons p43 (.cons p101632337 .nil))) (by decide +kernel)
private theorem row23371 : Covered 23371 23372 :=
  one (certified_pair (j:=23371) (d:=885) p8740379213 p8740380983 (by decide +kernel))
private theorem p8741127869 : Nat.Prime 8741127869 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (47, 2), (139, 1), (647, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p139 (.cons p647 .nil))))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p306577 : Nat.Prime 306577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (2129, 1)]) (.cons p2 (.cons p3 (.cons p2129 .nil))) (by decide +kernel)
private theorem p1839463 : Nat.Prime 1839463 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (306577, 1)]) (.cons p2 (.cons p3 (.cons p306577 .nil))) (by decide +kernel)
private theorem p397324009 : Nat.Prime 397324009 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (1839463, 1)]) (.cons p2 (.cons p3 (.cons p1839463 .nil))) (by decide +kernel)
private theorem p8741128199 : Nat.Prime 8741128199 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (397324009, 1)]) (.cons p2 (.cons p11 (.cons p397324009 .nil))) (by decide +kernel)
private theorem row23372 : Covered 23372 23373 :=
  one (certified_pair (j:=23372) (d:=165) p8741127869 p8741128199 (by decide +kernel))
private theorem p64451 : Nat.Prime 64451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1289, 1)]) (.cons p2 (.cons p5 (.cons p1289 .nil))) (by decide +kernel)
private theorem p8741875837 : Nat.Prime 8741875837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (127, 1), (64451, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p127 (.cons p64451 .nil))))) (by decide +kernel)
private theorem p1403641 : Nat.Prime 1403641 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p557 .nil))))) (by decide +kernel)
private theorem p485659787 : Nat.Prime 485659787 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (1403641, 1)]) (.cons p2 (.cons p173 (.cons p1403641 .nil))) (by decide +kernel)
private theorem p8741876167 : Nat.Prime 8741876167 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (485659787, 1)]) (.cons p2 (.cons p3 (.cons p485659787 .nil))) (by decide +kernel)
private theorem row23373 : Covered 23373 23374 :=
  one (certified_pair (j:=23373) (d:=165) p8741875837 p8741876167 (by decide +kernel))
private theorem p15581 : Nat.Prime 15581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p40853383 : Nat.Prime 40853383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (23, 1), (15581, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p15581 .nil))))) (by decide +kernel)
private theorem p8742623963 : Nat.Prime 8742623963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (107, 1), (40853383, 1)]) (.cons p2 (.cons p107 (.cons p40853383 .nil))) (by decide +kernel)
private theorem p167099 : Nat.Prime 167099 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (43, 1), (67, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2005189 : Nat.Prime 2005189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (167099, 1)]) (.cons p2 (.cons p3 (.cons p167099 .nil))) (by decide +kernel)
private theorem p8742624041 : Nat.Prime 8742624041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (109, 1), (2005189, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p2005189 .nil)))) (by decide +kernel)
private theorem row23374 : Covered 23374 23375 :=
  one (certified_pair (j:=23374) (d:=39) p8742623963 p8742624041 (by decide +kernel))
private theorem p567383 : Nat.Prime 567383 :=
  certified_prime (a:=5) (f:=[(2, 1), (367, 1), (773, 1)]) (.cons p2 (.cons p367 (.cons p773 .nil))) (by decide +kernel)
private theorem p8743372031 : Nat.Prime 8743372031 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (67, 1), (567383, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p67 (.cons p567383 .nil))))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8743372037 : Nat.Prime 8743372037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (6679, 2)]) (.cons p2 (.cons p7 (.cons p6679 .nil))) (by decide +kernel)
private theorem row23375 : Covered 23375 23376 :=
  one (certified_pair (j:=23375) (d:=3) p8743372031 p8743372037 (by decide +kernel))
private theorem p15583 : Nat.Prime 15583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p132486667 : Nat.Prime 132486667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (109, 1), (15583, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109 (.cons p15583 .nil))))) (by decide +kernel)
private theorem p8744120023 : Nat.Prime 8744120023 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (132486667, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p132486667 .nil)))) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p108289 : Nat.Prime 108289 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p8744120173 : Nat.Prime 8744120173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (2243, 1), (108289, 1)]) (.cons p2 (.cons p3 (.cons p2243 (.cons p108289 .nil)))) (by decide +kernel)
private theorem row23376 : Covered 23376 23377 :=
  one (certified_pair (j:=23376) (d:=75) p8744120023 p8744120173 (by decide +kernel))
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p8744867639 : Nat.Prime 8744867639 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (13, 1), (37, 1), (2729, 1), (3331, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p2729 (.cons p3331 .nil))))) (by decide +kernel)
private theorem p45139 : Nat.Prime 45139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7523, 1)]) (.cons p2 (.cons p3 (.cons p7523 .nil))) (by decide +kernel)
private theorem p8744868749 : Nat.Prime 8744868749 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (17, 1), (37, 1), (45139, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p37 (.cons p45139 .nil)))))) (by decide +kernel)
private theorem row23377 : Covered 23377 23378 :=
  one (certified_pair (j:=23377) (d:=555) p8744867639 p8744868749 (by decide +kernel))
private theorem p13331 : Nat.Prime 13331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p43 .nil)))) (by decide +kernel)
private theorem p8745615917 : Nat.Prime 8745615917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (401, 1), (409, 1), (13331, 1)]) (.cons p2 (.cons p401 (.cons p409 (.cons p13331 .nil)))) (by decide +kernel)
private theorem p8745616727 : Nat.Prime 8745616727 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (7, 2), (11, 1), (61, 1), (179, 1), (743, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p61 (.cons p179 (.cons p743 .nil)))))) (by decide +kernel)
private theorem row23378 : Covered 23378 23379 :=
  one (certified_pair (j:=23378) (d:=405) p8745615917 p8745616727 (by decide +kernel))
private theorem p76722493 : Nat.Prime 76722493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (43, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 (.cons p1931 .nil)))))) (by decide +kernel)
private theorem p8746364203 : Nat.Prime 8746364203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (76722493, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p76722493 .nil)))) (by decide +kernel)
private theorem p8746364761 : Nat.Prime 8746364761 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (1163, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1163 (.cons p1279 .nil)))))) (by decide +kernel)
private theorem row23379 : Covered 23379 23380 :=
  one (certified_pair (j:=23379) (d:=279) p8746364203 p8746364761 (by decide +kernel))
private theorem p113041 : Nat.Prime 113041 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p8747112581 : Nat.Prime 8747112581 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 1), (53, 1), (73, 1), (113041, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p73 (.cons p113041 .nil))))) (by decide +kernel)
private theorem p52201 : Nat.Prime 52201 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p8747112767 : Nat.Prime 8747112767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11969, 1), (52201, 1)]) (.cons p2 (.cons p7 (.cons p11969 (.cons p52201 .nil)))) (by decide +kernel)
private theorem row23380 : Covered 23380 23381 :=
  one (certified_pair (j:=23380) (d:=93) p8747112581 p8747112767 (by decide +kernel))
private theorem p16693 : Nat.Prime 16693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 .nil)))) (by decide +kernel)
private theorem p166931 : Nat.Prime 166931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (16693, 1)]) (.cons p2 (.cons p5 (.cons p16693 .nil))) (by decide +kernel)
private theorem p1001587 : Nat.Prime 1001587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (166931, 1)]) (.cons p2 (.cons p3 (.cons p166931 .nil))) (by decide +kernel)
private theorem p8747860859 : Nat.Prime 8747860859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (397, 1), (1001587, 1)]) (.cons p2 (.cons p11 (.cons p397 (.cons p1001587 .nil)))) (by decide +kernel)
private theorem p27077 : Nat.Prime 27077 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (967, 1)]) (.cons p2 (.cons p7 (.cons p967 .nil))) (by decide +kernel)
private theorem p216617 : Nat.Prime 216617 :=
  certified_prime (a:=3) (f:=[(2, 3), (27077, 1)]) (.cons p2 (.cons p27077 .nil)) (by decide +kernel)
private theorem p1093482617 : Nat.Prime 1093482617 :=
  certified_prime (a:=3) (f:=[(2, 3), (631, 1), (216617, 1)]) (.cons p2 (.cons p631 (.cons p216617 .nil))) (by decide +kernel)
private theorem p8747860937 : Nat.Prime 8747860937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1093482617, 1)]) (.cons p2 (.cons p1093482617 .nil)) (by decide +kernel)
private theorem row23381 : Covered 23381 23382 :=
  one (certified_pair (j:=23381) (d:=39) p8747860859 p8747860937 (by decide +kernel))
private theorem p340201 : Nat.Prime 340201 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 5), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p8748608917 : Nat.Prime 8748608917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (2143, 1), (340201, 1)]) (.cons p2 (.cons p3 (.cons p2143 (.cons p340201 .nil)))) (by decide +kernel)
private theorem p6271 : Nat.Prime 6271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p8748609391 : Nat.Prime 8748609391 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (5167, 1), (6271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5167 (.cons p6271 .nil))))) (by decide +kernel)
private theorem row23382 : Covered 23382 23383 :=
  one (certified_pair (j:=23382) (d:=237) p8748608917 p8748609391 (by decide +kernel))
private theorem p8749357301 : Nat.Prime 8749357301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (101, 1), (463, 1), (1871, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p463 (.cons p1871 .nil))))) (by decide +kernel)
private theorem p145643 : Nat.Prime 145643 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (101, 1), (103, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p103 .nil)))) (by decide +kernel)
private theorem p8749357583 : Nat.Prime 8749357583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (613, 1), (145643, 1)]) (.cons p2 (.cons p7 (.cons p613 (.cons p145643 .nil)))) (by decide +kernel)
private theorem row23383 : Covered 23383 23384 :=
  one (certified_pair (j:=23383) (d:=141) p8749357301 p8749357583 (by decide +kernel))
private theorem p174583 : Nat.Prime 174583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (53, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1745831 : Nat.Prime 1745831 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (174583, 1)]) (.cons p2 (.cons p5 (.cons p174583 .nil))) (by decide +kernel)
private theorem p8750104973 : Nat.Prime 8750104973 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (7, 1), (179, 1), (1745831, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p1745831 .nil)))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p8750106551 : Nat.Prime 8750106551 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (17, 1), (43, 1), (53, 1), (4517, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 (.cons p53 (.cons p4517 .nil)))))) (by decide +kernel)
private theorem row23384 : Covered 23384 23385 :=
  one (certified_pair (j:=23384) (d:=789) p8750104973 p8750106551 (by decide +kernel))
private theorem p139367 : Nat.Prime 139367 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (4099, 1)]) (.cons p2 (.cons p17 (.cons p4099 .nil))) (by decide +kernel)
private theorem p8750853931 : Nat.Prime 8750853931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (23, 1), (139367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p23 (.cons p139367 .nil))))))) (by decide +kernel)
private theorem p29833 : Nat.Prime 29833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 .nil)))) (by decide +kernel)
private theorem p121539643 : Nat.Prime 121539643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (97, 1), (29833, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p29833 .nil))))) (by decide +kernel)
private theorem p8750854297 : Nat.Prime 8750854297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (121539643, 1)]) (.cons p2 (.cons p3 (.cons p121539643 .nil))) (by decide +kernel)
private theorem row23385 : Covered 23385 23386 :=
  one (certified_pair (j:=23385) (d:=183) p8750853931 p8750854297 (by decide +kernel))
private theorem p23531 : Nat.Prime 23531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p181 .nil)))) (by decide +kernel)
private theorem p185959 : Nat.Prime 185959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (10331, 1)]) (.cons p2 (.cons p3 (.cons p10331 .nil))) (by decide +kernel)
private theorem p8751602459 : Nat.Prime 8751602459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23531, 1), (185959, 1)]) (.cons p2 (.cons p23531 (.cons p185959 .nil))) (by decide +kernel)
private theorem p5160143 : Nat.Prime 5160143 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (8629, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p8629 .nil)))) (by decide +kernel)
private theorem p1093950317 : Nat.Prime 1093950317 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (5160143, 1)]) (.cons p2 (.cons p53 (.cons p5160143 .nil))) (by decide +kernel)
private theorem p8751602537 : Nat.Prime 8751602537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1093950317, 1)]) (.cons p2 (.cons p1093950317 .nil)) (by decide +kernel)
private theorem row23386 : Covered 23386 23387 :=
  one (certified_pair (j:=23386) (d:=39) p8751602459 p8751602537 (by decide +kernel))
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p230507 : Nat.Prime 230507 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (5011, 1)]) (.cons p2 (.cons p23 (.cons p5011 .nil))) (by decide +kernel)
private theorem p8752350791 : Nat.Prime 8752350791 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (3797, 1), (230507, 1)]) (.cons p2 (.cons p5 (.cons p3797 (.cons p230507 .nil)))) (by decide +kernel)
private theorem p11177 : Nat.Prime 11177 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (127, 1)]) (.cons p2 (.cons p11 (.cons p127 .nil))) (by decide +kernel)
private theorem p8752351037 : Nat.Prime 8752351037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (37, 2), (11177, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p37 (.cons p11177 .nil))))) (by decide +kernel)
private theorem row23387 : Covered 23387 23388 :=
  one (certified_pair (j:=23387) (d:=123) p8752350791 p8752351037 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p423961 : Nat.Prime 423961 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (3533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3533 .nil)))) (by decide +kernel)
private theorem p8753098807 : Nat.Prime 8753098807 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (37, 1), (423961, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 (.cons p423961 .nil))))) (by decide +kernel)
private theorem p8753099917 : Nat.Prime 8753099917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (37, 1), (673, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p673 (.cons p2663 .nil)))))) (by decide +kernel)
private theorem row23388 : Covered 23388 23389 :=
  one (certified_pair (j:=23388) (d:=555) p8753098807 p8753099917 (by decide +kernel))
private theorem p20773 : Nat.Prime 20773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p83093 : Nat.Prime 83093 :=
  certified_prime (a:=2) (f:=[(2, 2), (20773, 1)]) (.cons p2 (.cons p20773 .nil)) (by decide +kernel)
private theorem p8753847551 : Nat.Prime 8753847551 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 2), (7, 2), (43, 1), (83093, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p83093 .nil))))) (by decide +kernel)
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p524057 : Nat.Prime 524057 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (5039, 1)]) (.cons p2 (.cons p13 (.cons p5039 .nil))) (by decide +kernel)
private theorem p2188462033 : Nat.Prime 2188462033 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (29, 1), (524057, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p524057 .nil)))) (by decide +kernel)
private theorem p8753848133 : Nat.Prime 8753848133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2188462033, 1)]) (.cons p2 (.cons p2188462033 .nil)) (by decide +kernel)
private theorem row23389 : Covered 23389 23390 :=
  one (certified_pair (j:=23389) (d:=291) p8753847551 p8753848133 (by decide +kernel))
private theorem p5641 : Nat.Prime 5641 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p40841 : Nat.Prime 40841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p8754595079 : Nat.Prime 8754595079 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (19, 1), (5641, 1), (40841, 1)]) (.cons p2 (.cons p19 (.cons p5641 (.cons p40841 .nil)))) (by decide +kernel)
private theorem p52967 : Nat.Prime 52967 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (373, 1)]) (.cons p2 (.cons p71 (.cons p373 .nil))) (by decide +kernel)
private theorem p8754597629 : Nat.Prime 8754597629 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (5903, 1), (52967, 1)]) (.cons p2 (.cons p7 (.cons p5903 (.cons p52967 .nil)))) (by decide +kernel)
private theorem row23390 : Covered 23390 23391 :=
  one (certified_pair (j:=23390) (d:=1275) p8754595079 p8754597629 (by decide +kernel))
private theorem p2117887 : Nat.Prime 2117887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (103, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p103 (.cons p149 .nil))))) (by decide +kernel)
private theorem p8755344859 : Nat.Prime 8755344859 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (3, 1), (13, 1), (53, 1), (2117887, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p2117887 .nil))))) (by decide +kernel)
private theorem p8755344937 : Nat.Prime 8755344937 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (73, 1), (97, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 (.cons p97 (.cons p1321 .nil)))))) (by decide +kernel)
private theorem row23391 : Covered 23391 23392 :=
  one (certified_pair (j:=23391) (d:=39) p8755344859 p8755344937 (by decide +kernel))
private theorem p17291 : Nat.Prime 17291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p8756093237 : Nat.Prime 8756093237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (677, 1), (17291, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p677 (.cons p17291 .nil))))) (by decide +kernel)
private theorem p8756093711 : Nat.Prime 8756093711 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 3), (13, 1), (131, 1), (1499, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p131 (.cons p1499 .nil)))))) (by decide +kernel)
private theorem row23392 : Covered 23392 23393 :=
  one (certified_pair (j:=23392) (d:=237) p8756093237 p8756093711 (by decide +kernel))
private theorem p1569889 : Nat.Prime 1569889 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 3), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p8756840843 : Nat.Prime 8756840843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2789, 1), (1569889, 1)]) (.cons p2 (.cons p2789 (.cons p1569889 .nil))) (by decide +kernel)
private theorem p661393 : Nat.Prime 661393 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (1531, 1)]) (.cons p2 (.cons p3 (.cons p1531 .nil))) (by decide +kernel)
private theorem p8756843321 : Nat.Prime 8756843321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (331, 1), (661393, 1)]) (.cons p2 (.cons p5 (.cons p331 (.cons p661393 .nil)))) (by decide +kernel)
private theorem row23393 : Covered 23393 23394 :=
  one (certified_pair (j:=23393) (d:=1239) p8756840843 p8756843321 (by decide +kernel))
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p9397 : Nat.Prime 9397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p8757590533 : Nat.Prime 8757590533 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (2099, 1), (9397, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p2099 (.cons p9397 .nil))))) (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p43177 : Nat.Prime 43177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 .nil)))) (by decide +kernel)
private theorem p8757590911 : Nat.Prime 8757590911 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (6761, 1), (43177, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6761 (.cons p43177 .nil))))) (by decide +kernel)
private theorem row23394 : Covered 23394 23395 :=
  one (certified_pair (j:=23394) (d:=189) p8757590533 p8757590911 (by decide +kernel))
private theorem p11701 : Nat.Prime 11701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p547396183 : Nat.Prime 547396183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (113, 1), (11701, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p113 (.cons p11701 .nil))))) (by decide +kernel)
private theorem p8758338929 : Nat.Prime 8758338929 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (547396183, 1)]) (.cons p2 (.cons p547396183 .nil)) (by decide +kernel)
private theorem p32563 : Nat.Prime 32563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p8758339859 : Nat.Prime 8758339859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (181, 1), (743, 1), (32563, 1)]) (.cons p2 (.cons p181 (.cons p743 (.cons p32563 .nil)))) (by decide +kernel)
private theorem row23395 : Covered 23395 23396 :=
  one (certified_pair (j:=23395) (d:=465) p8758338929 p8758339859 (by decide +kernel))
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p43753 : Nat.Prime 43753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p1823 .nil))) (by decide +kernel)
private theorem p8759088083 : Nat.Prime 8759088083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (199, 1), (503, 1), (43753, 1)]) (.cons p2 (.cons p199 (.cons p503 (.cons p43753 .nil)))) (by decide +kernel)
private theorem p3024547 : Nat.Prime 3024547 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p31 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p8759088113 : Nat.Prime 8759088113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (181, 1), (3024547, 1)]) (.cons p2 (.cons p181 (.cons p3024547 .nil))) (by decide +kernel)
private theorem row23396 : Covered 23396 23397 :=
  one (certified_pair (j:=23396) (d:=15) p8759088083 p8759088113 (by decide +kernel))
private theorem p104283769 : Nat.Prime 104283769 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (29, 1), (269, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p269 (.cons p557 .nil))))) (by decide +kernel)
private theorem p8759836597 : Nat.Prime 8759836597 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (104283769, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p104283769 .nil)))) (by decide +kernel)
private theorem p32443841 : Nat.Prime 32443841 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (11, 1), (13, 1), (709, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p709 .nil))))) (by decide +kernel)
private theorem p8759837071 : Nat.Prime 8759837071 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (32443841, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p32443841 .nil)))) (by decide +kernel)
private theorem row23397 : Covered 23397 23398 :=
  one (certified_pair (j:=23397) (d:=237) p8759836597 p8759837071 (by decide +kernel))
private theorem p7717 : Nat.Prime 7717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p643 .nil))) (by decide +kernel)
private theorem p89393729 : Nat.Prime 89393729 :=
  certified_prime (a:=3) (f:=[(2, 6), (181, 1), (7717, 1)]) (.cons p2 (.cons p181 (.cons p7717 .nil))) (by decide +kernel)
private theorem p8760585443 : Nat.Prime 8760585443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (89393729, 1)]) (.cons p2 (.cons p7 (.cons p89393729 .nil))) (by decide +kernel)
private theorem p897601 : Nat.Prime 897601 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 1), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p8760585761 : Nat.Prime 8760585761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (61, 1), (897601, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p897601 .nil)))) (by decide +kernel)
private theorem row23398 : Covered 23398 23399 :=
  one (certified_pair (j:=23398) (d:=159) p8760585443 p8760585761 (by decide +kernel))
private theorem p63691 : Nat.Prime 63691 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p193 .nil))))) (by decide +kernel)
private theorem p8761333961 : Nat.Prime 8761333961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (181, 1), (63691, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p181 (.cons p63691 .nil))))) (by decide +kernel)
private theorem p8761334843 : Nat.Prime 8761334843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 2), (173, 1), (269, 1), (557, 1)]) (.cons p2 (.cons p13 (.cons p173 (.cons p269 (.cons p557 .nil))))) (by decide +kernel)
private theorem row23399 : Covered 23399 23400 :=
  one (certified_pair (j:=23399) (d:=441) p8761333961 p8761334843 (by decide +kernel))
private theorem p8762083189 : Nat.Prime 8762083189 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (61, 1), (167, 1), (229, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p167 (.cons p229 (.cons p313 .nil)))))) (by decide +kernel)
private theorem p8059 : Nat.Prime 8059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p8762083279 : Nat.Prime 8762083279 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (53, 1), (263, 1), (8059, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p263 (.cons p8059 .nil)))))) (by decide +kernel)
private theorem row23400 : Covered 23400 23401 :=
  one (certified_pair (j:=23400) (d:=45) p8762083189 p8762083279 (by decide +kernel))
private theorem p41809 : Nat.Prime 41809 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2190707983 : Nat.Prime 2190707983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (71, 1), (41809, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p71 (.cons p41809 .nil))))) (by decide +kernel)
private theorem p8762831933 : Nat.Prime 8762831933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2190707983, 1)]) (.cons p2 (.cons p2190707983 .nil)) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p14843 : Nat.Prime 14843 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (181, 1)]) (.cons p2 (.cons p41 (.cons p181 .nil))) (by decide +kernel)
private theorem p230600849 : Nat.Prime 230600849 :=
  certified_prime (a:=3) (f:=[(2, 4), (971, 1), (14843, 1)]) (.cons p2 (.cons p971 (.cons p14843 .nil))) (by decide +kernel)
private theorem p8762832263 : Nat.Prime 8762832263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (230600849, 1)]) (.cons p2 (.cons p19 (.cons p230600849 .nil))) (by decide +kernel)
private theorem row23401 : Covered 23401 23402 :=
  one (certified_pair (j:=23401) (d:=165) p8762831933 p8762832263 (by decide +kernel))
private theorem p686801 : Nat.Prime 686801 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p438179039 : Nat.Prime 438179039 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (29, 1), (686801, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p686801 .nil)))) (by decide +kernel)
private theorem p8763580781 : Nat.Prime 8763580781 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (438179039, 1)]) (.cons p2 (.cons p5 (.cons p438179039 .nil))) (by decide +kernel)
private theorem p72161 : Nat.Prime 72161 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p144323 : Nat.Prime 144323 :=
  certified_prime (a:=2) (f:=[(2, 1), (72161, 1)]) (.cons p2 (.cons p72161 .nil)) (by decide +kernel)
private theorem p8763581207 : Nat.Prime 8763581207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (97, 1), (313, 1), (144323, 1)]) (.cons p2 (.cons p97 (.cons p313 (.cons p144323 .nil)))) (by decide +kernel)
private theorem row23402 : Covered 23402 23403 :=
  one (certified_pair (j:=23402) (d:=213) p8763580781 p8763581207 (by decide +kernel))
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p10799 : Nat.Prime 10799 :=
  certified_prime (a:=19) (f:=[(2, 1), (5399, 1)]) (.cons p2 (.cons p5399 .nil)) (by decide +kernel)
private theorem p259177 : Nat.Prime 259177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (10799, 1)]) (.cons p2 (.cons p3 (.cons p10799 .nil))) (by decide +kernel)
private theorem p8764329433 : Nat.Prime 8764329433 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (1409, 1), (259177, 1)]) (.cons p2 (.cons p3 (.cons p1409 (.cons p259177 .nil)))) (by decide +kernel)
private theorem p8764330411 : Nat.Prime 8764330411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (11, 1), (29, 1), (107, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 (.cons p107 (.cons p317 .nil))))))) (by decide +kernel)
private theorem row23403 : Covered 23403 23404 :=
  one (certified_pair (j:=23403) (d:=489) p8764329433 p8764330411 (by decide +kernel))
private theorem p541991 : Nat.Prime 541991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (83, 1), (653, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p653 .nil)))) (by decide +kernel)
private theorem p8765078453 : Nat.Prime 8765078453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (311, 1), (541991, 1)]) (.cons p2 (.cons p13 (.cons p311 (.cons p541991 .nil)))) (by decide +kernel)
private theorem p1021571 : Nat.Prime 1021571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (37, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p251 .nil))))) (by decide +kernel)
private theorem p67423687 : Nat.Prime 67423687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1021571, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1021571 .nil)))) (by decide +kernel)
private theorem p8765079311 : Nat.Prime 8765079311 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (67423687, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p67423687 .nil)))) (by decide +kernel)
private theorem row23404 : Covered 23404 23405 :=
  one (certified_pair (j:=23404) (d:=429) p8765078453 p8765079311 (by decide +kernel))
private theorem p12451 : Nat.Prime 12451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p8765827727 : Nat.Prime 8765827727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (97, 1), (191, 1), (12451, 1)]) (.cons p2 (.cons p19 (.cons p97 (.cons p191 (.cons p12451 .nil))))) (by decide +kernel)
private theorem p68483 : Nat.Prime 68483 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (353, 1)]) (.cons p2 (.cons p97 (.cons p353 .nil))) (by decide +kernel)
private theorem p2191457 : Nat.Prime 2191457 :=
  certified_prime (a:=3) (f:=[(2, 5), (68483, 1)]) (.cons p2 (.cons p68483 .nil)) (by decide +kernel)
private theorem p438291401 : Nat.Prime 438291401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (2191457, 1)]) (.cons p2 (.cons p5 (.cons p2191457 .nil))) (by decide +kernel)
private theorem p8765828021 : Nat.Prime 8765828021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (438291401, 1)]) (.cons p2 (.cons p5 (.cons p438291401 .nil))) (by decide +kernel)
private theorem row23405 : Covered 23405 23406 :=
  one (certified_pair (j:=23405) (d:=147) p8765827727 p8765828021 (by decide +kernel))
private theorem p21803 : Nat.Prime 21803 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (991, 1)]) (.cons p2 (.cons p11 (.cons p991 .nil))) (by decide +kernel)
private theorem p43607 : Nat.Prime 43607 :=
  certified_prime (a:=5) (f:=[(2, 1), (21803, 1)]) (.cons p2 (.cons p21803 .nil)) (by decide +kernel)
private theorem p8766576853 : Nat.Prime 8766576853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (1523, 1), (43607, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1523 (.cons p43607 .nil))))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p8766576943 : Nat.Prime 8766576943 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (419, 1), (1237, 1), (2819, 1)]) (.cons p2 (.cons p3 (.cons p419 (.cons p1237 (.cons p2819 .nil))))) (by decide +kernel)
private theorem row23406 : Covered 23406 23407 :=
  one (certified_pair (j:=23406) (d:=45) p8766576853 p8766576943 (by decide +kernel))
private theorem p35899 : Nat.Prime 35899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p193 .nil)))) (by decide +kernel)
private theorem p8767325579 : Nat.Prime 8767325579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (653, 1), (35899, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p653 (.cons p35899 .nil))))) (by decide +kernel)
private theorem p656237 : Nat.Prime 656237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (1019, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p1095915791 : Nat.Prime 1095915791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (167, 1), (656237, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p656237 .nil)))) (by decide +kernel)
private theorem p8767326329 : Nat.Prime 8767326329 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1095915791, 1)]) (.cons p2 (.cons p1095915791 .nil)) (by decide +kernel)
private theorem row23407 : Covered 23407 23408 :=
  one (certified_pair (j:=23407) (d:=375) p8767325579 p8767326329 (by decide +kernel))
private theorem p1307497 : Nat.Prime 1307497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (157, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p347 .nil)))) (by decide +kernel)
private theorem p8768074883 : Nat.Prime 8768074883 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (479, 1), (1307497, 1)]) (.cons p2 (.cons p7 (.cons p479 (.cons p1307497 .nil)))) (by decide +kernel)
private theorem p7297 : Nat.Prime 7297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p8768075201 : Nat.Prime 8768075201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 2), (751, 1), (7297, 1)]) (.cons p2 (.cons p5 (.cons p751 (.cons p7297 .nil)))) (by decide +kernel)
private theorem row23408 : Covered 23408 23409 :=
  one (certified_pair (j:=23408) (d:=159) p8768074883 p8768075201 (by decide +kernel))
private theorem p31771 : Nat.Prime 31771 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p353 .nil)))) (by decide +kernel)
private theorem p317711 : Nat.Prime 317711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (31771, 1)]) (.cons p2 (.cons p5 (.cons p31771 .nil))) (by decide +kernel)
private theorem p29229413 : Nat.Prime 29229413 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (317711, 1)]) (.cons p2 (.cons p23 (.cons p317711 .nil))) (by decide +kernel)
private theorem p8768823901 : Nat.Prime 8768823901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (29229413, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29229413 .nil)))) (by decide +kernel)
private theorem p6791 : Nat.Prime 6791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p8768824423 : Nat.Prime 8768824423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (307, 1), (701, 1), (6791, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p701 (.cons p6791 .nil))))) (by decide +kernel)
private theorem row23409 : Covered 23409 23410 :=
  one (certified_pair (j:=23409) (d:=261) p8768823901 p8768824423 (by decide +kernel))
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p52957 : Nat.Prime 52957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (1471, 1)]) (.cons p2 (.cons p3 (.cons p1471 .nil))) (by decide +kernel)
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p41399 : Nat.Prime 41399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2957, 1)]) (.cons p2 (.cons p7 (.cons p2957 .nil))) (by decide +kernel)
private theorem p82799 : Nat.Prime 82799 :=
  certified_prime (a:=13) (f:=[(2, 1), (41399, 1)]) (.cons p2 (.cons p41399 .nil)) (by decide +kernel)
private theorem p8769573287 : Nat.Prime 8769573287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (52957, 1), (82799, 1)]) (.cons p2 (.cons p52957 (.cons p82799 .nil))) (by decide +kernel)
private theorem p39861697 : Nat.Prime 39861697 :=
  certified_prime (a:=15) (f:=[(2, 6), (3, 1), (7, 2), (19, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p223 .nil))))) (by decide +kernel)
private theorem p8769573341 : Nat.Prime 8769573341 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (39861697, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p39861697 .nil)))) (by decide +kernel)
private theorem row23410 : Covered 23410 23411 :=
  one (certified_pair (j:=23410) (d:=27) p8769573287 p8769573341 (by decide +kernel))
private theorem p75606227 : Nat.Prime 75606227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3253, 1), (11621, 1)]) (.cons p2 (.cons p3253 (.cons p11621 .nil))) (by decide +kernel)
private theorem p8770322333 : Nat.Prime 8770322333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (75606227, 1)]) (.cons p2 (.cons p29 (.cons p75606227 .nil))) (by decide +kernel)
private theorem p21713 : Nat.Prime 21713 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (59, 1)]) (.cons p2 (.cons p23 (.cons p59 .nil))) (by decide +kernel)
private theorem p1172503 : Nat.Prime 1172503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (21713, 1)]) (.cons p2 (.cons p3 (.cons p21713 .nil))) (by decide +kernel)
private theorem p39865103 : Nat.Prime 39865103 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1172503, 1)]) (.cons p2 (.cons p17 (.cons p1172503 .nil))) (by decide +kernel)
private theorem p4385161331 : Nat.Prime 4385161331 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (39865103, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p39865103 .nil)))) (by decide +kernel)
private theorem p8770322663 : Nat.Prime 8770322663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4385161331, 1)]) (.cons p2 (.cons p4385161331 .nil)) (by decide +kernel)
private theorem row23411 : Covered 23411 23412 :=
  one (certified_pair (j:=23411) (d:=165) p8770322333 p8770322663 (by decide +kernel))
private theorem p292369057 : Nat.Prime 292369057 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (223, 1), (1951, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p223 (.cons p1951 .nil))))) (by decide +kernel)
private theorem p8771071711 : Nat.Prime 8771071711 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (292369057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p292369057 .nil)))) (by decide +kernel)
private theorem p8771071717 : Nat.Prime 8771071717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 4), (11, 4), (43, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem row23412 : Covered 23412 23413 :=
  one (certified_pair (j:=23412) (d:=3) p8771071711 p8771071717 (by decide +kernel))
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p10357 : Nat.Prime 10357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p8771819723 : Nat.Prime 8771819723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (73, 1), (5801, 1), (10357, 1)]) (.cons p2 (.cons p73 (.cons p5801 (.cons p10357 .nil)))) (by decide +kernel)
private theorem p492799 : Nat.Prime 492799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (3571, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3571 .nil)))) (by decide +kernel)
private theorem p8771822201 : Nat.Prime 8771822201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (89, 1), (492799, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p492799 .nil)))) (by decide +kernel)
private theorem row23413 : Covered 23413 23414 :=
  one (certified_pair (j:=23413) (d:=1239) p8771819723 p8771822201 (by decide +kernel))
private theorem p17405893 : Nat.Prime 17405893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (17, 2), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p239 .nil))))) (by decide +kernel)
private theorem p2193142519 : Nat.Prime 2193142519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17405893, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17405893 .nil)))) (by decide +kernel)
private theorem p8772570077 : Nat.Prime 8772570077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2193142519, 1)]) (.cons p2 (.cons p2193142519 .nil)) (by decide +kernel)
private theorem p8772570407 : Nat.Prime 8772570407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 1), (283, 1), (443, 1), (593, 1)]) (.cons p2 (.cons p59 (.cons p283 (.cons p443 (.cons p593 .nil))))) (by decide +kernel)
private theorem row23414 : Covered 23414 23415 :=
  one (certified_pair (j:=23414) (d:=165) p8772570077 p8772570407 (by decide +kernel))
private theorem p1282649 : Nat.Prime 1282649 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (2393, 1)]) (.cons p2 (.cons p67 (.cons p2393 .nil))) (by decide +kernel)
private theorem p48740663 : Nat.Prime 48740663 :=
  certified_prime (a:=10) (f:=[(2, 1), (19, 1), (1282649, 1)]) (.cons p2 (.cons p19 (.cons p1282649 .nil))) (by decide +kernel)
private theorem p97481327 : Nat.Prime 97481327 :=
  certified_prime (a:=5) (f:=[(2, 1), (48740663, 1)]) (.cons p2 (.cons p48740663 .nil)) (by decide +kernel)
private theorem p8773319431 : Nat.Prime 8773319431 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (97481327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97481327 .nil)))) (by decide +kernel)
private theorem p105667 : Nat.Prime 105667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1601 .nil)))) (by decide +kernel)
private theorem p8773319677 : Nat.Prime 8773319677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (17, 1), (37, 1), (105667, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p37 (.cons p105667 .nil)))))) (by decide +kernel)
private theorem row23415 : Covered 23415 23416 :=
  one (certified_pair (j:=23415) (d:=123) p8773319431 p8773319677 (by decide +kernel))
private theorem p7243 : Nat.Prime 7243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p8774068799 : Nat.Prime 8774068799 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (11, 1), (17, 1), (41, 1), (79, 1), (7243, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p41 (.cons p79 (.cons p7243 .nil)))))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p50599 : Nat.Prime 50599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p8774068997 : Nat.Prime 8774068997 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (7, 1), (11, 1), (563, 1), (50599, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p563 (.cons p50599 .nil))))) (by decide +kernel)
private theorem row23416 : Covered 23416 23417 :=
  one (certified_pair (j:=23416) (d:=99) p8774068799 p8774068997 (by decide +kernel))
private theorem p6781 : Nat.Prime 6781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p129403 : Nat.Prime 129403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p79 .nil))))) (by decide +kernel)
private theorem p8774817431 : Nat.Prime 8774817431 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (6781, 1), (129403, 1)]) (.cons p2 (.cons p5 (.cons p6781 (.cons p129403 .nil)))) (by decide +kernel)
private theorem p15937 : Nat.Prime 15937 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p254993 : Nat.Prime 254993 :=
  certified_prime (a:=3) (f:=[(2, 4), (15937, 1)]) (.cons p2 (.cons p15937 .nil)) (by decide +kernel)
private theorem p8774819117 : Nat.Prime 8774819117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (1229, 1), (254993, 1)]) (.cons p2 (.cons p7 (.cons p1229 (.cons p254993 .nil)))) (by decide +kernel)
private theorem row23417 : Covered 23417 23418 :=
  one (certified_pair (j:=23417) (d:=843) p8774817431 p8774819117 (by decide +kernel))
private theorem p75217 : Nat.Prime 75217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p1567 .nil))) (by decide +kernel)
private theorem p8775567391 : Nat.Prime 8775567391 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3889, 1), (75217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3889 (.cons p75217 .nil))))) (by decide +kernel)
private theorem p71971 : Nat.Prime 71971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2399 .nil)))) (by decide +kernel)
private theorem p8775567973 : Nat.Prime 8775567973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (1129, 1), (71971, 1)]) (.cons p2 (.cons p3 (.cons p1129 (.cons p71971 .nil)))) (by decide +kernel)
private theorem row23418 : Covered 23418 23419 :=
  one (certified_pair (j:=23418) (d:=291) p8775567391 p8775567973 (by decide +kernel))
private theorem p78607 : Nat.Prime 78607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p397 .nil)))) (by decide +kernel)
private theorem p3773137 : Nat.Prime 3773137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (78607, 1)]) (.cons p2 (.cons p3 (.cons p78607 .nil))) (by decide +kernel)
private theorem p8776316663 : Nat.Prime 8776316663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1163, 1), (3773137, 1)]) (.cons p2 (.cons p1163 (.cons p3773137 .nil))) (by decide +kernel)
private theorem p17971 : Nat.Prime 17971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p599 .nil)))) (by decide +kernel)
private theorem p438815879 : Nat.Prime 438815879 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (421, 1), (17971, 1)]) (.cons p2 (.cons p29 (.cons p421 (.cons p17971 .nil)))) (by decide +kernel)
private theorem p8776317581 : Nat.Prime 8776317581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (438815879, 1)]) (.cons p2 (.cons p5 (.cons p438815879 .nil))) (by decide +kernel)
private theorem row23419 : Covered 23419 23420 :=
  one (certified_pair (j:=23419) (d:=459) p8776316663 p8776317581 (by decide +kernel))
private theorem p219426637 : Nat.Prime 219426637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (71, 1), (1801, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p71 (.cons p1801 .nil)))))) (by decide +kernel)
private theorem p8777065481 : Nat.Prime 8777065481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (219426637, 1)]) (.cons p2 (.cons p5 (.cons p219426637 .nil))) (by decide +kernel)
private theorem p663823 : Nat.Prime 663823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (19, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p647 .nil)))) (by decide +kernel)
private theorem p8777067707 : Nat.Prime 8777067707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (601, 1), (663823, 1)]) (.cons p2 (.cons p11 (.cons p601 (.cons p663823 .nil)))) (by decide +kernel)
private theorem row23420 : Covered 23420 23421 :=
  one (certified_pair (j:=23420) (d:=1113) p8777065481 p8777067707 (by decide +kernel))
private theorem p57221 : Nat.Prime 57221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2861, 1)]) (.cons p2 (.cons p5 (.cons p2861 .nil))) (by decide +kernel)
private theorem p8777815843 : Nat.Prime 8777815843 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (691, 1), (57221, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p691 (.cons p57221 .nil))))) (by decide +kernel)
private theorem p354401 : Nat.Prime 354401 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (443, 1)]) (.cons p2 (.cons p5 (.cons p443 .nil))) (by decide +kernel)
private theorem p708803 : Nat.Prime 708803 :=
  certified_prime (a:=2) (f:=[(2, 1), (354401, 1)]) (.cons p2 (.cons p354401 .nil)) (by decide +kernel)
private theorem p8777816353 : Nat.Prime 8777816353 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 2), (43, 1), (708803, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p708803 .nil)))) (by decide +kernel)
private theorem row23421 : Covered 23421 23422 :=
  one (certified_pair (j:=23421) (d:=255) p8777815843 p8777816353 (by decide +kernel))
private theorem p5333 : Nat.Prime 5333 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p426641 : Nat.Prime 426641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (5333, 1)]) (.cons p2 (.cons p5 (.cons p5333 .nil))) (by decide +kernel)
private theorem p8778565217 : Nat.Prime 8778565217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (643, 1), (426641, 1)]) (.cons p2 (.cons p643 (.cons p426641 .nil))) (by decide +kernel)
private theorem p15307 : Nat.Prime 15307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p2551 .nil))) (by decide +kernel)
private theorem p5663591 : Nat.Prime 5663591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (37, 1), (15307, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p15307 .nil)))) (by decide +kernel)
private theorem p8778566051 : Nat.Prime 8778566051 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 2), (31, 1), (5663591, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p5663591 .nil)))) (by decide +kernel)
private theorem row23422 : Covered 23422 23423 :=
  one (certified_pair (j:=23422) (d:=417) p8778565217 p8778566051 (by decide +kernel))
private theorem p217849 : Nat.Prime 217849 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (29, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p313 .nil)))) (by decide +kernel)
private theorem p8779314701 : Nat.Prime 8779314701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (31, 1), (217849, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 (.cons p217849 .nil))))) (by decide +kernel)
private theorem p10184821 : Nat.Prime 10184821 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (199, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 (.cons p853 .nil))))) (by decide +kernel)
private theorem p8779315703 : Nat.Prime 8779315703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (431, 1), (10184821, 1)]) (.cons p2 (.cons p431 (.cons p10184821 .nil))) (by decide +kernel)
private theorem row23423 : Covered 23423 23424 :=
  one (certified_pair (j:=23423) (d:=501) p8779314701 p8779315703 (by decide +kernel))
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p91459 : Nat.Prime 91459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5081, 1)]) (.cons p2 (.cons p3 (.cons p5081 .nil))) (by decide +kernel)
private theorem p146334401 : Nat.Prime 146334401 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 2), (91459, 1)]) (.cons p2 (.cons p5 (.cons p91459 .nil))) (by decide +kernel)
private theorem p8780064061 : Nat.Prime 8780064061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (146334401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p146334401 .nil)))) (by decide +kernel)
private theorem p8780065543 : Nat.Prime 8780065543 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (53, 1), (101, 1), (293, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p101 (.cons p293 (.cons p311 .nil)))))) (by decide +kernel)
private theorem row23424 : Covered 23424 23425 :=
  one (certified_pair (j:=23424) (d:=741) p8780064061 p8780065543 (by decide +kernel))
private theorem p1650529 : Nat.Prime 1650529 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p521 .nil)))) (by decide +kernel)
private theorem p8780814281 : Nat.Prime 8780814281 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (19, 1), (1650529, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p1650529 .nil))))) (by decide +kernel)
private theorem p57768517 : Nat.Prime 57768517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (17, 1), (53, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p53 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p4390407293 : Nat.Prime 4390407293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (57768517, 1)]) (.cons p2 (.cons p19 (.cons p57768517 .nil))) (by decide +kernel)
private theorem p8780814587 : Nat.Prime 8780814587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4390407293, 1)]) (.cons p2 (.cons p4390407293 .nil)) (by decide +kernel)
private theorem row23425 : Covered 23425 23426 :=
  one (certified_pair (j:=23425) (d:=153) p8780814281 p8780814587 (by decide +kernel))
private theorem p541537 : Nat.Prime 541537 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (5641, 1)]) (.cons p2 (.cons p3 (.cons p5641 .nil))) (by decide +kernel)
private theorem p8781563993 : Nat.Prime 8781563993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (2027, 1), (541537, 1)]) (.cons p2 (.cons p2027 (.cons p541537 .nil))) (by decide +kernel)
private theorem p9402103 : Nat.Prime 9402103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (157, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p1109 .nil)))) (by decide +kernel)
private theorem p8781564203 : Nat.Prime 8781564203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (467, 1), (9402103, 1)]) (.cons p2 (.cons p467 (.cons p9402103 .nil))) (by decide +kernel)
private theorem row23426 : Covered 23426 23427 :=
  one (certified_pair (j:=23426) (d:=105) p8781563993 p8781564203 (by decide +kernel))
private theorem p1463718871 : Nat.Prime 1463718871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (17, 1), (347, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p347 (.cons p919 .nil)))))) (by decide +kernel)
private theorem p8782313227 : Nat.Prime 8782313227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1463718871, 1)]) (.cons p2 (.cons p3 (.cons p1463718871 .nil))) (by decide +kernel)
private theorem p217169 : Nat.Prime 217169 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (277, 1)]) (.cons p2 (.cons p7 (.cons p277 .nil))) (by decide +kernel)
private theorem p8782314361 : Nat.Prime 8782314361 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (337, 1), (217169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 (.cons p217169 .nil))))) (by decide +kernel)
private theorem row23427 : Covered 23427 23428 :=
  one (certified_pair (j:=23427) (d:=567) p8782313227 p8782314361 (by decide +kernel))
private theorem p30710011 : Nat.Prime 30710011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (113, 1), (9059, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p9059 .nil))))) (by decide +kernel)
private theorem p8783063147 : Nat.Prime 8783063147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (30710011, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p30710011 .nil)))) (by decide +kernel)
private theorem p144763 : Nat.Prime 144763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1049 .nil)))) (by decide +kernel)
private theorem p3474313 : Nat.Prime 3474313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (144763, 1)]) (.cons p2 (.cons p3 (.cons p144763 .nil))) (by decide +kernel)
private theorem p13897253 : Nat.Prime 13897253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3474313, 1)]) (.cons p2 (.cons p3474313 .nil)) (by decide +kernel)
private theorem p8783063897 : Nat.Prime 8783063897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (79, 1), (13897253, 1)]) (.cons p2 (.cons p79 (.cons p13897253 .nil))) (by decide +kernel)
private theorem row23428 : Covered 23428 23429 :=
  one (certified_pair (j:=23428) (d:=375) p8783063147 p8783063897 (by decide +kernel))
private theorem p50777 : Nat.Prime 50777 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (577, 1)]) (.cons p2 (.cons p11 (.cons p577 .nil))) (by decide +kernel)
private theorem p8783811677 : Nat.Prime 8783811677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (59, 1), (733, 1), (50777, 1)]) (.cons p2 (.cons p59 (.cons p733 (.cons p50777 .nil)))) (by decide +kernel)
private theorem p69389 : Nat.Prime 69389 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p57037759 : Nat.Prime 57037759 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (137, 1), (69389, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p69389 .nil)))) (by decide +kernel)
private theorem p8783814887 : Nat.Prime 8783814887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (57037759, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p57037759 .nil)))) (by decide +kernel)
private theorem row23429 : Covered 23429 23430 :=
  one (certified_pair (j:=23429) (d:=1605) p8783811677 p8783814887 (by decide +kernel))
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p9067 : Nat.Prime 9067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p8784562951 : Nat.Prime 8784562951 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (2153, 1), (9067, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2153 (.cons p9067 .nil))))) (by decide +kernel)
private theorem p20334637 : Nat.Prime 20334637 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (19, 1), (31, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p31 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p732046933 : Nat.Prime 732046933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (20334637, 1)]) (.cons p2 (.cons p3 (.cons p20334637 .nil))) (by decide +kernel)
private theorem p8784563197 : Nat.Prime 8784563197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (732046933, 1)]) (.cons p2 (.cons p3 (.cons p732046933 .nil))) (by decide +kernel)
private theorem row23430 : Covered 23430 23431 :=
  one (certified_pair (j:=23430) (d:=123) p8784562951 p8784563197 (by decide +kernel))
private theorem p8785312313 : Nat.Prime 8785312313 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (7, 2), (73, 1), (337, 1), (911, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p337 (.cons p911 .nil))))) (by decide +kernel)
private theorem p67307 : Nat.Prime 67307 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (461, 1)]) (.cons p2 (.cons p73 (.cons p461 .nil))) (by decide +kernel)
private theorem p8785313483 : Nat.Prime 8785313483 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (11, 1), (17, 1), (349, 1), (67307, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p349 (.cons p67307 .nil))))) (by decide +kernel)
private theorem row23431 : Covered 23431 23432 :=
  one (certified_pair (j:=23431) (d:=585) p8785312313 p8785313483 (by decide +kernel))
private theorem p112067 : Nat.Prime 112067 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (409, 1)]) (.cons p2 (.cons p137 (.cons p409 .nil))) (by decide +kernel)
private theorem p896537 : Nat.Prime 896537 :=
  certified_prime (a:=3) (f:=[(2, 3), (112067, 1)]) (.cons p2 (.cons p112067 .nil)) (by decide +kernel)
private theorem p8786062601 : Nat.Prime 8786062601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (7, 2), (896537, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p896537 .nil)))) (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p113809 : Nat.Prime 113809 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (2371, 1)]) (.cons p2 (.cons p3 (.cons p2371 .nil))) (by decide +kernel)
private theorem p1138091 : Nat.Prime 1138091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (113809, 1)]) (.cons p2 (.cons p5 (.cons p113809 .nil))) (by decide +kernel)
private theorem p22761821 : Nat.Prime 22761821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1138091, 1)]) (.cons p2 (.cons p5 (.cons p1138091 .nil))) (by decide +kernel)
private theorem p8786062907 : Nat.Prime 8786062907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (193, 1), (22761821, 1)]) (.cons p2 (.cons p193 (.cons p22761821 .nil))) (by decide +kernel)
private theorem row23432 : Covered 23432 23433 :=
  one (certified_pair (j:=23432) (d:=153) p8786062601 p8786062907 (by decide +kernel))
private theorem p8786812393 : Nat.Prime 8786812393 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (37, 1), (587, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p587 (.cons p1873 .nil))))) (by decide +kernel)
private theorem p8093 : Nat.Prime 8093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p36191 : Nat.Prime 36191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p8786812891 : Nat.Prime 8786812891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (8093, 1), (36191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8093 (.cons p36191 .nil))))) (by decide +kernel)
private theorem row23433 : Covered 23433 23434 :=
  one (certified_pair (j:=23433) (d:=249) p8786812393 p8786812891 (by decide +kernel))
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p35433719 : Nat.Prime 35433719 :=
  certified_prime (a:=17) (f:=[(2, 1), (3461, 1), (5119, 1)]) (.cons p2 (.cons p3461 (.cons p5119 .nil))) (by decide +kernel)
private theorem p8787562313 : Nat.Prime 8787562313 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (31, 1), (35433719, 1)]) (.cons p2 (.cons p31 (.cons p35433719 .nil))) (by decide +kernel)
private theorem p32561 : Nat.Prime 32561 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p67596637 : Nat.Prime 67596637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (173, 1), (32561, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p32561 .nil)))) (by decide +kernel)
private theorem p8787562811 : Nat.Prime 8787562811 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (67596637, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p67596637 .nil)))) (by decide +kernel)
private theorem row23434 : Covered 23434 23435 :=
  one (certified_pair (j:=23434) (d:=249) p8787562313 p8787562811 (by decide +kernel))
private theorem p1323541 : Nat.Prime 1323541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p43 .nil))))) (by decide +kernel)
private theorem p8788312241 : Nat.Prime 8788312241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (83, 1), (1323541, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p1323541 .nil)))) (by decide +kernel)
private theorem p211583 : Nat.Prime 211583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (17, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p127 .nil)))) (by decide +kernel)
private theorem p6770657 : Nat.Prime 6770657 :=
  certified_prime (a:=3) (f:=[(2, 5), (211583, 1)]) (.cons p2 (.cons p211583 .nil)) (by decide +kernel)
private theorem p8788312787 : Nat.Prime 8788312787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (59, 1), (6770657, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p6770657 .nil)))) (by decide +kernel)
private theorem row23435 : Covered 23435 23436 :=
  one (certified_pair (j:=23435) (d:=273) p8788312241 p8788312787 (by decide +kernel))
private theorem p30367 : Nat.Prime 30367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 .nil)))) (by decide +kernel)
private theorem p5405327 : Nat.Prime 5405327 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (30367, 1)]) (.cons p2 (.cons p89 (.cons p30367 .nil))) (by decide +kernel)
private theorem p8789061703 : Nat.Prime 8789061703 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (271, 1), (5405327, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p5405327 .nil)))) (by decide +kernel)
private theorem p48383 : Nat.Prime 48383 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1423, 1)]) (.cons p2 (.cons p17 (.cons p1423 .nil))) (by decide +kernel)
private theorem p8418643 : Nat.Prime 8418643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (48383, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p48383 .nil)))) (by decide +kernel)
private theorem p8789063293 : Nat.Prime 8789063293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (8418643, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p8418643 .nil)))) (by decide +kernel)
private theorem row23436 : Covered 23436 23437 :=
  one (certified_pair (j:=23436) (d:=795) p8789061703 p8789063293 (by decide +kernel))
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p1145999 : Nat.Prime 1145999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (3559, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p3559 .nil)))) (by decide +kernel)
private theorem p8789812331 : Nat.Prime 8789812331 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (59, 1), (1145999, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p59 (.cons p1145999 .nil))))) (by decide +kernel)
private theorem p9677 : Nat.Prime 9677 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (59, 1)]) (.cons p2 (.cons p41 (.cons p59 .nil))) (by decide +kernel)
private theorem p156960941 : Nat.Prime 156960941 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (811, 1), (9677, 1)]) (.cons p2 (.cons p5 (.cons p811 (.cons p9677 .nil)))) (by decide +kernel)
private theorem p8789812697 : Nat.Prime 8789812697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (156960941, 1)]) (.cons p2 (.cons p7 (.cons p156960941 .nil))) (by decide +kernel)
private theorem row23437 : Covered 23437 23438 :=
  one (certified_pair (j:=23437) (d:=183) p8789812331 p8789812697 (by decide +kernel))
private theorem p70891633 : Nat.Prime 70891633 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (7, 2), (17, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p197 .nil))))) (by decide +kernel)
private theorem p8790562493 : Nat.Prime 8790562493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (70891633, 1)]) (.cons p2 (.cons p31 (.cons p70891633 .nil))) (by decide +kernel)
private theorem p75833 : Nat.Prime 75833 :=
  certified_prime (a:=3) (f:=[(2, 3), (9479, 1)]) (.cons p2 (.cons p9479 .nil)) (by decide +kernel)
private theorem p6976637 : Nat.Prime 6976637 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (75833, 1)]) (.cons p2 (.cons p23 (.cons p75833 .nil))) (by decide +kernel)
private theorem p879056263 : Nat.Prime 879056263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (6976637, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6976637 .nil)))) (by decide +kernel)
private theorem p8790562631 : Nat.Prime 8790562631 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (879056263, 1)]) (.cons p2 (.cons p5 (.cons p879056263 .nil))) (by decide +kernel)
private theorem row23438 : Covered 23438 23439 :=
  one (certified_pair (j:=23438) (d:=69) p8790562493 p8790562631 (by decide +kernel))
private theorem p468121 : Nat.Prime 468121 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (47, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p83 .nil))))) (by decide +kernel)
private theorem p8791312381 : Nat.Prime 8791312381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (313, 1), (468121, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 (.cons p468121 .nil))))) (by decide +kernel)
private theorem p14507117 : Nat.Prime 14507117 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (227, 1), (1229, 1)]) (.cons p2 (.cons p13 (.cons p227 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p8791312903 : Nat.Prime 8791312903 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (101, 1), (14507117, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p14507117 .nil)))) (by decide +kernel)
private theorem row23439 : Covered 23439 23440 :=
  one (certified_pair (j:=23439) (d:=261) p8791312381 p8791312903 (by decide +kernel))
private theorem p308927 : Nat.Prime 308927 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (1861, 1)]) (.cons p2 (.cons p83 (.cons p1861 .nil))) (by decide +kernel)
private theorem p8792062421 : Nat.Prime 8792062421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (1423, 1), (308927, 1)]) (.cons p2 (.cons p5 (.cons p1423 (.cons p308927 .nil)))) (by decide +kernel)
private theorem p59123 : Nat.Prime 59123 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4396031543 : Nat.Prime 4396031543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (47, 1), (113, 1), (59123, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p113 (.cons p59123 .nil))))) (by decide +kernel)
private theorem p8792063087 : Nat.Prime 8792063087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4396031543, 1)]) (.cons p2 (.cons p4396031543 .nil)) (by decide +kernel)
private theorem row23440 : Covered 23440 23441 :=
  one (certified_pair (j:=23440) (d:=333) p8792062421 p8792063087 (by decide +kernel))
private theorem p2618467 : Nat.Prime 2618467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (103, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 (.cons p223 .nil))))) (by decide +kernel)
private theorem p8792812187 : Nat.Prime 8792812187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (73, 1), (2618467, 1)]) (.cons p2 (.cons p23 (.cons p73 (.cons p2618467 .nil)))) (by decide +kernel)
private theorem p59009 : Nat.Prime 59009 :=
  certified_prime (a:=3) (f:=[(2, 7), (461, 1)]) (.cons p2 (.cons p461 .nil)) (by decide +kernel)
private theorem p16404503 : Nat.Prime 16404503 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (59009, 1)]) (.cons p2 (.cons p139 (.cons p59009 .nil))) (by decide +kernel)
private theorem p8792813609 : Nat.Prime 8792813609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (67, 1), (16404503, 1)]) (.cons p2 (.cons p67 (.cons p16404503 .nil))) (by decide +kernel)
private theorem row23441 : Covered 23441 23442 :=
  one (certified_pair (j:=23441) (d:=711) p8792812187 p8792813609 (by decide +kernel))
private theorem p14479 : Nat.Prime 14479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p127 .nil)))) (by decide +kernel)
private theorem p3098507 : Nat.Prime 3098507 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (14479, 1)]) (.cons p2 (.cons p107 (.cons p14479 .nil))) (by decide +kernel)
private theorem p8793562867 : Nat.Prime 8793562867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (43, 1), (3098507, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p3098507 .nil))))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p8793563281 : Nat.Prime 8793563281 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (19, 1), (29, 2), (2293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p2293 .nil)))))) (by decide +kernel)
private theorem row23442 : Covered 23442 23443 :=
  one (certified_pair (j:=23442) (d:=207) p8793562867 p8793563281 (by decide +kernel))
private theorem p15121 : Nat.Prime 15121 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p145399 : Nat.Prime 145399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2203 .nil)))) (by decide +kernel)
private theorem p8794313117 : Nat.Prime 8794313117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (15121, 1), (145399, 1)]) (.cons p2 (.cons p15121 (.cons p145399 .nil))) (by decide +kernel)
private theorem p8291 : Nat.Prime 8291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p829 .nil))) (by decide +kernel)
private theorem p530353 : Nat.Prime 530353 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p127 .nil)))) (by decide +kernel)
private theorem p8794313447 : Nat.Prime 8794313447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (8291, 1), (530353, 1)]) (.cons p2 (.cons p8291 (.cons p530353 .nil))) (by decide +kernel)
private theorem row23443 : Covered 23443 23444 :=
  one (certified_pair (j:=23443) (d:=165) p8794313117 p8794313447 (by decide +kernel))
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p57073 : Nat.Prime 57073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 .nil)))) (by decide +kernel)
private theorem p8795063447 : Nat.Prime 8795063447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (5927, 1), (57073, 1)]) (.cons p2 (.cons p13 (.cons p5927 (.cons p57073 .nil)))) (by decide +kernel)
private theorem p956401 : Nat.Prime 956401 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 2), (797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p797 .nil)))) (by decide +kernel)
private theorem p8795063597 : Nat.Prime 8795063597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (19, 1), (956401, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p956401 .nil)))) (by decide +kernel)
private theorem row23444 : Covered 23444 23445 :=
  one (certified_pair (j:=23444) (d:=75) p8795063447 p8795063597 (by decide +kernel))
private theorem p185027 : Nat.Prime 185027 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (1303, 1)]) (.cons p2 (.cons p71 (.cons p1303 .nil))) (by decide +kernel)
private theorem p8795813527 : Nat.Prime 8795813527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (139, 1), (185027, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p139 (.cons p185027 .nil))))) (by decide +kernel)
private theorem p8861 : Nat.Prime 8861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p443 .nil))) (by decide +kernel)
private theorem p283553 : Nat.Prime 283553 :=
  certified_prime (a:=3) (f:=[(2, 5), (8861, 1)]) (.cons p2 (.cons p8861 .nil)) (by decide +kernel)
private theorem p8795814061 : Nat.Prime 8795814061 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (47, 1), (283553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47 (.cons p283553 .nil)))))) (by decide +kernel)
private theorem row23445 : Covered 23445 23446 :=
  one (certified_pair (j:=23445) (d:=267) p8795813527 p8795814061 (by decide +kernel))
private theorem p8267447 : Nat.Prime 8267447 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (127, 1), (269, 1)]) (.cons p2 (.cons p11 (.cons p127 (.cons p269 .nil)))) (by decide +kernel)
private theorem p8796563609 : Nat.Prime 8796563609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (8267447, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p8267447 .nil)))) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p765851 : Nat.Prime 765851 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (17, 2), (53, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8796564587 : Nat.Prime 8796564587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5743, 1), (765851, 1)]) (.cons p2 (.cons p5743 (.cons p765851 .nil))) (by decide +kernel)
private theorem row23446 : Covered 23446 23447 :=
  one (certified_pair (j:=23446) (d:=489) p8796563609 p8796564587 (by decide +kernel))
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p674227 : Nat.Prime 674227 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (5351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5351 .nil)))) (by decide +kernel)
private theorem p8797313897 : Nat.Prime 8797313897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (233, 1), (674227, 1)]) (.cons p2 (.cons p7 (.cons p233 (.cons p674227 .nil)))) (by decide +kernel)
private theorem p938881 : Nat.Prime 938881 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p8797314971 : Nat.Prime 8797314971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (937, 1), (938881, 1)]) (.cons p2 (.cons p5 (.cons p937 (.cons p938881 .nil)))) (by decide +kernel)
private theorem row23447 : Covered 23447 23448 :=
  one (certified_pair (j:=23447) (d:=537) p8797313897 p8797314971 (by decide +kernel))
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p8798064547 : Nat.Prime 8798064547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (349, 1), (503, 1), (8353, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p503 (.cons p8353 .nil))))) (by decide +kernel)
private theorem p8798065057 : Nat.Prime 8798065057 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 2), (11, 1), (443, 1), (6269, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p443 (.cons p6269 .nil))))) (by decide +kernel)
private theorem row23448 : Covered 23448 23449 :=
  one (certified_pair (j:=23448) (d:=255) p8798064547 p8798065057 (by decide +kernel))
private theorem p15473 : Nat.Prime 15473 :=
  certified_prime (a:=3) (f:=[(2, 4), (967, 1)]) (.cons p2 (.cons p967 .nil)) (by decide +kernel)
private theorem p99986527 : Nat.Prime 99986527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (359, 1), (15473, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p15473 .nil)))) (by decide +kernel)
private theorem p8798814377 : Nat.Prime 8798814377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (99986527, 1)]) (.cons p2 (.cons p11 (.cons p99986527 .nil))) (by decide +kernel)
private theorem p627859 : Nat.Prime 627859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p151 .nil))))) (by decide +kernel)
private theorem p8798816027 : Nat.Prime 8798816027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (13, 1), (627859, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p627859 .nil))))) (by decide +kernel)
private theorem row23449 : Covered 23449 23450 :=
  one (certified_pair (j:=23449) (d:=825) p8798814377 p8798816027 (by decide +kernel))
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p8799564929 : Nat.Prime 8799564929 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (7, 1), (11, 1), (113, 1), (7901, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p113 (.cons p7901 .nil))))) (by decide +kernel)
private theorem p31327 : Nat.Prime 31327 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p227 .nil)))) (by decide +kernel)
private theorem p8799566339 : Nat.Prime 8799566339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 2), (167, 1), (31327, 1)]) (.cons p2 (.cons p29 (.cons p167 (.cons p31327 .nil)))) (by decide +kernel)
private theorem row23450 : Covered 23450 23451 :=
  one (certified_pair (j:=23450) (d:=705) p8799564929 p8799566339 (by decide +kernel))
private theorem p514819 : Nat.Prime 514819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p773 .nil)))) (by decide +kernel)
private theorem p8800315987 : Nat.Prime 8800315987 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (37, 1), (514819, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p37 (.cons p514819 .nil)))))) (by decide +kernel)
private theorem p53281 : Nat.Prime 53281 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p8800316209 : Nat.Prime 8800316209 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 2), (31, 1), (37, 1), (53281, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 (.cons p53281 .nil))))) (by decide +kernel)
private theorem row23451 : Covered 23451 23452 :=
  one (certified_pair (j:=23451) (d:=111) p8800315987 p8800316209 (by decide +kernel))
private theorem p1143887 : Nat.Prime 1143887 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (47, 1), (283, 1)]) (.cons p2 (.cons p43 (.cons p47 (.cons p283 .nil)))) (by decide +kernel)
private theorem p8801066579 : Nat.Prime 8801066579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3847, 1), (1143887, 1)]) (.cons p2 (.cons p3847 (.cons p1143887 .nil))) (by decide +kernel)
private theorem p33703 : Nat.Prime 33703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p137 .nil)))) (by decide +kernel)
private theorem p8801066609 : Nat.Prime 8801066609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (19, 1), (859, 1), (33703, 1)]) (.cons p2 (.cons p19 (.cons p859 (.cons p33703 .nil)))) (by decide +kernel)
private theorem row23452 : Covered 23452 23453 :=
  one (certified_pair (j:=23452) (d:=15) p8801066579 p8801066609 (by decide +kernel))
private theorem p4400908301 : Nat.Prime 4400908301 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (79, 1), (479, 1), (1163, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p479 (.cons p1163 .nil))))) (by decide +kernel)
private theorem p8801816603 : Nat.Prime 8801816603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4400908301, 1)]) (.cons p2 (.cons p4400908301 .nil)) (by decide +kernel)
private theorem p150407 : Nat.Prime 150407 :=
  certified_prime (a:=5) (f:=[(2, 1), (157, 1), (479, 1)]) (.cons p2 (.cons p157 (.cons p479 .nil))) (by decide +kernel)
private theorem p8801817641 : Nat.Prime 8801817641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (19, 1), (150407, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p150407 .nil)))))) (by decide +kernel)
private theorem row23453 : Covered 23453 23454 :=
  one (certified_pair (j:=23453) (d:=519) p8801816603 p8801817641 (by decide +kernel))
private theorem p37489 : Nat.Prime 37489 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 .nil)))) (by decide +kernel)
private theorem p8802567157 : Nat.Prime 8802567157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (1151, 1), (37489, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1151 (.cons p37489 .nil))))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p6190273 : Nat.Prime 6190273 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (11, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p977 .nil)))) (by decide +kernel)
private theorem p8802568207 : Nat.Prime 8802568207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (79, 1), (6190273, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p6190273 .nil)))) (by decide +kernel)
private theorem row23454 : Covered 23454 23455 :=
  one (certified_pair (j:=23454) (d:=525) p8802567157 p8802568207 (by decide +kernel))
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p41669 : Nat.Prime 41669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (947, 1)]) (.cons p2 (.cons p11 (.cons p947 .nil))) (by decide +kernel)
private theorem p83339 : Nat.Prime 83339 :=
  certified_prime (a:=2) (f:=[(2, 1), (41669, 1)]) (.cons p2 (.cons p41669 .nil)) (by decide +kernel)
private theorem p166679 : Nat.Prime 166679 :=
  certified_prime (a:=7) (f:=[(2, 1), (83339, 1)]) (.cons p2 (.cons p83339 .nil)) (by decide +kernel)
private theorem p4401659033 : Nat.Prime 4401659033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (3301, 1), (166679, 1)]) (.cons p2 (.cons p3301 (.cons p166679 .nil))) (by decide +kernel)
private theorem p8803318067 : Nat.Prime 8803318067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4401659033, 1)]) (.cons p2 (.cons p4401659033 .nil)) (by decide +kernel)
private theorem p10631 : Nat.Prime 10631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p1063 .nil))) (by decide +kernel)
private theorem p8803318481 : Nat.Prime 8803318481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (941, 1), (10631, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p941 (.cons p10631 .nil))))) (by decide +kernel)
private theorem row23455 : Covered 23455 23456 :=
  one (certified_pair (j:=23455) (d:=207) p8803318067 p8803318481 (by decide +kernel))
private theorem p100046227 : Nat.Prime 100046227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (563, 1), (4231, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p563 (.cons p4231 .nil))))) (by decide +kernel)
private theorem p8804067977 : Nat.Prime 8804067977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (100046227, 1)]) (.cons p2 (.cons p11 (.cons p100046227 .nil))) (by decide +kernel)
private theorem p15959 : Nat.Prime 15959 :=
  certified_prime (a:=11) (f:=[(2, 1), (79, 1), (101, 1)]) (.cons p2 (.cons p79 (.cons p101 .nil))) (by decide +kernel)
private theorem p42738203 : Nat.Prime 42738203 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (103, 1), (15959, 1)]) (.cons p2 (.cons p13 (.cons p103 (.cons p15959 .nil)))) (by decide +kernel)
private theorem p8804069819 : Nat.Prime 8804069819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (103, 1), (42738203, 1)]) (.cons p2 (.cons p103 (.cons p42738203 .nil))) (by decide +kernel)
private theorem row23456 : Covered 23456 23457 :=
  one (certified_pair (j:=23456) (d:=921) p8804067977 p8804069819 (by decide +kernel))
private theorem p733734959 : Nat.Prime 733734959 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (2819, 1), (11831, 1)]) (.cons p2 (.cons p11 (.cons p2819 (.cons p11831 .nil)))) (by decide +kernel)
private theorem p8804819509 : Nat.Prime 8804819509 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (733734959, 1)]) (.cons p2 (.cons p3 (.cons p733734959 .nil))) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p1260713 : Nat.Prime 1260713 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (2671, 1)]) (.cons p2 (.cons p59 (.cons p2671 .nil))) (by decide +kernel)
private theorem p1467469933 : Nat.Prime 1467469933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (97, 1), (1260713, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p1260713 .nil)))) (by decide +kernel)
private theorem p8804819599 : Nat.Prime 8804819599 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1467469933, 1)]) (.cons p2 (.cons p3 (.cons p1467469933 .nil))) (by decide +kernel)
private theorem row23457 : Covered 23457 23458 :=
  one (certified_pair (j:=23457) (d:=45) p8804819509 p8804819599 (by decide +kernel))
private theorem p808147 : Nat.Prime 808147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (19, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p139 .nil))))) (by decide +kernel)
private theorem p19395529 : Nat.Prime 19395529 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (808147, 1)]) (.cons p2 (.cons p3 (.cons p808147 .nil))) (by decide +kernel)
private theorem p8805570167 : Nat.Prime 8805570167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (227, 1), (19395529, 1)]) (.cons p2 (.cons p227 (.cons p19395529 .nil))) (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p675481 : Nat.Prime 675481 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p433 .nil))))) (by decide +kernel)
private theorem p8805570317 : Nat.Prime 8805570317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3259, 1), (675481, 1)]) (.cons p2 (.cons p3259 (.cons p675481 .nil))) (by decide +kernel)
private theorem row23458 : Covered 23458 23459 :=
  one (certified_pair (j:=23458) (d:=75) p8805570167 p8805570317 (by decide +kernel))
private theorem p8806320821 : Nat.Prime 8806320821 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (167, 1), (281, 1), (853, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p167 (.cons p281 (.cons p853 .nil)))))) (by decide +kernel)
private theorem p166157 : Nat.Prime 166157 :=
  certified_prime (a:=2) (f:=[(2, 2), (41539, 1)]) (.cons p2 (.cons p41539 .nil)) (by decide +kernel)
private theorem p88063211 : Nat.Prime 88063211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (166157, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p166157 .nil)))) (by decide +kernel)
private theorem p4403160551 : Nat.Prime 4403160551 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (88063211, 1)]) (.cons p2 (.cons p5 (.cons p88063211 .nil))) (by decide +kernel)
private theorem p8806321103 : Nat.Prime 8806321103 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4403160551, 1)]) (.cons p2 (.cons p4403160551 .nil)) (by decide +kernel)
private theorem row23459 : Covered 23459 23460 :=
  one (certified_pair (j:=23459) (d:=141) p8806320821 p8806321103 (by decide +kernel))
private theorem p8807071681 : Nat.Prime 8807071681 :=
  certified_prime_with_fuel (fuel:=34) (a:=41) (f:=[(2, 6), (3, 4), (5, 1), (11, 1), (17, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p23 (.cons p79 .nil))))))) (by decide +kernel)
private theorem p72169 : Nat.Prime 72169 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p97 .nil)))) (by decide +kernel)
private theorem p8807071747 : Nat.Prime 8807071747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (43, 2), (72169, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p72169 .nil))))) (by decide +kernel)
private theorem row23460 : Covered 23460 23461 :=
  one (certified_pair (j:=23460) (d:=33) p8807071681 p8807071747 (by decide +kernel))
private theorem p2622937 : Nat.Prime 2622937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (293, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p373 .nil)))) (by decide +kernel)
private theorem p8807822447 : Nat.Prime 8807822447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (73, 1), (2622937, 1)]) (.cons p2 (.cons p23 (.cons p73 (.cons p2622937 .nil)))) (by decide +kernel)
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p327331 : Nat.Prime 327331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (3637, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3637 .nil)))) (by decide +kernel)
private theorem p8807822549 : Nat.Prime 8807822549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (31, 2), (327331, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p327331 .nil)))) (by decide +kernel)
private theorem row23461 : Covered 23461 23462 :=
  one (certified_pair (j:=23461) (d:=51) p8807822447 p8807822549 (by decide +kernel))
private theorem p9649 : Nat.Prime 9649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p10363027 : Nat.Prime 10363027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (179, 1), (9649, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p9649 .nil)))) (by decide +kernel)
private theorem p8808572951 : Nat.Prime 8808572951 :=
  certified_prime_with_fuel (fuel:=34) (a:=37) (f:=[(2, 1), (5, 2), (17, 1), (10363027, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p10363027 .nil)))) (by decide +kernel)
private theorem p314591917 : Nat.Prime 314591917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1721, 1), (15233, 1)]) (.cons p2 (.cons p3 (.cons p1721 (.cons p15233 .nil)))) (by decide +kernel)
private theorem p8808573677 : Nat.Prime 8808573677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (314591917, 1)]) (.cons p2 (.cons p7 (.cons p314591917 .nil))) (by decide +kernel)
private theorem row23462 : Covered 23462 23463 :=
  one (certified_pair (j:=23462) (d:=363) p8808572951 p8808573677 (by decide +kernel))
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p12823 : Nat.Prime 12823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p2137 .nil))) (by decide +kernel)
private theorem p8809324063 : Nat.Prime 8809324063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (1487, 1), (12823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1487 (.cons p12823 .nil)))))) (by decide +kernel)
private theorem p64793 : Nat.Prime 64793 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p89 .nil)))) (by decide +kernel)
private theorem p129587 : Nat.Prime 129587 :=
  certified_prime (a:=2) (f:=[(2, 1), (64793, 1)]) (.cons p2 (.cons p64793 .nil)) (by decide +kernel)
private theorem p8809324261 : Nat.Prime 8809324261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (103, 1), (129587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p103 (.cons p129587 .nil)))))) (by decide +kernel)
private theorem row23463 : Covered 23463 23464 :=
  one (certified_pair (j:=23463) (d:=99) p8809324063 p8809324261 (by decide +kernel))
private theorem p8810075033 : Nat.Prime 8810075033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (37, 1), (349, 1), (7753, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p349 (.cons p7753 .nil))))) (by decide +kernel)
private theorem p4801 : Nat.Prime 4801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8810075051 : Nat.Prime 8810075051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (7, 3), (107, 1), (4801, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p107 (.cons p4801 .nil))))) (by decide +kernel)
private theorem row23464 : Covered 23464 23465 :=
  one (certified_pair (j:=23464) (d:=9) p8810075033 p8810075051 (by decide +kernel))
private theorem p19301 : Nat.Prime 19301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p38603 : Nat.Prime 38603 :=
  certified_prime (a:=2) (f:=[(2, 1), (19301, 1)]) (.cons p2 (.cons p19301 .nil)) (by decide +kernel)
private theorem p8810825927 : Nat.Prime 8810825927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (17, 1), (137, 1), (38603, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p137 (.cons p38603 .nil))))) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p40049209 : Nat.Prime 40049209 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 3), (79, 1), (2347, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p2347 .nil)))) (by decide +kernel)
private theorem p8810825981 : Nat.Prime 8810825981 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (40049209, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p40049209 .nil)))) (by decide +kernel)
private theorem row23465 : Covered 23465 23466 :=
  one (certified_pair (j:=23465) (d:=27) p8810825927 p8810825981 (by decide +kernel))
private theorem p8811576817 : Nat.Prime 8811576817 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (17, 1), (877, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p877 (.cons p1759 .nil)))))) (by decide +kernel)
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8811576979 : Nat.Prime 8811576979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (71, 1), (167, 1), (4271, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p71 (.cons p167 (.cons p4271 .nil)))))) (by decide +kernel)
private theorem row23466 : Covered 23466 23467 :=
  one (certified_pair (j:=23466) (d:=81) p8811576817 p8811576979 (by decide +kernel))
private theorem p26731 : Nat.Prime 26731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p160387 : Nat.Prime 160387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (26731, 1)]) (.cons p2 (.cons p3 (.cons p26731 .nil))) (by decide +kernel)
private theorem p641549 : Nat.Prime 641549 :=
  certified_prime (a:=2) (f:=[(2, 2), (160387, 1)]) (.cons p2 (.cons p160387 .nil)) (by decide +kernel)
private theorem p1283099 : Nat.Prime 1283099 :=
  certified_prime (a:=2) (f:=[(2, 1), (641549, 1)]) (.cons p2 (.cons p641549 .nil)) (by decide +kernel)
private theorem p2566199 : Nat.Prime 2566199 :=
  certified_prime (a:=11) (f:=[(2, 1), (1283099, 1)]) (.cons p2 (.cons p1283099 .nil)) (by decide +kernel)
private theorem p8812327367 : Nat.Prime 8812327367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (101, 1), (2566199, 1)]) (.cons p2 (.cons p17 (.cons p101 (.cons p2566199 .nil)))) (by decide +kernel)
private theorem p18169 : Nat.Prime 18169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p24251 : Nat.Prime 24251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p8812328381 : Nat.Prime 8812328381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (18169, 1), (24251, 1)]) (.cons p2 (.cons p5 (.cons p18169 (.cons p24251 .nil)))) (by decide +kernel)
private theorem row23467 : Covered 23467 23468 :=
  one (certified_pair (j:=23467) (d:=507) p8812327367 p8812328381 (by decide +kernel))
private theorem p853319 : Nat.Prime 853319 :=
  certified_prime (a:=11) (f:=[(2, 1), (331, 1), (1289, 1)]) (.cons p2 (.cons p331 (.cons p1289 .nil))) (by decide +kernel)
private theorem p8813078633 : Nat.Prime 8813078633 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1291, 1), (853319, 1)]) (.cons p2 (.cons p1291 (.cons p853319 .nil))) (by decide +kernel)
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p13103 : Nat.Prime 13103 :=
  certified_prime (a:=5) (f:=[(2, 1), (6551, 1)]) (.cons p2 (.cons p6551 .nil)) (by decide +kernel)
private theorem p7730771 : Nat.Prime 7730771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (13103, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p13103 .nil)))) (by decide +kernel)
private theorem p46384627 : Nat.Prime 46384627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7730771, 1)]) (.cons p2 (.cons p3 (.cons p7730771 .nil))) (by decide +kernel)
private theorem p8813079131 : Nat.Prime 8813079131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (46384627, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p46384627 .nil)))) (by decide +kernel)
private theorem row23468 : Covered 23468 23469 :=
  one (certified_pair (j:=23468) (d:=249) p8813078633 p8813079131 (by decide +kernel))
private theorem p21193 : Nat.Prime 21193 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p8813829613 : Nat.Prime 8813829613 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (4951, 1), (21193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4951 (.cons p21193 .nil))))) (by decide +kernel)
private theorem p4257889 : Nat.Prime 4257889 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (17, 1), (2609, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2609 .nil)))) (by decide +kernel)
private theorem p8813830231 : Nat.Prime 8813830231 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (4257889, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p4257889 .nil))))) (by decide +kernel)
private theorem row23469 : Covered 23469 23470 :=
  one (certified_pair (j:=23469) (d:=309) p8813829613 p8813830231 (by decide +kernel))
private theorem p380201 : Nat.Prime 380201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (1901, 1)]) (.cons p2 (.cons p5 (.cons p1901 .nil))) (by decide +kernel)
private theorem p2203644997 : Nat.Prime 2203644997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (23, 1), (380201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p380201 .nil))))) (by decide +kernel)
private theorem p8814579989 : Nat.Prime 8814579989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2203644997, 1)]) (.cons p2 (.cons p2203644997 .nil)) (by decide +kernel)
private theorem p17881 : Nat.Prime 17881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p8814581999 : Nat.Prime 8814581999 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (103, 1), (2393, 1), (17881, 1)]) (.cons p2 (.cons p103 (.cons p2393 (.cons p17881 .nil)))) (by decide +kernel)
private theorem row23470 : Covered 23470 23471 :=
  one (certified_pair (j:=23470) (d:=1005) p8814579989 p8814581999 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p362741 : Nat.Prime 362741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (2591, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2591 .nil)))) (by decide +kernel)
private theorem p8815331783 : Nat.Prime 8815331783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (419, 1), (362741, 1)]) (.cons p2 (.cons p29 (.cons p419 (.cons p362741 .nil)))) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p2203833103 : Nat.Prime 2203833103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (1901, 1), (4111, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1901 (.cons p4111 .nil))))) (by decide +kernel)
private theorem p8815332413 : Nat.Prime 8815332413 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2203833103, 1)]) (.cons p2 (.cons p2203833103 .nil)) (by decide +kernel)
private theorem row23471 : Covered 23471 23472 :=
  one (certified_pair (j:=23471) (d:=315) p8815331783 p8815332413 (by decide +kernel))
private theorem p94201 : Nat.Prime 94201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p8816083189 : Nat.Prime 8816083189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (709, 1), (94201, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p709 (.cons p94201 .nil))))) (by decide +kernel)
private theorem p8863 : Nat.Prime 8863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p407699 : Nat.Prime 407699 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (8863, 1)]) (.cons p2 (.cons p23 (.cons p8863 .nil))) (by decide +kernel)
private theorem p86432189 : Nat.Prime 86432189 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (407699, 1)]) (.cons p2 (.cons p53 (.cons p407699 .nil))) (by decide +kernel)
private theorem p8816083279 : Nat.Prime 8816083279 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (86432189, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p86432189 .nil)))) (by decide +kernel)
private theorem row23472 : Covered 23472 23473 :=
  one (certified_pair (j:=23472) (d:=45) p8816083189 p8816083279 (by decide +kernel))
private theorem p1049623 : Nat.Prime 1049623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p373 .nil))))) (by decide +kernel)
private theorem p12595477 : Nat.Prime 12595477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1049623, 1)]) (.cons p2 (.cons p3 (.cons p1049623 .nil))) (by decide +kernel)
private theorem p8816833901 : Nat.Prime 8816833901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (12595477, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p12595477 .nil)))) (by decide +kernel)
private theorem p6977 : Nat.Prime 6977 :=
  certified_prime (a:=3) (f:=[(2, 6), (109, 1)]) (.cons p2 (.cons p109 .nil)) (by decide +kernel)
private theorem p12637 : Nat.Prime 12637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4408417451 : Nat.Prime 4408417451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (6977, 1), (12637, 1)]) (.cons p2 (.cons p5 (.cons p6977 (.cons p12637 .nil)))) (by decide +kernel)
private theorem p8816834903 : Nat.Prime 8816834903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4408417451, 1)]) (.cons p2 (.cons p4408417451 .nil)) (by decide +kernel)
private theorem row23473 : Covered 23473 23474 :=
  one (certified_pair (j:=23473) (d:=501) p8816833901 p8816834903 (by decide +kernel))
private theorem p8817585467 : Nat.Prime 8817585467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (73, 1), (89, 1), (179, 1), (223, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p89 (.cons p179 (.cons p223 .nil)))))) (by decide +kernel)
private theorem p29789141 : Nat.Prime 29789141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (31, 1), (2089, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 (.cons p2089 .nil))))) (by decide +kernel)
private theorem p8817585737 : Nat.Prime 8817585737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (37, 1), (29789141, 1)]) (.cons p2 (.cons p37 (.cons p29789141 .nil))) (by decide +kernel)
private theorem row23474 : Covered 23474 23475 :=
  one (certified_pair (j:=23474) (d:=135) p8817585467 p8817585737 (by decide +kernel))
private theorem p73486139 : Nat.Prime 73486139 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (349, 1), (563, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p349 (.cons p563 .nil))))) (by decide +kernel)
private theorem p146972279 : Nat.Prime 146972279 :=
  certified_prime (a:=11) (f:=[(2, 1), (73486139, 1)]) (.cons p2 (.cons p73486139 .nil)) (by decide +kernel)
private theorem p8818336741 : Nat.Prime 8818336741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (146972279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p146972279 .nil)))) (by decide +kernel)
private theorem p331691 : Nat.Prime 331691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (809, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p809 .nil)))) (by decide +kernel)
private theorem p8818336927 : Nat.Prime 8818336927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (211, 1), (331691, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 (.cons p331691 .nil))))) (by decide +kernel)
private theorem row23475 : Covered 23475 23476 :=
  one (certified_pair (j:=23475) (d:=93) p8818336741 p8818336927 (by decide +kernel))
private theorem p7639 : Nat.Prime 7639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p41231 : Nat.Prime 41231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p82463 : Nat.Prime 82463 :=
  certified_prime (a:=5) (f:=[(2, 1), (41231, 1)]) (.cons p2 (.cons p41231 .nil)) (by decide +kernel)
private theorem p8819087999 : Nat.Prime 8819087999 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (7639, 1), (82463, 1)]) (.cons p2 (.cons p7 (.cons p7639 (.cons p82463 .nil)))) (by decide +kernel)
private theorem p329267 : Nat.Prime 329267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (811, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p811 .nil)))) (by decide +kernel)
private theorem p11853613 : Nat.Prime 11853613 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (329267, 1)]) (.cons p2 (.cons p3 (.cons p329267 .nil))) (by decide +kernel)
private theorem p71121679 : Nat.Prime 71121679 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (11853613, 1)]) (.cons p2 (.cons p3 (.cons p11853613 .nil))) (by decide +kernel)
private theorem p8819088197 : Nat.Prime 8819088197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (71121679, 1)]) (.cons p2 (.cons p31 (.cons p71121679 .nil))) (by decide +kernel)
private theorem row23476 : Covered 23476 23477 :=
  one (certified_pair (j:=23476) (d:=99) p8819087999 p8819088197 (by decide +kernel))
private theorem p11251 : Nat.Prime 11251 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 4)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p27997 : Nat.Prime 27997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p2333 .nil))) (by decide +kernel)
private theorem p8819838917 : Nat.Prime 8819838917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11251, 1), (27997, 1)]) (.cons p2 (.cons p7 (.cons p11251 (.cons p27997 .nil)))) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p8819839871 : Nat.Prime 8819839871 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (107, 1), (233, 1), (2081, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p107 (.cons p233 (.cons p2081 .nil)))))) (by decide +kernel)
private theorem row23477 : Covered 23477 23478 :=
  one (certified_pair (j:=23477) (d:=477) p8819838917 p8819839871 (by decide +kernel))
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p130513 : Nat.Prime 130513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (2719, 1)]) (.cons p2 (.cons p3 (.cons p2719 .nil))) (by decide +kernel)
private theorem p8820590593 : Nat.Prime 8820590593 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 11), (3, 1), (11, 1), (130513, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p130513 .nil)))) (by decide +kernel)
private theorem p4657 : Nat.Prime 4657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p8820590851 : Nat.Prime 8820590851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (23, 1), (61, 1), (4657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p61 (.cons p4657 .nil)))))) (by decide +kernel)
private theorem row23478 : Covered 23478 23479 :=
  one (certified_pair (j:=23478) (d:=129) p8820590593 p8820590851 (by decide +kernel))
private theorem p38353661 : Nat.Prime 38353661 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (29, 1), (89, 1), (743, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p89 (.cons p743 .nil))))) (by decide +kernel)
private theorem p8821342031 : Nat.Prime 8821342031 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (38353661, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p38353661 .nil)))) (by decide +kernel)
private theorem p24781 : Nat.Prime 24781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p88993 : Nat.Prime 88993 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p8821342133 : Nat.Prime 8821342133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (24781, 1), (88993, 1)]) (.cons p2 (.cons p24781 (.cons p88993 .nil))) (by decide +kernel)
private theorem row23479 : Covered 23479 23480 :=
  one (certified_pair (j:=23479) (d:=51) p8821342031 p8821342133 (by decide +kernel))
private theorem p186419 : Nat.Prime 186419 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (1123, 1)]) (.cons p2 (.cons p83 (.cons p1123 .nil))) (by decide +kernel)
private theorem p8822092757 : Nat.Prime 8822092757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11831, 1), (186419, 1)]) (.cons p2 (.cons p11831 (.cons p186419 .nil))) (by decide +kernel)
private theorem p85793 : Nat.Prime 85793 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (383, 1)]) (.cons p2 (.cons p7 (.cons p383 .nil))) (by decide +kernel)
private theorem p8822094191 : Nat.Prime 8822094191 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (113, 1), (85793, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p113 (.cons p85793 .nil)))))) (by decide +kernel)
private theorem row23480 : Covered 23480 23481 :=
  one (certified_pair (j:=23480) (d:=717) p8822092757 p8822094191 (by decide +kernel))
private theorem p19717 : Nat.Prime 19717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8822844859 : Nat.Prime 8822844859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (41, 1), (107, 1), (19717, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p107 (.cons p19717 .nil)))))) (by decide +kernel)
private theorem p55903 : Nat.Prime 55903 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 3)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p894449 : Nat.Prime 894449 :=
  certified_prime (a:=3) (f:=[(2, 4), (55903, 1)]) (.cons p2 (.cons p55903 .nil)) (by decide +kernel)
private theorem p8822844937 : Nat.Prime 8822844937 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (137, 1), (894449, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p894449 .nil)))) (by decide +kernel)
private theorem row23481 : Covered 23481 23482 :=
  one (certified_pair (j:=23481) (d:=39) p8822844859 p8822844937 (by decide +kernel))
private theorem p8823596321 : Nat.Prime 8823596321 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (11, 1), (59, 1), (61, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p59 (.cons p61 (.cons p199 .nil))))))) (by decide +kernel)
private theorem p7369 : Nat.Prime 7369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p8823596387 : Nat.Prime 8823596387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (1471, 1), (7369, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1471 (.cons p7369 .nil))))) (by decide +kernel)
private theorem row23482 : Covered 23482 23483 :=
  one (certified_pair (j:=23482) (d:=33) p8823596321 p8823596387 (by decide +kernel))
private theorem p7129 : Nat.Prime 7129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p17683 : Nat.Prime 17683 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p421 .nil)))) (by decide +kernel)
private theorem p8824347491 : Nat.Prime 8824347491 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (7129, 1), (17683, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7129 (.cons p17683 .nil))))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p166021 : Nat.Prime 166021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2767 .nil)))) (by decide +kernel)
private theorem p8824348193 : Nat.Prime 8824348193 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (151, 1), (166021, 1)]) (.cons p2 (.cons p11 (.cons p151 (.cons p166021 .nil)))) (by decide +kernel)
private theorem row23483 : Covered 23483 23484 :=
  one (certified_pair (j:=23483) (d:=351) p8824347491 p8824348193 (by decide +kernel))
private theorem p245141641 : Nat.Prime 245141641 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 4), (5, 1), (29, 1), (2609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p2609 .nil))))) (by decide +kernel)
private theorem p1470849847 : Nat.Prime 1470849847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (245141641, 1)]) (.cons p2 (.cons p3 (.cons p245141641 .nil))) (by decide +kernel)
private theorem p8825099083 : Nat.Prime 8825099083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1470849847, 1)]) (.cons p2 (.cons p3 (.cons p1470849847 .nil))) (by decide +kernel)
private theorem p178069 : Nat.Prime 178069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p71 .nil))))) (by decide +kernel)
private theorem p8825099641 : Nat.Prime 8825099641 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (59, 1), (178069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p178069 .nil)))))) (by decide +kernel)
private theorem row23484 : Covered 23484 23485 :=
  one (certified_pair (j:=23484) (d:=279) p8825099083 p8825099641 (by decide +kernel))
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p289031 : Nat.Prime 289031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (4129, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4129 .nil)))) (by decide +kernel)
private theorem p8825850617 : Nat.Prime 8825850617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (347, 1), (289031, 1)]) (.cons p2 (.cons p11 (.cons p347 (.cons p289031 .nil)))) (by decide +kernel)
private theorem p612481 : Nat.Prime 612481 :=
  certified_prime (a:=17) (f:=[(2, 7), (3, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p8825851211 : Nat.Prime 8825851211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (131, 1), (612481, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p131 (.cons p612481 .nil))))) (by decide +kernel)
private theorem row23485 : Covered 23485 23486 :=
  one (certified_pair (j:=23485) (d:=297) p8825850617 p8825851211 (by decide +kernel))
private theorem p8826602357 : Nat.Prime 8826602357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (3613, 1), (4271, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p3613 (.cons p4271 .nil))))) (by decide +kernel)
private theorem p710791 : Nat.Prime 710791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p8826602639 : Nat.Prime 8826602639 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (887, 1), (710791, 1)]) (.cons p2 (.cons p7 (.cons p887 (.cons p710791 .nil)))) (by decide +kernel)
private theorem row23486 : Covered 23486 23487 :=
  one (certified_pair (j:=23486) (d:=141) p8826602357 p8826602639 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p32099 : Nat.Prime 32099 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1459, 1)]) (.cons p2 (.cons p11 (.cons p1459 .nil))) (by decide +kernel)
private theorem p8827353397 : Nat.Prime 8827353397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7639, 1), (32099, 1)]) (.cons p2 (.cons p3 (.cons p7639 (.cons p32099 .nil)))) (by decide +kernel)
private theorem p44623 : Nat.Prime 44623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (37, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p67 .nil)))) (by decide +kernel)
private theorem p267739 : Nat.Prime 267739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (44623, 1)]) (.cons p2 (.cons p3 (.cons p44623 .nil))) (by decide +kernel)
private theorem p8827354831 : Nat.Prime 8827354831 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (157, 1), (267739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p157 (.cons p267739 .nil)))))) (by decide +kernel)
private theorem row23487 : Covered 23487 23488 :=
  one (certified_pair (j:=23487) (d:=717) p8827353397 p8827354831 (by decide +kernel))
private theorem p545483 : Nat.Prime 545483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (829, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p829 .nil)))) (by decide +kernel)
private theorem p1090967 : Nat.Prime 1090967 :=
  certified_prime (a:=5) (f:=[(2, 1), (545483, 1)]) (.cons p2 (.cons p545483 .nil)) (by decide +kernel)
private theorem p15273539 : Nat.Prime 15273539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1090967, 1)]) (.cons p2 (.cons p7 (.cons p1090967 .nil))) (by decide +kernel)
private theorem p8828105543 : Nat.Prime 8828105543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 2), (15273539, 1)]) (.cons p2 (.cons p17 (.cons p15273539 .nil))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p220702649 : Nat.Prime 220702649 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (337, 1), (1153, 1)]) (.cons p2 (.cons p71 (.cons p337 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p441405299 : Nat.Prime 441405299 :=
  certified_prime (a:=2) (f:=[(2, 1), (220702649, 1)]) (.cons p2 (.cons p220702649 .nil)) (by decide +kernel)
private theorem p8828105981 : Nat.Prime 8828105981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (441405299, 1)]) (.cons p2 (.cons p5 (.cons p441405299 .nil))) (by decide +kernel)
private theorem row23488 : Covered 23488 23489 :=
  one (certified_pair (j:=23488) (d:=219) p8828105543 p8828105981 (by decide +kernel))
private theorem p441442871 : Nat.Prime 441442871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (263, 1), (15259, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p263 (.cons p15259 .nil))))) (by decide +kernel)
private theorem p8828857421 : Nat.Prime 8828857421 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (441442871, 1)]) (.cons p2 (.cons p5 (.cons p441442871 .nil))) (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p25349 : Nat.Prime 25349 :=
  certified_prime (a:=2) (f:=[(2, 2), (6337, 1)]) (.cons p2 (.cons p6337 .nil)) (by decide +kernel)
private theorem p2484203 : Nat.Prime 2484203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (25349, 1)]) (.cons p2 (.cons p7 (.cons p25349 .nil))) (by decide +kernel)
private theorem p8828857463 : Nat.Prime 8828857463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1777, 1), (2484203, 1)]) (.cons p2 (.cons p1777 (.cons p2484203 .nil))) (by decide +kernel)
private theorem row23489 : Covered 23489 23490 :=
  one (certified_pair (j:=23489) (d:=21) p8828857421 p8828857463 (by decide +kernel))
private theorem p26278597 : Nat.Prime 26278597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (103, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 (.cons p373 .nil))))) (by decide +kernel)
private theorem p105114389 : Nat.Prime 105114389 :=
  certified_prime (a:=2) (f:=[(2, 2), (26278597, 1)]) (.cons p2 (.cons p26278597 .nil)) (by decide +kernel)
private theorem p8829608677 : Nat.Prime 8829608677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (105114389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p105114389 .nil)))) (by decide +kernel)
private theorem p294320321 : Nat.Prime 294320321 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (17, 1), (59, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p59 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p8829609631 : Nat.Prime 8829609631 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (294320321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p294320321 .nil)))) (by decide +kernel)
private theorem row23490 : Covered 23490 23491 :=
  one (certified_pair (j:=23490) (d:=477) p8829608677 p8829609631 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p144779 : Nat.Prime 144779 :=
  certified_prime (a:=2) (f:=[(2, 1), (191, 1), (379, 1)]) (.cons p2 (.cons p191 (.cons p379 .nil))) (by decide +kernel)
private theorem p8830360769 : Nat.Prime 8830360769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (953, 1), (144779, 1)]) (.cons p2 (.cons p953 (.cons p144779 .nil))) (by decide +kernel)
private theorem p2338549 : Nat.Prime 2338549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (23, 1), (37, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p229 .nil))))) (by decide +kernel)
private theorem p4415180513 : Nat.Prime 4415180513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (59, 1), (2338549, 1)]) (.cons p2 (.cons p59 (.cons p2338549 .nil))) (by decide +kernel)
private theorem p8830361027 : Nat.Prime 8830361027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4415180513, 1)]) (.cons p2 (.cons p4415180513 .nil)) (by decide +kernel)
private theorem row23491 : Covered 23491 23492 :=
  one (certified_pair (j:=23491) (d:=129) p8830360769 p8830361027 (by decide +kernel))
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p883111237 : Nat.Prime 883111237 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (7, 1), (2969, 1), (3541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2969 (.cons p3541 .nil))))) (by decide +kernel)
private theorem p8831112371 : Nat.Prime 8831112371 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (883111237, 1)]) (.cons p2 (.cons p5 (.cons p883111237 .nil))) (by decide +kernel)
private theorem p373693 : Nat.Prime 373693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p149 .nil))))) (by decide +kernel)
private theorem p8831112977 : Nat.Prime 8831112977 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (7, 1), (211, 1), (373693, 1)]) (.cons p2 (.cons p7 (.cons p211 (.cons p373693 .nil)))) (by decide +kernel)
private theorem row23492 : Covered 23492 23493 :=
  one (certified_pair (j:=23492) (d:=303) p8831112371 p8831112977 (by decide +kernel))
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p34631 : Nat.Prime 34631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3463, 1)]) (.cons p2 (.cons p5 (.cons p3463 .nil))) (by decide +kernel)
private theorem p69263 : Nat.Prime 69263 :=
  certified_prime (a:=5) (f:=[(2, 1), (34631, 1)]) (.cons p2 (.cons p34631 .nil)) (by decide +kernel)
private theorem p133816117 : Nat.Prime 133816117 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (69263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p69263 .nil))))) (by decide +kernel)
private theorem p8831863723 : Nat.Prime 8831863723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (133816117, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p133816117 .nil)))) (by decide +kernel)
private theorem p743423 : Nat.Prime 743423 :=
  certified_prime (a:=5) (f:=[(2, 1), (337, 1), (1103, 1)]) (.cons p2 (.cons p337 (.cons p1103 .nil))) (by decide +kernel)
private theorem p8831865241 : Nat.Prime 8831865241 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 3), (5, 1), (11, 1), (743423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p743423 .nil))))) (by decide +kernel)
private theorem row23493 : Covered 23493 23494 :=
  one (certified_pair (j:=23493) (d:=759) p8831863723 p8831865241 (by decide +kernel))
private theorem p76159 : Nat.Prime 76159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4231, 1)]) (.cons p2 (.cons p3 (.cons p4231 .nil))) (by decide +kernel)
private theorem p232437269 : Nat.Prime 232437269 :=
  certified_prime (a:=10) (f:=[(2, 2), (7, 1), (109, 1), (76159, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p76159 .nil)))) (by decide +kernel)
private theorem p8832616223 : Nat.Prime 8832616223 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (232437269, 1)]) (.cons p2 (.cons p19 (.cons p232437269 .nil))) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p287333 : Nat.Prime 287333 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (2477, 1)]) (.cons p2 (.cons p29 (.cons p2477 .nil))) (by decide +kernel)
private theorem p8832616421 : Nat.Prime 8832616421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (53, 1), (287333, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p53 (.cons p287333 .nil))))) (by decide +kernel)
private theorem row23494 : Covered 23494 23495 :=
  one (certified_pair (j:=23494) (d:=99) p8832616223 p8832616421 (by decide +kernel))
private theorem p8833367927 : Nat.Prime 8833367927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (29, 1), (2797, 1), (3203, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p2797 (.cons p3203 .nil))))) (by decide +kernel)
private theorem p23473 : Nat.Prime 23473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p985867 : Nat.Prime 985867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23473, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23473 .nil)))) (by decide +kernel)
private theorem p63095489 : Nat.Prime 63095489 :=
  certified_prime (a:=3) (f:=[(2, 6), (985867, 1)]) (.cons p2 (.cons p985867 .nil)) (by decide +kernel)
private theorem p8833368461 : Nat.Prime 8833368461 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (63095489, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p63095489 .nil)))) (by decide +kernel)
private theorem row23495 : Covered 23495 23496 :=
  one (certified_pair (j:=23495) (d:=267) p8833367927 p8833368461 (by decide +kernel))
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p5387 : Nat.Prime 5387 :=
  certified_prime (a:=2) (f:=[(2, 1), (2693, 1)]) (.cons p2 (.cons p2693 .nil)) (by decide +kernel)
private theorem p68329 : Nat.Prime 68329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p8834119753 : Nat.Prime 8834119753 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (5387, 1), (68329, 1)]) (.cons p2 (.cons p3 (.cons p5387 (.cons p68329 .nil)))) (by decide +kernel)
private theorem p23370689 : Nat.Prime 23370689 :=
  certified_prime (a:=6) (f:=[(2, 6), (11, 1), (89, 1), (373, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p373 .nil)))) (by decide +kernel)
private theorem p8834120443 : Nat.Prime 8834120443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (23370689, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23370689 .nil)))) (by decide +kernel)
private theorem row23496 : Covered 23496 23497 :=
  one (certified_pair (j:=23496) (d:=345) p8834119753 p8834120443 (by decide +kernel))
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p34782959 : Nat.Prime 34782959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (43, 1), (3041, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p43 (.cons p3041 .nil))))) (by decide +kernel)
private theorem p8834871587 : Nat.Prime 8834871587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (127, 1), (34782959, 1)]) (.cons p2 (.cons p127 (.cons p34782959 .nil))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1126897 : Nat.Prime 1126897 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1381 .nil)))) (by decide +kernel)
private theorem p8834872481 : Nat.Prime 8834872481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (7, 2), (1126897, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1126897 .nil)))) (by decide +kernel)
private theorem row23497 : Covered 23497 23498 :=
  one (certified_pair (j:=23497) (d:=447) p8834871587 p8834872481 (by decide +kernel))
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p484303 : Nat.Prime 484303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p887 .nil))))) (by decide +kernel)
private theorem p8835623933 : Nat.Prime 8835623933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (4561, 1), (484303, 1)]) (.cons p2 (.cons p4561 (.cons p484303 .nil))) (by decide +kernel)
private theorem p115589 : Nat.Prime 115589 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (71, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p71 .nil)))) (by decide +kernel)
private theorem p9709477 : Nat.Prime 9709477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (115589, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p115589 .nil)))) (by decide +kernel)
private theorem p8835624071 : Nat.Prime 8835624071 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (9709477, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p9709477 .nil))))) (by decide +kernel)
private theorem row23498 : Covered 23498 23499 :=
  one (certified_pair (j:=23498) (d:=69) p8835623933 p8835624071 (by decide +kernel))
private theorem p15161 : Nat.Prime 15161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p379 .nil))) (by decide +kernel)
private theorem p30323 : Nat.Prime 30323 :=
  certified_prime (a:=2) (f:=[(2, 1), (15161, 1)]) (.cons p2 (.cons p15161 .nil)) (by decide +kernel)
private theorem p788399 : Nat.Prime 788399 :=
  certified_prime (a:=17) (f:=[(2, 1), (13, 1), (30323, 1)]) (.cons p2 (.cons p13 (.cons p30323 .nil))) (by decide +kernel)
private theorem p8836375993 : Nat.Prime 8836375993 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 3), (3, 1), (467, 1), (788399, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p788399 .nil)))) (by decide +kernel)
private theorem p3825271 : Nat.Prime 3825271 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p2237 .nil))))) (by decide +kernel)
private theorem p8836376011 : Nat.Prime 8836376011 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (3825271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p3825271 .nil)))))) (by decide +kernel)
private theorem row23499 : Covered 23499 23500 :=
  one (certified_pair (j:=23499) (d:=9) p8836375993 p8836376011 (by decide +kernel))
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p173713 : Nat.Prime 173713 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p8837127737 : Nat.Prime 8837127737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (6359, 1), (173713, 1)]) (.cons p2 (.cons p6359 (.cons p173713 .nil))) (by decide +kernel)
private theorem p883712833 : Nat.Prime 883712833 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (101, 1), (199, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p199 (.cons p229 .nil))))) (by decide +kernel)
private theorem p8837128331 : Nat.Prime 8837128331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (883712833, 1)]) (.cons p2 (.cons p5 (.cons p883712833 .nil))) (by decide +kernel)
private theorem row23500 : Covered 23500 23501 :=
  one (certified_pair (j:=23500) (d:=297) p8837127737 p8837128331 (by decide +kernel))
private theorem p37847 : Nat.Prime 37847 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (149, 1)]) (.cons p2 (.cons p127 (.cons p149 .nil))) (by decide +kernel)
private theorem p58379 : Nat.Prime 58379 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (101, 1)]) (.cons p2 (.cons p17 (.cons p101 .nil))) (by decide +kernel)
private theorem p8837880053 : Nat.Prime 8837880053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37847, 1), (58379, 1)]) (.cons p2 (.cons p37847 (.cons p58379 .nil))) (by decide +kernel)
private theorem p8837880143 : Nat.Prime 8837880143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (199, 1), (239, 1), (1021, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p199 (.cons p239 (.cons p1021 .nil)))))) (by decide +kernel)
private theorem row23501 : Covered 23501 23502 :=
  one (certified_pair (j:=23501) (d:=45) p8837880053 p8837880143 (by decide +kernel))
private theorem p352249 : Nat.Prime 352249 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (13, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p8838631909 : Nat.Prime 8838631909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (41, 1), (352249, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p352249 .nil))))) (by decide +kernel)
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p8838632479 : Nat.Prime 8838632479 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (4021, 1), (28181, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4021 (.cons p28181 .nil))))) (by decide +kernel)
private theorem row23502 : Covered 23502 23503 :=
  one (certified_pair (j:=23502) (d:=285) p8838631909 p8838632479 (by decide +kernel))
private theorem p40961 : Nat.Prime 40961 :=
  certified_prime (a:=3) (f:=[(2, 13), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p26624651 : Nat.Prime 26624651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (40961, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p40961 .nil)))) (by decide +kernel)
private theorem p8839384133 : Nat.Prime 8839384133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (83, 1), (26624651, 1)]) (.cons p2 (.cons p83 (.cons p26624651 .nil))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p47353 : Nat.Prime 47353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p1973 .nil))) (by decide +kernel)
private theorem p8839384511 : Nat.Prime 8839384511 :=
  certified_prime_with_fuel (fuel:=34) (a:=33) (f:=[(2, 1), (5, 1), (11, 1), (1697, 1), (47353, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1697 (.cons p47353 .nil))))) (by decide +kernel)
private theorem row23503 : Covered 23503 23504 :=
  one (certified_pair (j:=23503) (d:=189) p8839384133 p8839384511 (by decide +kernel))
private theorem p16657 : Nat.Prime 16657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p132679 : Nat.Prime 132679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 6), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8840136413 : Nat.Prime 8840136413 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (16657, 1), (132679, 1)]) (.cons p2 (.cons p16657 (.cons p132679 .nil))) (by decide +kernel)
private theorem p13463 : Nat.Prime 13463 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (127, 1)]) (.cons p2 (.cons p53 (.cons p127 .nil))) (by decide +kernel)
private theorem p26927 : Nat.Prime 26927 :=
  certified_prime (a:=5) (f:=[(2, 1), (13463, 1)]) (.cons p2 (.cons p13463 .nil)) (by decide +kernel)
private theorem p3608219 : Nat.Prime 3608219 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (26927, 1)]) (.cons p2 (.cons p67 (.cons p26927 .nil))) (by decide +kernel)
private theorem p8840136551 : Nat.Prime 8840136551 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (3608219, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3608219 .nil)))) (by decide +kernel)
private theorem row23504 : Covered 23504 23505 :=
  one (certified_pair (j:=23504) (d:=69) p8840136413 p8840136551 (by decide +kernel))
private theorem p33749 : Nat.Prime 33749 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p8840888041 : Nat.Prime 8840888041 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (37, 1), (59, 1), (33749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p59 (.cons p33749 .nil)))))) (by decide +kernel)
private theorem p75937 : Nat.Prime 75937 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 .nil)))) (by decide +kernel)
private theorem p491160517 : Nat.Prime 491160517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (11, 1), (75937, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p75937 .nil))))) (by decide +kernel)
private theorem p8840889307 : Nat.Prime 8840889307 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (491160517, 1)]) (.cons p2 (.cons p3 (.cons p491160517 .nil))) (by decide +kernel)
private theorem row23505 : Covered 23505 23506 :=
  one (certified_pair (j:=23505) (d:=633) p8840888041 p8840889307 (by decide +kernel))
private theorem p8311 : Nat.Prime 8311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p2210410183 : Nat.Prime 2210410183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (2333, 1), (8311, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2333 (.cons p8311 .nil))))) (by decide +kernel)
private theorem p8841640733 : Nat.Prime 8841640733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2210410183, 1)]) (.cons p2 (.cons p2210410183 .nil)) (by decide +kernel)
private theorem p393521 : Nat.Prime 393521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (4919, 1)]) (.cons p2 (.cons p5 (.cons p4919 .nil))) (by decide +kernel)
private theorem p787043 : Nat.Prime 787043 :=
  certified_prime (a:=2) (f:=[(2, 1), (393521, 1)]) (.cons p2 (.cons p393521 .nil)) (by decide +kernel)
private theorem p8841641063 : Nat.Prime 8841641063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (137, 1), (787043, 1)]) (.cons p2 (.cons p41 (.cons p137 (.cons p787043 .nil)))) (by decide +kernel)
private theorem row23506 : Covered 23506 23507 :=
  one (certified_pair (j:=23506) (d:=165) p8841640733 p8841641063 (by decide +kernel))
private theorem p1105299101 : Nat.Prime 1105299101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (53, 1), (347, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p347 (.cons p601 .nil))))) (by decide +kernel)
private theorem p8842392809 : Nat.Prime 8842392809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1105299101, 1)]) (.cons p2 (.cons p1105299101 .nil)) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p98251 : Nat.Prime 98251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p8842393499 : Nat.Prime 8842393499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (2647, 1), (98251, 1)]) (.cons p2 (.cons p17 (.cons p2647 (.cons p98251 .nil)))) (by decide +kernel)
private theorem row23507 : Covered 23507 23508 :=
  one (certified_pair (j:=23507) (d:=345) p8842392809 p8842393499 (by decide +kernel))
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p66993523 : Nat.Prime 66993523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2029, 1), (5503, 1)]) (.cons p2 (.cons p3 (.cons p2029 (.cons p5503 .nil)))) (by decide +kernel)
private theorem p1473857507 : Nat.Prime 1473857507 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (66993523, 1)]) (.cons p2 (.cons p11 (.cons p66993523 .nil))) (by decide +kernel)
private theorem p8843145043 : Nat.Prime 8843145043 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (3, 1), (1473857507, 1)]) (.cons p2 (.cons p3 (.cons p1473857507 .nil))) (by decide +kernel)
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p8843145841 : Nat.Prime 8843145841 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 4), (5, 1), (419, 1), (3257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p419 (.cons p3257 .nil))))) (by decide +kernel)
private theorem row23508 : Covered 23508 23509 :=
  one (certified_pair (j:=23508) (d:=399) p8843145043 p8843145841 (by decide +kernel))
private theorem p8843897633 : Nat.Prime 8843897633 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (313, 1), (593, 1), (1489, 1)]) (.cons p2 (.cons p313 (.cons p593 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p47017 : Nat.Prime 47017 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p46546831 : Nat.Prime 46546831 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (47017, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47017 .nil))))) (by decide +kernel)
private theorem p8843897891 : Nat.Prime 8843897891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (46546831, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p46546831 .nil)))) (by decide +kernel)
private theorem row23509 : Covered 23509 23510 :=
  one (certified_pair (j:=23509) (d:=129) p8843897633 p8843897891 (by decide +kernel))
private theorem p552790621 : Nat.Prime 552790621 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (653, 1), (4703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p653 (.cons p4703 .nil))))) (by decide +kernel)
private theorem p8844649937 : Nat.Prime 8844649937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (552790621, 1)]) (.cons p2 (.cons p552790621 .nil)) (by decide +kernel)
private theorem p10691 : Nat.Prime 10691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1069, 1)]) (.cons p2 (.cons p5 (.cons p1069 .nil))) (by decide +kernel)
private theorem p21383 : Nat.Prime 21383 :=
  certified_prime (a:=5) (f:=[(2, 1), (10691, 1)]) (.cons p2 (.cons p10691 .nil)) (by decide +kernel)
private theorem p8844650291 : Nat.Prime 8844650291 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (311, 1), (21383, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p311 (.cons p21383 .nil)))))) (by decide +kernel)
private theorem row23510 : Covered 23510 23511 :=
  one (certified_pair (j:=23510) (d:=177) p8844649937 p8844650291 (by decide +kernel))
private theorem p491411201 : Nat.Prime 491411201 :=
  certified_prime (a:=11) (f:=[(2, 8), (5, 2), (7, 2), (1567, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1567 .nil)))) (by decide +kernel)
private theorem p8845401619 : Nat.Prime 8845401619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (491411201, 1)]) (.cons p2 (.cons p3 (.cons p491411201 .nil))) (by decide +kernel)
private theorem p184279237 : Nat.Prime 184279237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (277, 1), (55439, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p55439 .nil)))) (by decide +kernel)
private theorem p8845403377 : Nat.Prime 8845403377 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (184279237, 1)]) (.cons p2 (.cons p3 (.cons p184279237 .nil))) (by decide +kernel)
private theorem row23511 : Covered 23511 23512 :=
  one (certified_pair (j:=23511) (d:=879) p8845401619 p8845403377 (by decide +kernel))
private theorem p13619 : Nat.Prime 13619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p11 (.cons p619 .nil))) (by decide +kernel)
private theorem p27239 : Nat.Prime 27239 :=
  certified_prime (a:=7) (f:=[(2, 1), (13619, 1)]) (.cons p2 (.cons p13619 .nil)) (by decide +kernel)
private theorem p544781 : Nat.Prime 544781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (27239, 1)]) (.cons p2 (.cons p5 (.cons p27239 .nil))) (by decide +kernel)
private theorem p8846153879 : Nat.Prime 8846153879 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (23, 1), (353, 1), (544781, 1)]) (.cons p2 (.cons p23 (.cons p353 (.cons p544781 .nil)))) (by decide +kernel)
private theorem p8846155949 : Nat.Prime 8846155949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (23, 2), (47, 1), (97, 1), (131, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47 (.cons p97 (.cons p131 .nil)))))) (by decide +kernel)
private theorem row23512 : Covered 23512 23513 :=
  one (certified_pair (j:=23512) (d:=1035) p8846153879 p8846155949 (by decide +kernel))
private theorem p6277 : Nat.Prime 6277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p175757 : Nat.Prime 175757 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (6277, 1)]) (.cons p2 (.cons p7 (.cons p6277 .nil))) (by decide +kernel)
private theorem p4569683 : Nat.Prime 4569683 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (175757, 1)]) (.cons p2 (.cons p13 (.cons p175757 .nil))) (by decide +kernel)
private theorem p9139367 : Nat.Prime 9139367 :=
  certified_prime (a:=5) (f:=[(2, 1), (4569683, 1)]) (.cons p2 (.cons p4569683 .nil)) (by decide +kernel)
private theorem p8846907257 : Nat.Prime 8846907257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 2), (9139367, 1)]) (.cons p2 (.cons p11 (.cons p9139367 .nil))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p1105863433 : Nat.Prime 1105863433 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (59, 1), (179, 1), (4363, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p179 (.cons p4363 .nil))))) (by decide +kernel)
private theorem p4423453733 : Nat.Prime 4423453733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1105863433, 1)]) (.cons p2 (.cons p1105863433 .nil)) (by decide +kernel)
private theorem p8846907467 : Nat.Prime 8846907467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4423453733, 1)]) (.cons p2 (.cons p4423453733 .nil)) (by decide +kernel)
private theorem row23513 : Covered 23513 23514 :=
  one (certified_pair (j:=23513) (d:=105) p8846907257 p8846907467 (by decide +kernel))
private theorem p15913 : Nat.Prime 15913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8847659827 : Nat.Prime 8847659827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (23, 1), (79, 1), (15913, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p79 (.cons p15913 .nil)))))) (by decide +kernel)
private theorem p21391 : Nat.Prime 21391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p8847659857 : Nat.Prime 8847659857 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (1231, 1), (21391, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1231 (.cons p21391 .nil))))) (by decide +kernel)
private theorem row23514 : Covered 23514 23515 :=
  one (certified_pair (j:=23514) (d:=15) p8847659827 p8847659857 (by decide +kernel))
private theorem p11119 : Nat.Prime 11119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p74986537 : Nat.Prime 74986537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (281, 1), (11119, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p11119 .nil)))) (by decide +kernel)
private theorem p8848411367 : Nat.Prime 8848411367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 1), (74986537, 1)]) (.cons p2 (.cons p59 (.cons p74986537 .nil))) (by decide +kernel)
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p8848413341 : Nat.Prime 8848413341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (71, 1), (131, 1), (3659, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 (.cons p131 (.cons p3659 .nil)))))) (by decide +kernel)
private theorem row23515 : Covered 23515 23516 :=
  one (certified_pair (j:=23515) (d:=987) p8848411367 p8848413341 (by decide +kernel))
private theorem p8849164349 : Nat.Prime 8849164349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (37, 1), (61, 1), (2243, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p37 (.cons p61 (.cons p2243 .nil)))))) (by decide +kernel)
private theorem p8849165447 : Nat.Prime 8849165447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (61, 1), (1597, 1), (4129, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p1597 (.cons p4129 .nil))))) (by decide +kernel)
private theorem row23516 : Covered 23516 23517 :=
  one (certified_pair (j:=23516) (d:=549) p8849164349 p8849165447 (by decide +kernel))
private theorem p26479 : Nat.Prime 26479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1471, 1)]) (.cons p2 (.cons p3 (.cons p1471 .nil))) (by decide +kernel)
private theorem p67044829 : Nat.Prime 67044829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (211, 1), (26479, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p26479 .nil)))) (by decide +kernel)
private theorem p8849917429 : Nat.Prime 8849917429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (67044829, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67044829 .nil)))) (by decide +kernel)
private theorem p961529 : Nat.Prime 961529 :=
  certified_prime (a:=3) (f:=[(2, 3), (263, 1), (457, 1)]) (.cons p2 (.cons p263 (.cons p457 .nil))) (by decide +kernel)
private theorem p1923059 : Nat.Prime 1923059 :=
  certified_prime (a:=2) (f:=[(2, 1), (961529, 1)]) (.cons p2 (.cons p961529 .nil)) (by decide +kernel)
private theorem p8849917519 : Nat.Prime 8849917519 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (59, 1), (1923059, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p1923059 .nil))))) (by decide +kernel)
private theorem row23517 : Covered 23517 23518 :=
  one (certified_pair (j:=23517) (d:=45) p8849917429 p8849917519 (by decide +kernel))
private theorem p21587 : Nat.Prime 21587 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (251, 1)]) (.cons p2 (.cons p43 (.cons p251 .nil))) (by decide +kernel)
private theorem p8850670001 : Nat.Prime 8850670001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 4), (41, 1), (21587, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p21587 .nil)))) (by decide +kernel)
private theorem p8923 : Nat.Prime 8923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p1487 .nil))) (by decide +kernel)
private theorem p22543 : Nat.Prime 22543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p495947 : Nat.Prime 495947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (22543, 1)]) (.cons p2 (.cons p11 (.cons p22543 .nil))) (by decide +kernel)
private theorem p8850670163 : Nat.Prime 8850670163 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (8923, 1), (495947, 1)]) (.cons p2 (.cons p8923 (.cons p495947 .nil))) (by decide +kernel)
private theorem row23518 : Covered 23518 23519 :=
  one (certified_pair (j:=23518) (d:=81) p8850670001 p8850670163 (by decide +kernel))
private theorem p1597153 : Nat.Prime 1597153 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (127, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p131 .nil)))) (by decide +kernel)
private theorem p8851421927 : Nat.Prime 8851421927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (163, 1), (1597153, 1)]) (.cons p2 (.cons p17 (.cons p163 (.cons p1597153 .nil)))) (by decide +kernel)
private theorem p31079 : Nat.Prime 31079 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (379, 1)]) (.cons p2 (.cons p41 (.cons p379 .nil))) (by decide +kernel)
private theorem p8851423517 : Nat.Prime 8851423517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (5477, 1), (31079, 1)]) (.cons p2 (.cons p13 (.cons p5477 (.cons p31079 .nil)))) (by decide +kernel)
private theorem row23519 : Covered 23519 23520 :=
  one (certified_pair (j:=23519) (d:=795) p8851421927 p8851423517 (by decide +kernel))
private theorem p176521 : Nat.Prime 176521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p8852175109 : Nat.Prime 8852175109 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (199, 1), (176521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p199 (.cons p176521 .nil))))) (by decide +kernel)
private theorem p243781 : Nat.Prime 243781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p239 .nil))))) (by decide +kernel)
private theorem p1475362613 : Nat.Prime 1475362613 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1), (243781, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p243781 .nil)))) (by decide +kernel)
private theorem p8852175679 : Nat.Prime 8852175679 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1475362613, 1)]) (.cons p2 (.cons p3 (.cons p1475362613 .nil))) (by decide +kernel)
private theorem row23520 : Covered 23520 23521 :=
  one (certified_pair (j:=23520) (d:=285) p8852175109 p8852175679 (by decide +kernel))
private theorem p4426463813 : Nat.Prime 4426463813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (1063, 1), (25391, 1)]) (.cons p2 (.cons p41 (.cons p1063 (.cons p25391 .nil)))) (by decide +kernel)
private theorem p8852927627 : Nat.Prime 8852927627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4426463813, 1)]) (.cons p2 (.cons p4426463813 .nil)) (by decide +kernel)
private theorem p15451 : Nat.Prime 15451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p8852928569 : Nat.Prime 8852928569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (383, 1), (15451, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p383 (.cons p15451 .nil))))) (by decide +kernel)
private theorem row23521 : Covered 23521 23522 :=
  one (certified_pair (j:=23521) (d:=471) p8852927627 p8852928569 (by decide +kernel))
private theorem p241271 : Nat.Prime 241271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (1049, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1049 .nil)))) (by decide +kernel)
private theorem p402440029 : Nat.Prime 402440029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1), (241271, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p241271 .nil)))) (by decide +kernel)
private theorem p8853680639 : Nat.Prime 8853680639 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (402440029, 1)]) (.cons p2 (.cons p11 (.cons p402440029 .nil))) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p28051 : Nat.Prime 28051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p8853681029 : Nat.Prime 8853681029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (4153, 1), (28051, 1)]) (.cons p2 (.cons p19 (.cons p4153 (.cons p28051 .nil)))) (by decide +kernel)
private theorem row23522 : Covered 23522 23523 :=
  one (certified_pair (j:=23522) (d:=195) p8853680639 p8853681029 (by decide +kernel))
private theorem p7841 : Nat.Prime 7841 :=
  certified_prime (a:=12) (f:=[(2, 5), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p491912977 : Nat.Prime 491912977 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1307, 1), (7841, 1)]) (.cons p2 (.cons p3 (.cons p1307 (.cons p7841 .nil)))) (by decide +kernel)
private theorem p8854433587 : Nat.Prime 8854433587 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (491912977, 1)]) (.cons p2 (.cons p3 (.cons p491912977 .nil))) (by decide +kernel)
private theorem p26352481 : Nat.Prime 26352481 :=
  certified_prime (a:=37) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (11, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p23 (.cons p31 .nil))))))) (by decide +kernel)
private theorem p8854433617 : Nat.Prime 8854433617 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (26352481, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p26352481 .nil)))) (by decide +kernel)
private theorem row23523 : Covered 23523 23524 :=
  one (certified_pair (j:=23523) (d:=15) p8854433587 p8854433617 (by decide +kernel))
private theorem p373007 : Nat.Prime 373007 :=
  certified_prime (a:=5) (f:=[(2, 1), (421, 1), (443, 1)]) (.cons p2 (.cons p421 (.cons p443 .nil))) (by decide +kernel)
private theorem p4427593091 : Nat.Prime 4427593091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (1187, 1), (373007, 1)]) (.cons p2 (.cons p5 (.cons p1187 (.cons p373007 .nil)))) (by decide +kernel)
private theorem p8855186183 : Nat.Prime 8855186183 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4427593091, 1)]) (.cons p2 (.cons p4427593091 .nil)) (by decide +kernel)
private theorem p209441 : Nat.Prime 209441 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p418883 : Nat.Prime 418883 :=
  certified_prime (a:=2) (f:=[(2, 1), (209441, 1)]) (.cons p2 (.cons p209441 .nil)) (by decide +kernel)
private theorem p8855186621 : Nat.Prime 8855186621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (151, 1), (418883, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p151 (.cons p418883 .nil))))) (by decide +kernel)
private theorem row23524 : Covered 23524 23525 :=
  one (certified_pair (j:=23524) (d:=219) p8855186183 p8855186621 (by decide +kernel))
private theorem p393143 : Nat.Prime 393143 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (31, 1), (373, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p373 .nil)))) (by decide +kernel)
private theorem p8855939219 : Nat.Prime 8855939219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (1609, 1), (393143, 1)]) (.cons p2 (.cons p7 (.cons p1609 (.cons p393143 .nil)))) (by decide +kernel)
private theorem p33289 : Nat.Prime 33289 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 .nil)))) (by decide +kernel)
private theorem p8855939249 : Nat.Prime 8855939249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (1279, 1), (33289, 1)]) (.cons p2 (.cons p13 (.cons p1279 (.cons p33289 .nil)))) (by decide +kernel)
private theorem row23525 : Covered 23525 23526 :=
  one (certified_pair (j:=23525) (d:=15) p8855939219 p8855939249 (by decide +kernel))
private theorem p16333 : Nat.Prime 16333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p359327 : Nat.Prime 359327 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (16333, 1)]) (.cons p2 (.cons p11 (.cons p16333 .nil))) (by decide +kernel)
private theorem p56773667 : Nat.Prime 56773667 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (359327, 1)]) (.cons p2 (.cons p79 (.cons p359327 .nil))) (by decide +kernel)
private theorem p1476115343 : Nat.Prime 1476115343 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (56773667, 1)]) (.cons p2 (.cons p13 (.cons p56773667 .nil))) (by decide +kernel)
private theorem p8856692059 : Nat.Prime 8856692059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1476115343, 1)]) (.cons p2 (.cons p3 (.cons p1476115343 .nil))) (by decide +kernel)
private theorem p300757 : Nat.Prime 300757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p353 .nil)))) (by decide +kernel)
private theorem p8856692137 : Nat.Prime 8856692137 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (409, 1), (300757, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p300757 .nil)))) (by decide +kernel)
private theorem row23526 : Covered 23526 23527 :=
  one (certified_pair (j:=23526) (d:=39) p8856692059 p8856692137 (by decide +kernel))
private theorem p80713 : Nat.Prime 80713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (19, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p59 .nil)))) (by decide +kernel)
private theorem p28572403 : Nat.Prime 28572403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (80713, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p80713 .nil)))) (by decide +kernel)
private theorem p8857444931 : Nat.Prime 8857444931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (28572403, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p28572403 .nil)))) (by decide +kernel)
private theorem p59119 : Nat.Prime 59119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p167 .nil)))) (by decide +kernel)
private theorem p8857445057 : Nat.Prime 8857445057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (2341, 1), (59119, 1)]) (.cons p2 (.cons p2341 (.cons p59119 .nil))) (by decide +kernel)
private theorem row23527 : Covered 23527 23528 :=
  one (certified_pair (j:=23527) (d:=63) p8857444931 p8857445057 (by decide +kernel))
private theorem p56911 : Nat.Prime 56911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p271 .nil))))) (by decide +kernel)
private theorem p8858197151 : Nat.Prime 8858197151 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (283, 1), (56911, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p283 (.cons p56911 .nil))))) (by decide +kernel)
private theorem p8858198693 : Nat.Prime 8858198693 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (97, 1), (127, 1), (421, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p97 (.cons p127 (.cons p421 .nil)))))) (by decide +kernel)
private theorem row23528 : Covered 23528 23529 :=
  one (certified_pair (j:=23528) (d:=771) p8858197151 p8858198693 (by decide +kernel))
private theorem p88609 : Nat.Prime 88609 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p8858950603 : Nat.Prime 8858950603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (877, 1), (88609, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p877 (.cons p88609 .nil))))) (by decide +kernel)
private theorem p24181 : Nat.Prime 24181 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p8858951161 : Nat.Prime 8858951161 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (43, 1), (71, 1), (24181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p71 (.cons p24181 .nil)))))) (by decide +kernel)
private theorem row23529 : Covered 23529 23530 :=
  one (certified_pair (j:=23529) (d:=279) p8858950603 p8858951161 (by decide +kernel))
private theorem p27686573 : Nat.Prime 27686573 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (47, 1), (337, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p47 (.cons p337 .nil))))) (by decide +kernel)
private theorem p8859703361 : Nat.Prime 8859703361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (27686573, 1)]) (.cons p2 (.cons p5 (.cons p27686573 .nil))) (by decide +kernel)
private theorem p11261 : Nat.Prime 11261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (563, 1)]) (.cons p2 (.cons p5 (.cons p563 .nil))) (by decide +kernel)
private theorem p340757861 : Nat.Prime 340757861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (89, 1), (11261, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p89 (.cons p11261 .nil))))) (by decide +kernel)
private theorem p8859704387 : Nat.Prime 8859704387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (340757861, 1)]) (.cons p2 (.cons p13 (.cons p340757861 .nil))) (by decide +kernel)
private theorem row23530 : Covered 23530 23531 :=
  one (certified_pair (j:=23530) (d:=513) p8859703361 p8859704387 (by decide +kernel))
private theorem p18899 : Nat.Prime 18899 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (859, 1)]) (.cons p2 (.cons p11 (.cons p859 .nil))) (by decide +kernel)
private theorem p13758473 : Nat.Prime 13758473 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (18899, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p18899 .nil)))) (by decide +kernel)
private theorem p8860456613 : Nat.Prime 8860456613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (13758473, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p13758473 .nil)))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p18593 : Nat.Prime 18593 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p40644299 : Nat.Prime 40644299 :=
  certified_prime (a:=2) (f:=[(2, 1), (1093, 1), (18593, 1)]) (.cons p2 (.cons p1093 (.cons p18593 .nil))) (by decide +kernel)
private theorem p8860457183 : Nat.Prime 8860457183 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (109, 1), (40644299, 1)]) (.cons p2 (.cons p109 (.cons p40644299 .nil))) (by decide +kernel)
private theorem row23531 : Covered 23531 23532 :=
  one (certified_pair (j:=23531) (d:=285) p8860456613 p8860457183 (by decide +kernel))
private theorem p30851 : Nat.Prime 30851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (617, 1)]) (.cons p2 (.cons p5 (.cons p617 .nil))) (by decide +kernel)
private theorem p8861209327 : Nat.Prime 8861209327 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 6), (197, 1), (30851, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p30851 .nil)))) (by decide +kernel)
private theorem p69467 : Nat.Prime 69467 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (739, 1)]) (.cons p2 (.cons p47 (.cons p739 .nil))) (by decide +kernel)
private theorem p147686843 : Nat.Prime 147686843 :=
  certified_prime (a:=2) (f:=[(2, 1), (1063, 1), (69467, 1)]) (.cons p2 (.cons p1063 (.cons p69467 .nil))) (by decide +kernel)
private theorem p8861210581 : Nat.Prime 8861210581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (147686843, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p147686843 .nil)))) (by decide +kernel)
private theorem row23532 : Covered 23532 23533 :=
  one (certified_pair (j:=23532) (d:=627) p8861209327 p8861210581 (by decide +kernel))
private theorem p4156643 : Nat.Prime 4156643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (367, 1), (809, 1)]) (.cons p2 (.cons p7 (.cons p367 (.cons p809 .nil)))) (by decide +kernel)
private theorem p8861962877 : Nat.Prime 8861962877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (41, 1), (4156643, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p4156643 .nil)))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p123653 : Nat.Prime 123653 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1627, 1)]) (.cons p2 (.cons p19 (.cons p1627 .nil))) (by decide +kernel)
private theorem p4430981603 : Nat.Prime 4430981603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (23, 1), (41, 1), (123653, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p41 (.cons p123653 .nil))))) (by decide +kernel)
private theorem p8861963207 : Nat.Prime 8861963207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4430981603, 1)]) (.cons p2 (.cons p4430981603 .nil)) (by decide +kernel)
private theorem row23533 : Covered 23533 23534 :=
  one (certified_pair (j:=23533) (d:=165) p8861962877 p8861963207 (by decide +kernel))
private theorem p12163 : Nat.Prime 12163 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p2027 .nil))) (by decide +kernel)
private theorem p8862715907 : Nat.Prime 8862715907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 2), (3011, 1), (12163, 1)]) (.cons p2 (.cons p11 (.cons p3011 (.cons p12163 .nil)))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p8862716417 : Nat.Prime 8862716417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 9), (3607, 1), (4799, 1)]) (.cons p2 (.cons p3607 (.cons p4799 .nil))) (by decide +kernel)
private theorem row23534 : Covered 23534 23535 :=
  one (certified_pair (j:=23534) (d:=255) p8862715907 p8862716417 (by decide +kernel))
private theorem p177917 : Nat.Prime 177917 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (2341, 1)]) (.cons p2 (.cons p19 (.cons p2341 .nil))) (by decide +kernel)
private theorem p8863469107 : Nat.Prime 8863469107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 2), (23, 1), (177917, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p177917 .nil))))) (by decide +kernel)
private theorem p8863469521 : Nat.Prime 8863469521 :=
  certified_prime_with_fuel (fuel:=34) (a:=71) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (23, 1), (29, 1), (3257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 (.cons p29 (.cons p3257 .nil))))))) (by decide +kernel)
private theorem row23535 : Covered 23535 23536 :=
  one (certified_pair (j:=23535) (d:=207) p8863469107 p8863469521 (by decide +kernel))
private theorem p6257 : Nat.Prime 6257 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (23, 1)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p1739447 : Nat.Prime 1739447 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (6257, 1)]) (.cons p2 (.cons p139 (.cons p6257 .nil))) (by decide +kernel)
private theorem p24352259 : Nat.Prime 24352259 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1739447, 1)]) (.cons p2 (.cons p7 (.cons p1739447 .nil))) (by decide +kernel)
private theorem p48704519 : Nat.Prime 48704519 :=
  certified_prime (a:=13) (f:=[(2, 1), (24352259, 1)]) (.cons p2 (.cons p24352259 .nil)) (by decide +kernel)
private theorem p8864222459 : Nat.Prime 8864222459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (48704519, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p48704519 .nil)))) (by decide +kernel)
private theorem p241453 : Nat.Prime 241453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p353 .nil)))) (by decide +kernel)
private theorem p8864222537 : Nat.Prime 8864222537 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (13, 1), (353, 1), (241453, 1)]) (.cons p2 (.cons p13 (.cons p353 (.cons p241453 .nil)))) (by decide +kernel)
private theorem row23536 : Covered 23536 23537 :=
  one (certified_pair (j:=23536) (d:=39) p8864222459 p8864222537 (by decide +kernel))
private theorem p23537 : Nat.Prime 23537 :=
  certified_prime (a:=3) (f:=[(2, 4), (1471, 1)]) (.cons p2 (.cons p1471 .nil)) (by decide +kernel)
private theorem p8864975681 : Nat.Prime 8864975681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (11, 1), (107, 1), (23537, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p107 (.cons p23537 .nil))))) (by decide +kernel)
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p252319 : Nat.Prime 252319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (3823, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3823 .nil)))) (by decide +kernel)
private theorem p8864975747 : Nat.Prime 8864975747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (1597, 1), (252319, 1)]) (.cons p2 (.cons p11 (.cons p1597 (.cons p252319 .nil)))) (by decide +kernel)
private theorem row23537 : Covered 23537 23538 :=
  one (certified_pair (j:=23537) (d:=33) p8864975681 p8864975747 (by decide +kernel))
private theorem p2662381 : Nat.Prime 2662381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2113 .nil))))) (by decide +kernel)
private theorem p8865728731 : Nat.Prime 8865728731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (37, 1), (2662381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p2662381 .nil))))) (by decide +kernel)
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p8865729193 : Nat.Prime 8865729193 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (2267, 1), (3467, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p2267 (.cons p3467 .nil))))) (by decide +kernel)
private theorem row23538 : Covered 23538 23539 :=
  one (certified_pair (j:=23538) (d:=231) p8865728731 p8865729193 (by decide +kernel))
private theorem p28573 : Nat.Prime 28573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2381, 1)]) (.cons p2 (.cons p3 (.cons p2381 .nil))) (by decide +kernel)
private theorem p171439 : Nat.Prime 171439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (28573, 1)]) (.cons p2 (.cons p3 (.cons p28573 .nil))) (by decide +kernel)
private theorem p8866482203 : Nat.Prime 8866482203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (1361, 1), (171439, 1)]) (.cons p2 (.cons p19 (.cons p1361 (.cons p171439 .nil)))) (by decide +kernel)
private theorem p58937 : Nat.Prime 58937 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (139, 1)]) (.cons p2 (.cons p53 (.cons p139 .nil))) (by decide +kernel)
private theorem p8866482281 : Nat.Prime 8866482281 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (3761, 1), (58937, 1)]) (.cons p2 (.cons p5 (.cons p3761 (.cons p58937 .nil)))) (by decide +kernel)
private theorem row23539 : Covered 23539 23540 :=
  one (certified_pair (j:=23539) (d:=39) p8866482203 p8866482281 (by decide +kernel))
private theorem p14149 : Nat.Prime 14149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p8867234897 : Nat.Prime 8867234897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (23, 1), (131, 1), (14149, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p131 (.cons p14149 .nil))))) (by decide +kernel)
private theorem p6143 : Nat.Prime 6143 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p37 (.cons p83 .nil))) (by decide +kernel)
private theorem p8867236211 : Nat.Prime 8867236211 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (1213, 1), (6143, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p1213 (.cons p6143 .nil)))))) (by decide +kernel)
private theorem row23540 : Covered 23540 23541 :=
  one (certified_pair (j:=23540) (d:=657) p8867234897 p8867236211 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p1477998127 : Nat.Prime 1477998127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (1427, 1), (5231, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1427 (.cons p5231 .nil))))) (by decide +kernel)
private theorem p8867988763 : Nat.Prime 8867988763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1477998127, 1)]) (.cons p2 (.cons p3 (.cons p1477998127 .nil))) (by decide +kernel)
private theorem p7540807 : Nat.Prime 7540807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1973 .nil))))) (by decide +kernel)
private theorem p8867989033 : Nat.Prime 8867989033 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (7540807, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7540807 .nil)))) (by decide +kernel)
private theorem row23541 : Covered 23541 23542 :=
  one (certified_pair (j:=23541) (d:=135) p8867988763 p8867989033 (by decide +kernel))
private theorem p183299 : Nat.Prime 183299 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (2477, 1)]) (.cons p2 (.cons p37 (.cons p2477 .nil))) (by decide +kernel)
private theorem p3299383 : Nat.Prime 3299383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (183299, 1)]) (.cons p2 (.cons p3 (.cons p183299 .nil))) (by decide +kernel)
private theorem p79185193 : Nat.Prime 79185193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3299383, 1)]) (.cons p2 (.cons p3 (.cons p3299383 .nil))) (by decide +kernel)
private theorem p8868741617 : Nat.Prime 8868741617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (79185193, 1)]) (.cons p2 (.cons p7 (.cons p79185193 .nil))) (by decide +kernel)
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p8868742931 : Nat.Prime 8868742931 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (173, 1), (1021, 1), (5021, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p1021 (.cons p5021 .nil))))) (by decide +kernel)
private theorem row23542 : Covered 23542 23543 :=
  one (certified_pair (j:=23542) (d:=657) p8868741617 p8868742931 (by decide +kernel))
private theorem p277171691 : Nat.Prime 277171691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (241, 1), (2447, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p241 (.cons p2447 .nil))))) (by decide +kernel)
private theorem p8869494113 : Nat.Prime 8869494113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (277171691, 1)]) (.cons p2 (.cons p277171691 .nil)) (by decide +kernel)
private theorem p35477989 : Nat.Prime 35477989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (53, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p53 (.cons p613 .nil)))))) (by decide +kernel)
private theorem p8869497251 : Nat.Prime 8869497251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 3), (35477989, 1)]) (.cons p2 (.cons p5 (.cons p35477989 .nil))) (by decide +kernel)
private theorem row23543 : Covered 23543 23544 :=
  one (certified_pair (j:=23543) (d:=1569) p8869494113 p8869497251 (by decide +kernel))
private theorem p8870249071 : Nat.Prime 8870249071 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (53, 1), (503, 1), (3697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p503 (.cons p3697 .nil)))))) (by decide +kernel)
private theorem p47527 : Nat.Prime 47527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 2)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p8870249173 : Nat.Prime 8870249173 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (103, 1), (151, 1), (47527, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p151 (.cons p47527 .nil))))) (by decide +kernel)
private theorem row23544 : Covered 23544 23545 :=
  one (certified_pair (j:=23544) (d:=51) p8870249071 p8870249173 (by decide +kernel))
private theorem p14723 : Nat.Prime 14723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (433, 1)]) (.cons p2 (.cons p17 (.cons p433 .nil))) (by decide +kernel)
private theorem p88339 : Nat.Prime 88339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14723, 1)]) (.cons p2 (.cons p3 (.cons p14723 .nil))) (by decide +kernel)
private theorem p8871002381 : Nat.Prime 8871002381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (5021, 1), (88339, 1)]) (.cons p2 (.cons p5 (.cons p5021 (.cons p88339 .nil)))) (by decide +kernel)
private theorem p1417093 : Nat.Prime 1417093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (269, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p439 .nil)))) (by decide +kernel)
private theorem p14170931 : Nat.Prime 14170931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1417093, 1)]) (.cons p2 (.cons p5 (.cons p1417093 .nil))) (by decide +kernel)
private theorem p8871002807 : Nat.Prime 8871002807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (313, 1), (14170931, 1)]) (.cons p2 (.cons p313 (.cons p14170931 .nil))) (by decide +kernel)
private theorem row23545 : Covered 23545 23546 :=
  one (certified_pair (j:=23545) (d:=213) p8871002381 p8871002807 (by decide +kernel))
private theorem p403261633 : Nat.Prime 403261633 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (109, 1), (2141, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p2141 .nil)))) (by decide +kernel)
private theorem p8871755927 : Nat.Prime 8871755927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (403261633, 1)]) (.cons p2 (.cons p11 (.cons p403261633 .nil))) (by decide +kernel)
private theorem p8871756269 : Nat.Prime 8871756269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (103, 1), (181, 1), (271, 1), (439, 1)]) (.cons p2 (.cons p103 (.cons p181 (.cons p271 (.cons p439 .nil))))) (by decide +kernel)
private theorem row23546 : Covered 23546 23547 :=
  one (certified_pair (j:=23546) (d:=171) p8871755927 p8871756269 (by decide +kernel))
private theorem p3520837 : Nat.Prime 3520837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (17, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p523 .nil))))) (by decide +kernel)
private theorem p8872509241 : Nat.Prime 8872509241 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (3520837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3520837 .nil))))) (by decide +kernel)
private theorem p13443197 : Nat.Prime 13443197 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (419, 1), (617, 1)]) (.cons p2 (.cons p13 (.cons p419 (.cons p617 .nil)))) (by decide +kernel)
private theorem p1478751671 : Nat.Prime 1478751671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (13443197, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13443197 .nil)))) (by decide +kernel)
private theorem p8872510027 : Nat.Prime 8872510027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1478751671, 1)]) (.cons p2 (.cons p3 (.cons p1478751671 .nil))) (by decide +kernel)
private theorem row23547 : Covered 23547 23548 :=
  one (certified_pair (j:=23547) (d:=393) p8872509241 p8872510027 (by decide +kernel))
private theorem p18757 : Nat.Prime 18757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (521, 1)]) (.cons p2 (.cons p3 (.cons p521 .nil))) (by decide +kernel)
private theorem p5176933 : Nat.Prime 5176933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (18757, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p18757 .nil)))) (by decide +kernel)
private theorem p8873263163 : Nat.Prime 8873263163 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (857, 1), (5176933, 1)]) (.cons p2 (.cons p857 (.cons p5176933 .nil))) (by decide +kernel)
private theorem p59809 : Nat.Prime 59809 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p8873263241 : Nat.Prime 8873263241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (3709, 1), (59809, 1)]) (.cons p2 (.cons p5 (.cons p3709 (.cons p59809 .nil)))) (by decide +kernel)
private theorem row23548 : Covered 23548 23549 :=
  one (certified_pair (j:=23548) (d:=39) p8873263163 p8873263241 (by decide +kernel))
private theorem p17264623 : Nat.Prime 17264623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (193, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p193 (.cons p877 .nil))))) (by decide +kernel)
private theorem p8874016223 : Nat.Prime 8874016223 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (257, 1), (17264623, 1)]) (.cons p2 (.cons p257 (.cons p17264623 .nil))) (by decide +kernel)
private theorem p344221 : Nat.Prime 344221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5737 .nil)))) (by decide +kernel)
private theorem p8874017381 : Nat.Prime 8874017381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (1289, 1), (344221, 1)]) (.cons p2 (.cons p5 (.cons p1289 (.cons p344221 .nil)))) (by decide +kernel)
private theorem row23549 : Covered 23549 23550 :=
  one (certified_pair (j:=23549) (d:=579) p8874016223 p8874017381 (by decide +kernel))
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p384289 : Nat.Prime 384289 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p4003 .nil))) (by decide +kernel)
private theorem p8874770167 : Nat.Prime 8874770167 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (1283, 1), (384289, 1)]) (.cons p2 (.cons p3 (.cons p1283 (.cons p384289 .nil)))) (by decide +kernel)
private theorem p94513 : Nat.Prime 94513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 .nil)))) (by decide +kernel)
private theorem p8874770701 : Nat.Prime 8874770701 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (313, 1), (94513, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 (.cons p94513 .nil))))) (by decide +kernel)
private theorem row23550 : Covered 23550 23551 :=
  one (certified_pair (j:=23550) (d:=267) p8874770167 p8874770701 (by decide +kernel))
private theorem p38903 : Nat.Prime 38903 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (367, 1)]) (.cons p2 (.cons p53 (.cons p367 .nil))) (by decide +kernel)
private theorem p233419 : Nat.Prime 233419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (38903, 1)]) (.cons p2 (.cons p3 (.cons p38903 .nil))) (by decide +kernel)
private theorem p4437762029 : Nat.Prime 4437762029 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 2), (97, 1), (233419, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p233419 .nil)))) (by decide +kernel)
private theorem p8875524059 : Nat.Prime 8875524059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4437762029, 1)]) (.cons p2 (.cons p4437762029 .nil)) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p1109440517 : Nat.Prime 1109440517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1663, 1), (166783, 1)]) (.cons p2 (.cons p1663 (.cons p166783 .nil))) (by decide +kernel)
private theorem p8875524137 : Nat.Prime 8875524137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1109440517, 1)]) (.cons p2 (.cons p1109440517 .nil)) (by decide +kernel)
private theorem row23551 : Covered 23551 23552 :=
  one (certified_pair (j:=23551) (d:=39) p8875524059 p8875524137 (by decide +kernel))

theorem block23040 : Covered 23040 23552 :=
  (join (join (join (join (join (join (join (join (join row23040 row23041) (join row23042 row23043)) (join (join row23044 row23045) (join row23046 row23047))) (join (join (join row23048 row23049) (join row23050 row23051)) (join (join row23052 row23053) (join row23054 row23055)))) (join (join (join (join row23056 row23057) (join row23058 row23059)) (join (join row23060 row23061) (join row23062 row23063))) (join (join (join row23064 row23065) (join row23066 row23067)) (join (join row23068 row23069) (join row23070 row23071))))) (join (join (join (join (join row23072 row23073) (join row23074 row23075)) (join (join row23076 row23077) (join row23078 row23079))) (join (join (join row23080 row23081) (join row23082 row23083)) (join (join row23084 row23085) (join row23086 row23087)))) (join (join (join (join row23088 row23089) (join row23090 row23091)) (join (join row23092 row23093) (join row23094 row23095))) (join (join (join row23096 row23097) (join row23098 row23099)) (join (join row23100 row23101) (join row23102 row23103)))))) (join (join (join (join (join (join row23104 row23105) (join row23106 row23107)) (join (join row23108 row23109) (join row23110 row23111))) (join (join (join row23112 row23113) (join row23114 row23115)) (join (join row23116 row23117) (join row23118 row23119)))) (join (join (join (join row23120 row23121) (join row23122 row23123)) (join (join row23124 row23125) (join row23126 row23127))) (join (join (join row23128 row23129) (join row23130 row23131)) (join (join row23132 row23133) (join row23134 row23135))))) (join (join (join (join (join row23136 row23137) (join row23138 row23139)) (join (join row23140 row23141) (join row23142 row23143))) (join (join (join row23144 row23145) (join row23146 row23147)) (join (join row23148 row23149) (join row23150 row23151)))) (join (join (join (join row23152 row23153) (join row23154 row23155)) (join (join row23156 row23157) (join row23158 row23159))) (join (join (join row23160 row23161) (join row23162 row23163)) (join (join row23164 row23165) (join row23166 row23167))))))) (join (join (join (join (join (join (join row23168 row23169) (join row23170 row23171)) (join (join row23172 row23173) (join row23174 row23175))) (join (join (join row23176 row23177) (join row23178 row23179)) (join (join row23180 row23181) (join row23182 row23183)))) (join (join (join (join row23184 row23185) (join row23186 row23187)) (join (join row23188 row23189) (join row23190 row23191))) (join (join (join row23192 row23193) (join row23194 row23195)) (join (join row23196 row23197) (join row23198 row23199))))) (join (join (join (join (join row23200 row23201) (join row23202 row23203)) (join (join row23204 row23205) (join row23206 row23207))) (join (join (join row23208 row23209) (join row23210 row23211)) (join (join row23212 row23213) (join row23214 row23215)))) (join (join (join (join row23216 row23217) (join row23218 row23219)) (join (join row23220 row23221) (join row23222 row23223))) (join (join (join row23224 row23225) (join row23226 row23227)) (join (join row23228 row23229) (join row23230 row23231)))))) (join (join (join (join (join (join row23232 row23233) (join row23234 row23235)) (join (join row23236 row23237) (join row23238 row23239))) (join (join (join row23240 row23241) (join row23242 row23243)) (join (join row23244 row23245) (join row23246 row23247)))) (join (join (join (join row23248 row23249) (join row23250 row23251)) (join (join row23252 row23253) (join row23254 row23255))) (join (join (join row23256 row23257) (join row23258 row23259)) (join (join row23260 row23261) (join row23262 row23263))))) (join (join (join (join (join row23264 row23265) (join row23266 row23267)) (join (join row23268 row23269) (join row23270 row23271))) (join (join (join row23272 row23273) (join row23274 row23275)) (join (join row23276 row23277) (join row23278 row23279)))) (join (join (join (join row23280 row23281) (join row23282 row23283)) (join (join row23284 row23285) (join row23286 row23287))) (join (join (join row23288 row23289) (join row23290 row23291)) (join (join row23292 row23293) (join row23294 row23295)))))))) (join (join (join (join (join (join (join (join row23296 row23297) (join row23298 row23299)) (join (join row23300 row23301) (join row23302 row23303))) (join (join (join row23304 row23305) (join row23306 row23307)) (join (join row23308 row23309) (join row23310 row23311)))) (join (join (join (join row23312 row23313) (join row23314 row23315)) (join (join row23316 row23317) (join row23318 row23319))) (join (join (join row23320 row23321) (join row23322 row23323)) (join (join row23324 row23325) (join row23326 row23327))))) (join (join (join (join (join row23328 row23329) (join row23330 row23331)) (join (join row23332 row23333) (join row23334 row23335))) (join (join (join row23336 row23337) (join row23338 row23339)) (join (join row23340 row23341) (join row23342 row23343)))) (join (join (join (join row23344 row23345) (join row23346 row23347)) (join (join row23348 row23349) (join row23350 row23351))) (join (join (join row23352 row23353) (join row23354 row23355)) (join (join row23356 row23357) (join row23358 row23359)))))) (join (join (join (join (join (join row23360 row23361) (join row23362 row23363)) (join (join row23364 row23365) (join row23366 row23367))) (join (join (join row23368 row23369) (join row23370 row23371)) (join (join row23372 row23373) (join row23374 row23375)))) (join (join (join (join row23376 row23377) (join row23378 row23379)) (join (join row23380 row23381) (join row23382 row23383))) (join (join (join row23384 row23385) (join row23386 row23387)) (join (join row23388 row23389) (join row23390 row23391))))) (join (join (join (join (join row23392 row23393) (join row23394 row23395)) (join (join row23396 row23397) (join row23398 row23399))) (join (join (join row23400 row23401) (join row23402 row23403)) (join (join row23404 row23405) (join row23406 row23407)))) (join (join (join (join row23408 row23409) (join row23410 row23411)) (join (join row23412 row23413) (join row23414 row23415))) (join (join (join row23416 row23417) (join row23418 row23419)) (join (join row23420 row23421) (join row23422 row23423))))))) (join (join (join (join (join (join (join row23424 row23425) (join row23426 row23427)) (join (join row23428 row23429) (join row23430 row23431))) (join (join (join row23432 row23433) (join row23434 row23435)) (join (join row23436 row23437) (join row23438 row23439)))) (join (join (join (join row23440 row23441) (join row23442 row23443)) (join (join row23444 row23445) (join row23446 row23447))) (join (join (join row23448 row23449) (join row23450 row23451)) (join (join row23452 row23453) (join row23454 row23455))))) (join (join (join (join (join row23456 row23457) (join row23458 row23459)) (join (join row23460 row23461) (join row23462 row23463))) (join (join (join row23464 row23465) (join row23466 row23467)) (join (join row23468 row23469) (join row23470 row23471)))) (join (join (join (join row23472 row23473) (join row23474 row23475)) (join (join row23476 row23477) (join row23478 row23479))) (join (join (join row23480 row23481) (join row23482 row23483)) (join (join row23484 row23485) (join row23486 row23487)))))) (join (join (join (join (join (join row23488 row23489) (join row23490 row23491)) (join (join row23492 row23493) (join row23494 row23495))) (join (join (join row23496 row23497) (join row23498 row23499)) (join (join row23500 row23501) (join row23502 row23503)))) (join (join (join (join row23504 row23505) (join row23506 row23507)) (join (join row23508 row23509) (join row23510 row23511))) (join (join (join row23512 row23513) (join row23514 row23515)) (join (join row23516 row23517) (join row23518 row23519))))) (join (join (join (join (join row23520 row23521) (join row23522 row23523)) (join (join row23524 row23525) (join row23526 row23527))) (join (join (join row23528 row23529) (join row23530 row23531)) (join (join row23532 row23533) (join row23534 row23535)))) (join (join (join (join row23536 row23537) (join row23538 row23539)) (join (join row23540 row23541) (join row23542 row23543))) (join (join (join row23544 row23545) (join row23546 row23547)) (join (join row23548 row23549) (join row23550 row23551)))))))))

end Erdos470PrimePairs.Finite
