module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p7051632251 : Nat.Prime 7051632251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (13, 1), (349, 1), (6217, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p349 (.cons p6217 .nil))))) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p9203 : Nat.Prime 9203 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p43 (.cons p107 .nil))) (by decide +kernel)
private theorem p7051633097 : Nat.Prime 7051633097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (71, 2), (9203, 1)]) (.cons p2 (.cons p19 (.cons p71 (.cons p9203 .nil)))) (by decide +kernel)
private theorem row20992 : Covered 20992 20993 :=
  one (certified_pair (j:=20992) (d:=423) p7051632251 p7051633097 (by decide +kernel))
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p9660691 : Nat.Prime 9660691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (23, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 (.cons p359 .nil)))))) (by decide +kernel)
private theorem p7052304431 : Nat.Prime 7052304431 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (73, 1), (9660691, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p9660691 .nil)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7052304533 : Nat.Prime 7052304533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (223, 1), (283, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p223 (.cons p283 (.cons p307 .nil)))))) (by decide +kernel)
private theorem row20993 : Covered 20993 20994 :=
  one (certified_pair (j:=20993) (d:=51) p7052304431 p7052304533 (by decide +kernel))
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p7052976313 : Nat.Prime 7052976313 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (23, 1), (97, 1), (157, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p97 (.cons p157 (.cons p839 .nil)))))) (by decide +kernel)
private theorem p6997 : Nat.Prime 6997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p23509921 : Nat.Prime 23509921 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (6997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6997 .nil))))) (by decide +kernel)
private theorem p235099211 : Nat.Prime 235099211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23509921, 1)]) (.cons p2 (.cons p5 (.cons p23509921 .nil))) (by decide +kernel)
private theorem p7052976331 : Nat.Prime 7052976331 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (235099211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p235099211 .nil)))) (by decide +kernel)
private theorem row20994 : Covered 20994 20995 :=
  one (certified_pair (j:=20994) (d:=9) p7052976313 p7052976331 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p26801 : Nat.Prime 26801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p7053647987 : Nat.Prime 7053647987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (1709, 1), (26801, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1709 (.cons p26801 .nil))))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p21323 : Nat.Prime 21323 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1523, 1)]) (.cons p2 (.cons p7 (.cons p1523 .nil))) (by decide +kernel)
private theorem p7053648401 : Nat.Prime 7053648401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (827, 1), (21323, 1)]) (.cons p2 (.cons p5 (.cons p827 (.cons p21323 .nil)))) (by decide +kernel)
private theorem row20995 : Covered 20995 20996 :=
  one (certified_pair (j:=20995) (d:=207) p7053647987 p7053648401 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p21011 : Nat.Prime 21011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p191 .nil)))) (by decide +kernel)
private theorem p2563343 : Nat.Prime 2563343 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (21011, 1)]) (.cons p2 (.cons p61 (.cons p21011 .nil))) (by decide +kernel)
private theorem p3527159969 : Nat.Prime 3527159969 :=
  certified_prime (a:=3) (f:=[(2, 5), (43, 1), (2563343, 1)]) (.cons p2 (.cons p43 (.cons p2563343 .nil))) (by decide +kernel)
private theorem p7054319939 : Nat.Prime 7054319939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3527159969, 1)]) (.cons p2 (.cons p3527159969 .nil)) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p26107 : Nat.Prime 26107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p229 .nil)))) (by decide +kernel)
private theorem p7054320257 : Nat.Prime 7054320257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (2111, 1), (26107, 1)]) (.cons p2 (.cons p2111 (.cons p26107 .nil))) (by decide +kernel)
private theorem row20996 : Covered 20996 20997 :=
  one (certified_pair (j:=20996) (d:=159) p7054319939 p7054320257 (by decide +kernel))
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p11198399 : Nat.Prime 11198399 :=
  certified_prime (a:=7) (f:=[(2, 1), (1999, 1), (2801, 1)]) (.cons p2 (.cons p1999 (.cons p2801 .nil))) (by decide +kernel)
private theorem p7054991371 : Nat.Prime 7054991371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11198399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11198399 .nil))))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p3541663 : Nat.Prime 3541663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (4799, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p4799 .nil)))) (by decide +kernel)
private theorem p7054992697 : Nat.Prime 7054992697 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (83, 1), (3541663, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p3541663 .nil)))) (by decide +kernel)
private theorem row20997 : Covered 20997 20998 :=
  one (certified_pair (j:=20997) (d:=663) p7054991371 p7054992697 (by decide +kernel))
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p15749249 : Nat.Prime 15749249 :=
  certified_prime (a:=3) (f:=[(2, 7), (41, 1), (3001, 1)]) (.cons p2 (.cons p41 (.cons p3001 .nil))) (by decide +kernel)
private theorem p31498499 : Nat.Prime 31498499 :=
  certified_prime (a:=2) (f:=[(2, 1), (15749249, 1)]) (.cons p2 (.cons p15749249 .nil)) (by decide +kernel)
private theorem p7055663777 : Nat.Prime 7055663777 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (7, 1), (31498499, 1)]) (.cons p2 (.cons p7 (.cons p31498499 .nil))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p25127 : Nat.Prime 25127 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (739, 1)]) (.cons p2 (.cons p17 (.cons p739 .nil))) (by decide +kernel)
private theorem p2713717 : Nat.Prime 2713717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (25127, 1)]) (.cons p2 (.cons p3 (.cons p25127 .nil))) (by decide +kernel)
private theorem p271371701 : Nat.Prime 271371701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (2713717, 1)]) (.cons p2 (.cons p5 (.cons p2713717 .nil))) (by decide +kernel)
private theorem p7055664227 : Nat.Prime 7055664227 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (271371701, 1)]) (.cons p2 (.cons p13 (.cons p271371701 .nil))) (by decide +kernel)
private theorem row20998 : Covered 20998 20999 :=
  one (certified_pair (j:=20998) (d:=225) p7055663777 p7055664227 (by decide +kernel))
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p42017 : Nat.Prime 42017 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (101, 1)]) (.cons p2 (.cons p13 (.cons p101 .nil))) (by decide +kernel)
private theorem p11344591 : Nat.Prime 11344591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (42017, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p42017 .nil)))) (by decide +kernel)
private theorem p7056335603 : Nat.Prime 7056335603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (311, 1), (11344591, 1)]) (.cons p2 (.cons p311 (.cons p11344591 .nil))) (by decide +kernel)
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p7056336401 : Nat.Prime 7056336401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (3041, 1), (5801, 1)]) (.cons p2 (.cons p5 (.cons p3041 (.cons p5801 .nil)))) (by decide +kernel)
private theorem row20999 : Covered 20999 21000 :=
  one (certified_pair (j:=20999) (d:=399) p7056335603 p7056336401 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p29173 : Nat.Prime 29173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p7057007047 : Nat.Prime 7057007047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (89, 1), (151, 1), (29173, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p151 (.cons p29173 .nil))))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p15877 : Nat.Prime 15877 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p117616817 : Nat.Prime 117616817 :=
  certified_prime (a:=3) (f:=[(2, 4), (463, 1), (15877, 1)]) (.cons p2 (.cons p463 (.cons p15877 .nil))) (by decide +kernel)
private theorem p7057009021 : Nat.Prime 7057009021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (117616817, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p117616817 .nil)))) (by decide +kernel)
private theorem row21000 : Covered 21000 21001 :=
  one (certified_pair (j:=21000) (d:=987) p7057007047 p7057009021 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p101807 : Nat.Prime 101807 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (467, 1)]) (.cons p2 (.cons p109 (.cons p467 .nil))) (by decide +kernel)
private theorem p610843 : Nat.Prime 610843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (101807, 1)]) (.cons p2 (.cons p3 (.cons p101807 .nil))) (by decide +kernel)
private theorem p7057680023 : Nat.Prime 7057680023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (109, 1), (610843, 1)]) (.cons p2 (.cons p53 (.cons p109 (.cons p610843 .nil)))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p3133961 : Nat.Prime 3133961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (47, 1), (1667, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1667 .nil)))) (by decide +kernel)
private theorem p7057680173 : Nat.Prime 7057680173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (563, 1), (3133961, 1)]) (.cons p2 (.cons p563 (.cons p3133961 .nil))) (by decide +kernel)
private theorem row21001 : Covered 21001 21002 :=
  one (certified_pair (j:=21001) (d:=75) p7057680023 p7057680173 (by decide +kernel))
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p62921 : Nat.Prime 62921 :=
  certified_prime (a:=14) (f:=[(2, 3), (5, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7058351939 : Nat.Prime 7058351939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (5099, 1), (62921, 1)]) (.cons p2 (.cons p11 (.cons p5099 (.cons p62921 .nil)))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p7058352449 : Nat.Prime 7058352449 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (67, 1), (113, 1), (2081, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p113 (.cons p2081 .nil))))) (by decide +kernel)
private theorem row21002 : Covered 21002 21003 :=
  one (certified_pair (j:=21002) (d:=255) p7058351939 p7058352449 (by decide +kernel))
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p9859 : Nat.Prime 9859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p7059024283 : Nat.Prime 7059024283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (2539, 1), (9859, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p2539 (.cons p9859 .nil))))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p19608401 : Nat.Prime 19608401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1), (47, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p149 .nil))))) (by decide +kernel)
private theorem p7059024361 : Nat.Prime 7059024361 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (19608401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19608401 .nil)))) (by decide +kernel)
private theorem row21003 : Covered 21003 21004 :=
  one (certified_pair (j:=21003) (d:=39) p7059024283 p7059024361 (by decide +kernel))
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p132701 : Nat.Prime 132701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1327, 1)]) (.cons p2 (.cons p5 (.cons p1327 .nil))) (by decide +kernel)
private theorem p2654021 : Nat.Prime 2654021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (132701, 1)]) (.cons p2 (.cons p5 (.cons p132701 .nil))) (by decide +kernel)
private theorem p7059695861 : Nat.Prime 7059695861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (2654021, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p2654021 .nil))))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p4152763 : Nat.Prime 4152763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (53, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1451 .nil)))) (by decide +kernel)
private theorem p3529848551 : Nat.Prime 3529848551 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 2), (17, 1), (4152763, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p4152763 .nil)))) (by decide +kernel)
private theorem p7059697103 : Nat.Prime 7059697103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3529848551, 1)]) (.cons p2 (.cons p3529848551 .nil)) (by decide +kernel)
private theorem row21004 : Covered 21004 21005 :=
  one (certified_pair (j:=21004) (d:=621) p7059695861 p7059697103 (by decide +kernel))
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p60943 : Nat.Prime 60943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1451 .nil)))) (by decide +kernel)
private theorem p7060368437 : Nat.Prime 7060368437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (2633, 1), (60943, 1)]) (.cons p2 (.cons p11 (.cons p2633 (.cons p60943 .nil)))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p667963 : Nat.Prime 667963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (43, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p863 .nil)))) (by decide +kernel)
private theorem p7060368911 : Nat.Prime 7060368911 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (151, 1), (667963, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p151 (.cons p667963 .nil))))) (by decide +kernel)
private theorem row21005 : Covered 21005 21006 :=
  one (certified_pair (j:=21005) (d:=237) p7060368437 p7060368911 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p723319 : Nat.Prime 723319 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (29, 1), (4157, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p4157 .nil)))) (by decide +kernel)
private theorem p7061040079 : Nat.Prime 7061040079 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1627, 1), (723319, 1)]) (.cons p2 (.cons p3 (.cons p1627 (.cons p723319 .nil)))) (by decide +kernel)
private theorem p24337 : Nat.Prime 24337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3747899 : Nat.Prime 3747899 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (24337, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p24337 .nil)))) (by decide +kernel)
private theorem p7061041717 : Nat.Prime 7061041717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (157, 1), (3747899, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p3747899 .nil)))) (by decide +kernel)
private theorem row21006 : Covered 21006 21007 :=
  one (certified_pair (j:=21006) (d:=819) p7061040079 p7061041717 (by decide +kernel))
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p82847 : Nat.Prime 82847 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (1801, 1)]) (.cons p2 (.cons p23 (.cons p1801 .nil))) (by decide +kernel)
private theorem p7061712587 : Nat.Prime 7061712587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (23, 1), (109, 1), (82847, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p109 (.cons p82847 .nil))))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p12409 : Nat.Prime 12409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p7061713721 : Nat.Prime 7061713721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (347, 1), (12409, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p347 (.cons p12409 .nil))))) (by decide +kernel)
private theorem row21007 : Covered 21007 21008 :=
  one (certified_pair (j:=21007) (d:=567) p7061712587 p7061713721 (by decide +kernel))
private theorem p10627 : Nat.Prime 10627 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p66457 : Nat.Prime 66457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p7062385391 : Nat.Prime 7062385391 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (10627, 1), (66457, 1)]) (.cons p2 (.cons p5 (.cons p10627 (.cons p66457 .nil)))) (by decide +kernel)
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p6047 : Nat.Prime 6047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3023, 1)]) (.cons p2 (.cons p3023 .nil)) (by decide +kernel)
private theorem p326539 : Nat.Prime 326539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (6047, 1)]) (.cons p2 (.cons p3 (.cons p6047 .nil))) (by decide +kernel)
private theorem p7062385493 : Nat.Prime 7062385493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5407, 1), (326539, 1)]) (.cons p2 (.cons p5407 (.cons p326539 .nil))) (by decide +kernel)
private theorem row21008 : Covered 21008 21009 :=
  one (certified_pair (j:=21008) (d:=51) p7062385391 p7062385493 (by decide +kernel))
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p14387 : Nat.Prime 14387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7193, 1)]) (.cons p2 (.cons p7193 .nil)) (by decide +kernel)
private theorem p374063 : Nat.Prime 374063 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (14387, 1)]) (.cons p2 (.cons p13 (.cons p14387 .nil))) (by decide +kernel)
private theorem p7063057567 : Nat.Prime 7063057567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (1049, 1), (374063, 1)]) (.cons p2 (.cons p3 (.cons p1049 (.cons p374063 .nil)))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p8147 : Nat.Prime 8147 :=
  certified_prime (a:=2) (f:=[(2, 1), (4073, 1)]) (.cons p2 (.cons p4073 .nil)) (by decide +kernel)
private theorem p12041 : Nat.Prime 12041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p588588163 : Nat.Prime 588588163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8147, 1), (12041, 1)]) (.cons p2 (.cons p3 (.cons p8147 (.cons p12041 .nil)))) (by decide +kernel)
private theorem p7063057957 : Nat.Prime 7063057957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (588588163, 1)]) (.cons p2 (.cons p3 (.cons p588588163 .nil))) (by decide +kernel)
private theorem row21009 : Covered 21009 21010 :=
  one (certified_pair (j:=21009) (d:=195) p7063057567 p7063057957 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p94777 : Nat.Prime 94777 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p359 .nil)))) (by decide +kernel)
private theorem p7063729811 : Nat.Prime 7063729811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (257, 1), (94777, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p257 (.cons p94777 .nil))))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p159553 : Nat.Prime 159553 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p7063730417 : Nat.Prime 7063730417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (2767, 1), (159553, 1)]) (.cons p2 (.cons p2767 (.cons p159553 .nil))) (by decide +kernel)
private theorem row21010 : Covered 21010 21011 :=
  one (certified_pair (j:=21010) (d:=303) p7063729811 p7063730417 (by decide +kernel))
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p248257 : Nat.Prime 248257 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p7064401193 : Nat.Prime 7064401193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (3557, 1), (248257, 1)]) (.cons p2 (.cons p3557 (.cons p248257 .nil))) (by decide +kernel)
private theorem p4861 : Nat.Prime 4861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p726641 : Nat.Prime 726641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (31, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p293 .nil)))) (by decide +kernel)
private theorem p7064403803 : Nat.Prime 7064403803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4861, 1), (726641, 1)]) (.cons p2 (.cons p4861 (.cons p726641 .nil))) (by decide +kernel)
private theorem row21011 : Covered 21011 21012 :=
  one (certified_pair (j:=21011) (d:=1305) p7064401193 p7064403803 (by decide +kernel))
private theorem p294378109 : Nat.Prime 294378109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (47, 1), (113, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 (.cons p113 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p7065074617 : Nat.Prime 7065074617 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (294378109, 1)]) (.cons p2 (.cons p3 (.cons p294378109 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p938257 : Nat.Prime 938257 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (11, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1777 .nil)))) (by decide +kernel)
private theorem p7065075211 : Nat.Prime 7065075211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (251, 1), (938257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 (.cons p938257 .nil))))) (by decide +kernel)
private theorem row21012 : Covered 21012 21013 :=
  one (certified_pair (j:=21012) (d:=297) p7065074617 p7065075211 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p706574707 : Nat.Prime 706574707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (1973, 1), (3511, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1973 (.cons p3511 .nil))))) (by decide +kernel)
private theorem p7065747071 : Nat.Prime 7065747071 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (706574707, 1)]) (.cons p2 (.cons p5 (.cons p706574707 .nil))) (by decide +kernel)
private theorem p9829 : Nat.Prime 9829 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p39317 : Nat.Prime 39317 :=
  certified_prime (a:=2) (f:=[(2, 2), (9829, 1)]) (.cons p2 (.cons p9829 .nil)) (by decide +kernel)
private theorem p1022243 : Nat.Prime 1022243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (39317, 1)]) (.cons p2 (.cons p13 (.cons p39317 .nil))) (by decide +kernel)
private theorem p2044487 : Nat.Prime 2044487 :=
  certified_prime (a:=5) (f:=[(2, 1), (1022243, 1)]) (.cons p2 (.cons p1022243 .nil)) (by decide +kernel)
private theorem p12266923 : Nat.Prime 12266923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2044487, 1)]) (.cons p2 (.cons p3 (.cons p2044487 .nil))) (by decide +kernel)
private theorem p1766436913 : Nat.Prime 1766436913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (12266923, 1)]) (.cons p2 (.cons p3 (.cons p12266923 .nil))) (by decide +kernel)
private theorem p7065747653 : Nat.Prime 7065747653 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1766436913, 1)]) (.cons p2 (.cons p1766436913 .nil)) (by decide +kernel)
private theorem row21013 : Covered 21013 21014 :=
  one (certified_pair (j:=21013) (d:=291) p7065747071 p7065747653 (by decide +kernel))
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8753 : Nat.Prime 8753 :=
  certified_prime (a:=3) (f:=[(2, 4), (547, 1)]) (.cons p2 (.cons p547 .nil)) (by decide +kernel)
private theorem p7066419443 : Nat.Prime 7066419443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (103, 1), (3919, 1), (8753, 1)]) (.cons p2 (.cons p103 (.cons p3919 (.cons p8753 .nil)))) (by decide +kernel)
private theorem p259033 : Nat.Prime 259033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p251 .nil)))) (by decide +kernel)
private theorem p7066420241 : Nat.Prime 7066420241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (31, 1), (259033, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p259033 .nil))))) (by decide +kernel)
private theorem row21014 : Covered 21014 21015 :=
  one (certified_pair (j:=21014) (d:=399) p7066419443 p7066420241 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p11953 : Nat.Prime 11953 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p7067091721 : Nat.Prime 7067091721 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (379, 1), (11953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p379 (.cons p11953 .nil)))))) (by decide +kernel)
private theorem p3669311 : Nat.Prime 3669311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (131, 1), (2801, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p2801 .nil)))) (by decide +kernel)
private theorem p7067092987 : Nat.Prime 7067092987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (107, 1), (3669311, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p3669311 .nil)))) (by decide +kernel)
private theorem row21015 : Covered 21015 21016 :=
  one (certified_pair (j:=21015) (d:=633) p7067091721 p7067092987 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p321262033 : Nat.Prime 321262033 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 3), (13, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p7067764727 : Nat.Prime 7067764727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (321262033, 1)]) (.cons p2 (.cons p11 (.cons p321262033 .nil))) (by decide +kernel)
private theorem p14621 : Nat.Prime 14621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p116969 : Nat.Prime 116969 :=
  certified_prime (a:=3) (f:=[(2, 3), (14621, 1)]) (.cons p2 (.cons p14621 .nil)) (by decide +kernel)
private theorem p233939 : Nat.Prime 233939 :=
  certified_prime (a:=2) (f:=[(2, 1), (116969, 1)]) (.cons p2 (.cons p116969 .nil)) (by decide +kernel)
private theorem p7067765069 : Nat.Prime 7067765069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (83, 1), (233939, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p83 (.cons p233939 .nil))))) (by decide +kernel)
private theorem row21016 : Covered 21016 21017 :=
  one (certified_pair (j:=21016) (d:=171) p7067764727 p7067765069 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p139709 : Nat.Prime 139709 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (659, 1)]) (.cons p2 (.cons p53 (.cons p659 .nil))) (by decide +kernel)
private theorem p7068437147 : Nat.Prime 7068437147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (617, 1), (139709, 1)]) (.cons p2 (.cons p41 (.cons p617 (.cons p139709 .nil)))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1262221 : Nat.Prime 1262221 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (109, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p193 .nil))))) (by decide +kernel)
private theorem p35342189 : Nat.Prime 35342189 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1262221, 1)]) (.cons p2 (.cons p7 (.cons p1262221 .nil))) (by decide +kernel)
private theorem p7068437801 : Nat.Prime 7068437801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (35342189, 1)]) (.cons p2 (.cons p5 (.cons p35342189 .nil))) (by decide +kernel)
private theorem row21017 : Covered 21017 21018 :=
  one (certified_pair (j:=21017) (d:=327) p7068437147 p7068437801 (by decide +kernel))
private theorem p1745459 : Nat.Prime 1745459 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (17, 1), (359, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p359 .nil))))) (by decide +kernel)
private theorem p7069108951 : Nat.Prime 7069108951 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 4), (5, 2), (1745459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1745459 .nil)))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p228419 : Nat.Prime 228419 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (6011, 1)]) (.cons p2 (.cons p19 (.cons p6011 .nil))) (by decide +kernel)
private theorem p7069111213 : Nat.Prime 7069111213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (2579, 1), (228419, 1)]) (.cons p2 (.cons p3 (.cons p2579 (.cons p228419 .nil)))) (by decide +kernel)
private theorem row21018 : Covered 21018 21019 :=
  one (certified_pair (j:=21018) (d:=1131) p7069108951 p7069111213 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p327517 : Nat.Prime 327517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (557, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p557 .nil)))) (by decide +kernel)
private theorem p7069781963 : Nat.Prime 7069781963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (251, 1), (327517, 1)]) (.cons p2 (.cons p43 (.cons p251 (.cons p327517 .nil)))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p36929 : Nat.Prime 36929 :=
  certified_prime (a:=3) (f:=[(2, 6), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p73859 : Nat.Prime 73859 :=
  certified_prime (a:=2) (f:=[(2, 1), (36929, 1)]) (.cons p2 (.cons p36929 .nil)) (by decide +kernel)
private theorem p7069783481 : Nat.Prime 7069783481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (2393, 1), (73859, 1)]) (.cons p2 (.cons p5 (.cons p2393 (.cons p73859 .nil)))) (by decide +kernel)
private theorem row21019 : Covered 21019 21020 :=
  one (certified_pair (j:=21019) (d:=759) p7069781963 p7069783481 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p10687 : Nat.Prime 10687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 .nil)))) (by decide +kernel)
private theorem p7070455079 : Nat.Prime 7070455079 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (293, 1), (1129, 1), (10687, 1)]) (.cons p2 (.cons p293 (.cons p1129 (.cons p10687 .nil)))) (by decide +kernel)
private theorem p19141 : Nat.Prime 19141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p15391 : Nat.Prime 15391 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 4), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p92347 : Nat.Prime 92347 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (15391, 1)]) (.cons p2 (.cons p3 (.cons p15391 .nil))) (by decide +kernel)
private theorem p7070455709 : Nat.Prime 7070455709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19141, 1), (92347, 1)]) (.cons p2 (.cons p19141 (.cons p92347 .nil))) (by decide +kernel)
private theorem row21020 : Covered 21020 21021 :=
  one (certified_pair (j:=21020) (d:=315) p7070455079 p7070455709 (by decide +kernel))
private theorem p51151 : Nat.Prime 51151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p613813 : Nat.Prime 613813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (51151, 1)]) (.cons p2 (.cons p3 (.cons p51151 .nil))) (by decide +kernel)
private theorem p6138131 : Nat.Prime 6138131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613813, 1)]) (.cons p2 (.cons p5 (.cons p613813 .nil))) (by decide +kernel)
private theorem p12276263 : Nat.Prime 12276263 :=
  certified_prime (a:=5) (f:=[(2, 1), (6138131, 1)]) (.cons p2 (.cons p6138131 .nil)) (by decide +kernel)
private theorem p7071127489 : Nat.Prime 7071127489 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 6), (3, 2), (12276263, 1)]) (.cons p2 (.cons p3 (.cons p12276263 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p21937 : Nat.Prime 21937 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p7071128707 : Nat.Prime 7071128707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (1733, 1), (21937, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1733 (.cons p21937 .nil))))) (by decide +kernel)
private theorem row21021 : Covered 21021 21022 :=
  one (certified_pair (j:=21021) (d:=609) p7071127489 p7071128707 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p213727 : Nat.Prime 213727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (179, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p199 .nil)))) (by decide +kernel)
private theorem p7071798977 : Nat.Prime 7071798977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (11, 1), (47, 1), (213727, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p213727 .nil)))) (by decide +kernel)
private theorem p1865911 : Nat.Prime 1865911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (41, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p41 .nil))))) (by decide +kernel)
private theorem p7071802691 : Nat.Prime 7071802691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (379, 1), (1865911, 1)]) (.cons p2 (.cons p5 (.cons p379 (.cons p1865911 .nil)))) (by decide +kernel)
private theorem row21022 : Covered 21022 21023 :=
  one (certified_pair (j:=21022) (d:=1857) p7071798977 p7071802691 (by decide +kernel))
private theorem p13709 : Nat.Prime 13709 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (149, 1)]) (.cons p2 (.cons p23 (.cons p149 .nil))) (by decide +kernel)
private theorem p7072473101 : Nat.Prime 7072473101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (67, 1), (13709, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p67 (.cons p13709 .nil)))))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p8941 : Nat.Prime 8941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p153749437 : Nat.Prime 153749437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1433, 1), (8941, 1)]) (.cons p2 (.cons p3 (.cons p1433 (.cons p8941 .nil)))) (by decide +kernel)
private theorem p7072474103 : Nat.Prime 7072474103 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (23, 1), (153749437, 1)]) (.cons p2 (.cons p23 (.cons p153749437 .nil))) (by decide +kernel)
private theorem row21023 : Covered 21023 21024 :=
  one (certified_pair (j:=21023) (d:=501) p7072473101 p7072474103 (by decide +kernel))
private theorem p25951 : Nat.Prime 25951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 .nil)))) (by decide +kernel)
private theorem p155707 : Nat.Prime 155707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (25951, 1)]) (.cons p2 (.cons p3 (.cons p25951 .nil))) (by decide +kernel)
private theorem p7073146183 : Nat.Prime 7073146183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (67, 1), (113, 1), (155707, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p113 (.cons p155707 .nil))))) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p1267589 : Nat.Prime 1267589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (2663, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p2663 .nil)))) (by decide +kernel)
private theorem p7073146621 : Nat.Prime 7073146621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (31, 1), (1267589, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1267589 .nil))))) (by decide +kernel)
private theorem row21024 : Covered 21024 21025 :=
  one (certified_pair (j:=21024) (d:=219) p7073146183 p7073146621 (by decide +kernel))
private theorem p32413 : Nat.Prime 32413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1296521 : Nat.Prime 1296521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (32413, 1)]) (.cons p2 (.cons p5 (.cons p32413 .nil))) (by decide +kernel)
private theorem p80384303 : Nat.Prime 80384303 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (1296521, 1)]) (.cons p2 (.cons p31 (.cons p1296521 .nil))) (by decide +kernel)
private theorem p3536909333 : Nat.Prime 3536909333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (80384303, 1)]) (.cons p2 (.cons p11 (.cons p80384303 .nil))) (by decide +kernel)
private theorem p7073818667 : Nat.Prime 7073818667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3536909333, 1)]) (.cons p2 (.cons p3536909333 .nil)) (by decide +kernel)
private theorem p527897 : Nat.Prime 527897 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p151 .nil)))) (by decide +kernel)
private theorem p7073819801 : Nat.Prime 7073819801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (67, 1), (527897, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p527897 .nil)))) (by decide +kernel)
private theorem row21025 : Covered 21025 21026 :=
  one (certified_pair (j:=21025) (d:=567) p7073818667 p7073819801 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p442155751 : Nat.Prime 442155751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (29, 2), (701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p701 .nil))))) (by decide +kernel)
private theorem p7074492017 : Nat.Prime 7074492017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (442155751, 1)]) (.cons p2 (.cons p442155751 .nil)) (by decide +kernel)
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p53279 : Nat.Prime 53279 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (1567, 1)]) (.cons p2 (.cons p17 (.cons p1567 .nil))) (by decide +kernel)
private theorem p7074492179 : Nat.Prime 7074492179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (5107, 1), (53279, 1)]) (.cons p2 (.cons p13 (.cons p5107 (.cons p53279 .nil)))) (by decide +kernel)
private theorem row21026 : Covered 21026 21027 :=
  one (certified_pair (j:=21026) (d:=81) p7074492017 p7074492179 (by decide +kernel))
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p561521 : Nat.Prime 561521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7019, 1)]) (.cons p2 (.cons p5 (.cons p7019 .nil))) (by decide +kernel)
private theorem p117919411 : Nat.Prime 117919411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (561521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p561521 .nil))))) (by decide +kernel)
private theorem p7075164661 : Nat.Prime 7075164661 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (117919411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p117919411 .nil)))) (by decide +kernel)
private theorem p6257 : Nat.Prime 6257 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (23, 1)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p1179194221 : Nat.Prime 1179194221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (349, 1), (6257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 (.cons p6257 .nil))))) (by decide +kernel)
private theorem p7075165327 : Nat.Prime 7075165327 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (1179194221, 1)]) (.cons p2 (.cons p3 (.cons p1179194221 .nil))) (by decide +kernel)
private theorem row21027 : Covered 21027 21028 :=
  one (certified_pair (j:=21027) (d:=333) p7075164661 p7075165327 (by decide +kernel))
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p1315211 : Nat.Prime 1315211 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (67, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p67 (.cons p151 .nil))))) (by decide +kernel)
private theorem p2630423 : Nat.Prime 2630423 :=
  certified_prime (a:=5) (f:=[(2, 1), (1315211, 1)]) (.cons p2 (.cons p1315211 .nil)) (by decide +kernel)
private theorem p7075837871 : Nat.Prime 7075837871 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (269, 1), (2630423, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p2630423 .nil)))) (by decide +kernel)
private theorem p9689 : Nat.Prime 9689 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p252708499 : Nat.Prime 252708499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (23, 1), (9689, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p9689 .nil))))) (by decide +kernel)
private theorem p7075837973 : Nat.Prime 7075837973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (252708499, 1)]) (.cons p2 (.cons p7 (.cons p252708499 .nil))) (by decide +kernel)
private theorem row21028 : Covered 21028 21029 :=
  one (certified_pair (j:=21028) (d:=51) p7075837871 p7075837973 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p198689 : Nat.Prime 198689 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (887, 1)]) (.cons p2 (.cons p7 (.cons p887 .nil))) (by decide +kernel)
private theorem p2384269 : Nat.Prime 2384269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (198689, 1)]) (.cons p2 (.cons p3 (.cons p198689 .nil))) (by decide +kernel)
private theorem p7076510393 : Nat.Prime 7076510393 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (53, 1), (2384269, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p2384269 .nil)))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p7076511371 : Nat.Prime 7076511371 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (173, 1), (919, 1), (4451, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p919 (.cons p4451 .nil))))) (by decide +kernel)
private theorem row21029 : Covered 21029 21030 :=
  one (certified_pair (j:=21029) (d:=489) p7076510393 p7076511371 (by decide +kernel))
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p74231 : Nat.Prime 74231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p571 .nil)))) (by decide +kernel)
private theorem p7077183541 : Nat.Prime 7077183541 :=
  certified_prime_with_fuel (fuel:=33) (a:=18) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (227, 1), (74231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p227 (.cons p74231 .nil)))))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p706729 : Nat.Prime 706729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (11, 1), (2677, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2677 .nil)))) (by decide +kernel)
private theorem p7077184207 : Nat.Prime 7077184207 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1669, 1), (706729, 1)]) (.cons p2 (.cons p3 (.cons p1669 (.cons p706729 .nil)))) (by decide +kernel)
private theorem row21030 : Covered 21030 21031 :=
  one (certified_pair (j:=21030) (d:=333) p7077183541 p7077184207 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p9337 : Nat.Prime 9337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p389 .nil))) (by decide +kernel)
private theorem p27073 : Nat.Prime 27073 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p7077856829 : Nat.Prime 7077856829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (9337, 1), (27073, 1)]) (.cons p2 (.cons p7 (.cons p9337 (.cons p27073 .nil)))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6285841 : Nat.Prime 6285841 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (2381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2381 .nil))))) (by decide +kernel)
private theorem p7077856967 : Nat.Prime 7077856967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (563, 1), (6285841, 1)]) (.cons p2 (.cons p563 (.cons p6285841 .nil))) (by decide +kernel)
private theorem row21031 : Covered 21031 21032 :=
  one (certified_pair (j:=21031) (d:=69) p7077856829 p7077856967 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p353926487 : Nat.Prime 353926487 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (1163, 1), (2579, 1)]) (.cons p2 (.cons p59 (.cons p1163 (.cons p2579 .nil)))) (by decide +kernel)
private theorem p7078529741 : Nat.Prime 7078529741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (353926487, 1)]) (.cons p2 (.cons p5 (.cons p353926487 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p72763 : Nat.Prime 72763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p181 .nil)))) (by decide +kernel)
private theorem p7078530167 : Nat.Prime 7078530167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (127, 1), (383, 1), (72763, 1)]) (.cons p2 (.cons p127 (.cons p383 (.cons p72763 .nil)))) (by decide +kernel)
private theorem row21032 : Covered 21032 21033 :=
  one (certified_pair (j:=21032) (d:=213) p7078529741 p7078530167 (by decide +kernel))
private theorem p9719 : Nat.Prime 9719 :=
  certified_prime (a:=17) (f:=[(2, 1), (43, 1), (113, 1)]) (.cons p2 (.cons p43 (.cons p113 .nil))) (by decide +kernel)
private theorem p20233 : Nat.Prime 20233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p7079202973 : Nat.Prime 7079202973 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (9719, 1), (20233, 1)]) (.cons p2 (.cons p3 (.cons p9719 (.cons p20233 .nil)))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p7079203111 : Nat.Prime 7079203111 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (53, 1), (61, 1), (10427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 (.cons p61 (.cons p10427 .nil))))))) (by decide +kernel)
private theorem row21033 : Covered 21033 21034 :=
  one (certified_pair (j:=21033) (d:=69) p7079202973 p7079203111 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5717 : Nat.Prime 5717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1)]) (.cons p2 (.cons p1429 .nil)) (by decide +kernel)
private theorem p7079875631 : Nat.Prime 7079875631 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (37, 1), (3347, 1), (5717, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p3347 (.cons p5717 .nil))))) (by decide +kernel)
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p1610527 : Nat.Prime 1610527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (3677, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p3677 .nil)))) (by decide +kernel)
private theorem p7079876693 : Nat.Prime 7079876693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (157, 1), (1610527, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p1610527 .nil)))) (by decide +kernel)
private theorem row21034 : Covered 21034 21035 :=
  one (certified_pair (j:=21034) (d:=531) p7079875631 p7079876693 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p312469 : Nat.Prime 312469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (2003, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2003 .nil)))) (by decide +kernel)
private theorem p7080547541 : Nat.Prime 7080547541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (103, 1), (312469, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p103 (.cons p312469 .nil))))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p290663 : Nat.Prime 290663 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (7649, 1)]) (.cons p2 (.cons p19 (.cons p7649 .nil))) (by decide +kernel)
private theorem p17439781 : Nat.Prime 17439781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (290663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p290663 .nil)))) (by decide +kernel)
private theorem p7080551087 : Nat.Prime 7080551087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (17439781, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p17439781 .nil)))) (by decide +kernel)
private theorem row21035 : Covered 21035 21036 :=
  one (certified_pair (j:=21035) (d:=1773) p7080547541 p7080551087 (by decide +kernel))
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p168600529 : Nat.Prime 168600529 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (19, 1), (41, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p167 .nil))))) (by decide +kernel)
private theorem p7081222219 : Nat.Prime 7081222219 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (168600529, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p168600529 .nil)))) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p131543 : Nat.Prime 131543 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (739, 1)]) (.cons p2 (.cons p89 (.cons p739 .nil))) (by decide +kernel)
private theorem p7081222777 : Nat.Prime 7081222777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (2243, 1), (131543, 1)]) (.cons p2 (.cons p3 (.cons p2243 (.cons p131543 .nil)))) (by decide +kernel)
private theorem row21036 : Covered 21036 21037 :=
  one (certified_pair (j:=21036) (d:=279) p7081222219 p7081222777 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p11987 : Nat.Prime 11987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (461, 1)]) (.cons p2 (.cons p13 (.cons p461 .nil))) (by decide +kernel)
private theorem p7081895627 : Nat.Prime 7081895627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (31, 1), (733, 1), (11987, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p733 (.cons p11987 .nil))))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p79039 : Nat.Prime 79039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (4391, 1)]) (.cons p2 (.cons p3 (.cons p4391 .nil))) (by decide +kernel)
private theorem p5058497 : Nat.Prime 5058497 :=
  certified_prime (a:=3) (f:=[(2, 6), (79039, 1)]) (.cons p2 (.cons p79039 .nil)) (by decide +kernel)
private theorem p7081895801 : Nat.Prime 7081895801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (5058497, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5058497 .nil)))) (by decide +kernel)
private theorem row21037 : Covered 21037 21038 :=
  one (certified_pair (j:=21037) (d:=87) p7081895627 p7081895801 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p12653 : Nat.Prime 12653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3163, 1)]) (.cons p2 (.cons p3163 .nil)) (by decide +kernel)
private theorem p25307 : Nat.Prime 25307 :=
  certified_prime (a:=2) (f:=[(2, 1), (12653, 1)]) (.cons p2 (.cons p12653 .nil)) (by decide +kernel)
private theorem p7082568863 : Nat.Prime 7082568863 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41, 1), (3413, 1), (25307, 1)]) (.cons p2 (.cons p41 (.cons p3413 (.cons p25307 .nil)))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p25294889 : Nat.Prime 25294889 :=
  certified_prime (a:=3) (f:=[(2, 3), (601, 1), (5261, 1)]) (.cons p2 (.cons p601 (.cons p5261 .nil))) (by decide +kernel)
private theorem p50589779 : Nat.Prime 50589779 :=
  certified_prime (a:=2) (f:=[(2, 1), (25294889, 1)]) (.cons p2 (.cons p25294889 .nil)) (by decide +kernel)
private theorem p7082569061 : Nat.Prime 7082569061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (50589779, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p50589779 .nil)))) (by decide +kernel)
private theorem row21038 : Covered 21038 21039 :=
  one (certified_pair (j:=21038) (d:=99) p7082568863 p7082569061 (by decide +kernel))
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p10463 : Nat.Prime 10463 :=
  certified_prime (a:=5) (f:=[(2, 1), (5231, 1)]) (.cons p2 (.cons p5231 .nil)) (by decide +kernel)
private theorem p7083241741 : Nat.Prime 7083241741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (3761, 1), (10463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3761 (.cons p10463 .nil))))) (by decide +kernel)
private theorem p14223379 : Nat.Prime 14223379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 4), (83, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p7083242743 : Nat.Prime 7083242743 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (14223379, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p14223379 .nil)))) (by decide +kernel)
private theorem row21039 : Covered 21039 21040 :=
  one (certified_pair (j:=21039) (d:=501) p7083241741 p7083242743 (by decide +kernel))
private theorem p8467 : Nat.Prime 8467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 .nil)))) (by decide +kernel)
private theorem p7083915551 : Nat.Prime 7083915551 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (29, 1), (577, 1), (8467, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p577 (.cons p8467 .nil))))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p42083 : Nat.Prime 42083 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (397, 1)]) (.cons p2 (.cons p53 (.cons p397 .nil))) (by decide +kernel)
private theorem p7083915557 : Nat.Prime 7083915557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (42083, 2)]) (.cons p2 (.cons p42083 .nil)) (by decide +kernel)
private theorem row21040 : Covered 21040 21041 :=
  one (certified_pair (j:=21040) (d:=3) p7083915551 p7083915557 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p9049 : Nat.Prime 9049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p7084588787 : Nat.Prime 7084588787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (1873, 1), (9049, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1873 (.cons p9049 .nil))))) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p418909 : Nat.Prime 418909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (4987, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4987 .nil)))) (by decide +kernel)
private theorem p7084589009 : Nat.Prime 7084589009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (151, 1), (418909, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p418909 .nil)))) (by decide +kernel)
private theorem row21041 : Covered 21041 21042 :=
  one (certified_pair (j:=21041) (d:=111) p7084588787 p7084589009 (by decide +kernel))
private theorem p4637 : Nat.Prime 4637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p61 .nil))) (by decide +kernel)
private theorem p7085261809 : Nat.Prime 7085261809 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 6), (131, 1), (4637, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p4637 .nil)))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p12263 : Nat.Prime 12263 :=
  certified_prime (a:=5) (f:=[(2, 1), (6131, 1)]) (.cons p2 (.cons p6131 .nil)) (by decide +kernel)
private theorem p24527 : Nat.Prime 24527 :=
  certified_prime (a:=5) (f:=[(2, 1), (12263, 1)]) (.cons p2 (.cons p12263 .nil)) (by decide +kernel)
private theorem p6524183 : Nat.Prime 6524183 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (24527, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p24527 .nil)))) (by decide +kernel)
private theorem p7085262739 : Nat.Prime 7085262739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (181, 1), (6524183, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p6524183 .nil)))) (by decide +kernel)
private theorem row21042 : Covered 21042 21043 :=
  one (certified_pair (j:=21042) (d:=465) p7085261809 p7085262739 (by decide +kernel))
private theorem p7085935583 : Nat.Prime 7085935583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (523, 1), (32413, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p523 (.cons p32413 .nil))))) (by decide +kernel)
private theorem p45557 : Nat.Prime 45557 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (1627, 1)]) (.cons p2 (.cons p7 (.cons p1627 .nil))) (by decide +kernel)
private theorem p7085935781 : Nat.Prime 7085935781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (101, 1), (45557, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p101 (.cons p45557 .nil)))))) (by decide +kernel)
private theorem row21043 : Covered 21043 21044 :=
  one (certified_pair (j:=21043) (d:=99) p7085935583 p7085935781 (by decide +kernel))
private theorem p71527 : Nat.Prime 71527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p131 .nil))))) (by decide +kernel)
private theorem p7086609053 : Nat.Prime 7086609053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (31, 1), (47, 1), (71527, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p47 (.cons p71527 .nil))))) (by decide +kernel)
private theorem p60383 : Nat.Prime 60383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (227, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p227 .nil)))) (by decide +kernel)
private theorem p120767 : Nat.Prime 120767 :=
  certified_prime (a:=5) (f:=[(2, 1), (60383, 1)]) (.cons p2 (.cons p60383 .nil)) (by decide +kernel)
private theorem p4347613 : Nat.Prime 4347613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (120767, 1)]) (.cons p2 (.cons p3 (.cons p120767 .nil))) (by decide +kernel)
private theorem p7086609191 : Nat.Prime 7086609191 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (163, 1), (4347613, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p4347613 .nil)))) (by decide +kernel)
private theorem row21044 : Covered 21044 21045 :=
  one (certified_pair (j:=21044) (d:=69) p7086609053 p7086609191 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p1015661 : Nat.Prime 1015661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (1181, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1181 .nil)))) (by decide +kernel)
private theorem p7087282459 : Nat.Prime 7087282459 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1163, 1), (1015661, 1)]) (.cons p2 (.cons p3 (.cons p1163 (.cons p1015661 .nil)))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p39569 : Nat.Prime 39569 :=
  certified_prime (a:=3) (f:=[(2, 4), (2473, 1)]) (.cons p2 (.cons p2473 .nil)) (by decide +kernel)
private theorem p7087282729 : Nat.Prime 7087282729 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 3), (3, 1), (17, 1), (439, 1), (39569, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p439 (.cons p39569 .nil))))) (by decide +kernel)
private theorem row21045 : Covered 21045 21046 :=
  one (certified_pair (j:=21045) (d:=135) p7087282459 p7087282729 (by decide +kernel))
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p7045681 : Nat.Prime 7045681 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (31, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p947 .nil))))) (by decide +kernel)
private theorem p7087955087 : Nat.Prime 7087955087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (503, 1), (7045681, 1)]) (.cons p2 (.cons p503 (.cons p7045681 .nil))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1771989277 : Nat.Prime 1771989277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (79, 1), (181, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 (.cons p181 (.cons p449 .nil)))))) (by decide +kernel)
private theorem p7087957109 : Nat.Prime 7087957109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1771989277, 1)]) (.cons p2 (.cons p1771989277 .nil)) (by decide +kernel)
private theorem row21046 : Covered 21046 21047 :=
  one (certified_pair (j:=21046) (d:=1011) p7087955087 p7087957109 (by decide +kernel))
private theorem p77969 : Nat.Prime 77969 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (443, 1)]) (.cons p2 (.cons p11 (.cons p443 .nil))) (by decide +kernel)
private theorem p3544314803 : Nat.Prime 3544314803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (191, 1), (77969, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p191 (.cons p77969 .nil))))) (by decide +kernel)
private theorem p7088629607 : Nat.Prime 7088629607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3544314803, 1)]) (.cons p2 (.cons p3544314803 .nil)) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p12658267 : Nat.Prime 12658267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (167, 1), (4211, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p4211 .nil)))) (by decide +kernel)
private theorem p50633069 : Nat.Prime 50633069 :=
  certified_prime (a:=2) (f:=[(2, 2), (12658267, 1)]) (.cons p2 (.cons p12658267 .nil)) (by decide +kernel)
private theorem p7088629661 : Nat.Prime 7088629661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (50633069, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p50633069 .nil)))) (by decide +kernel)
private theorem row21047 : Covered 21047 21048 :=
  one (certified_pair (j:=21047) (d:=27) p7088629607 p7088629661 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p1181550067 : Nat.Prime 1181550067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 2), (191, 1), (1949, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p191 (.cons p1949 .nil))))) (by decide +kernel)
private theorem p7089300403 : Nat.Prime 7089300403 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1181550067, 1)]) (.cons p2 (.cons p3 (.cons p1181550067 .nil))) (by decide +kernel)
private theorem p9929 : Nat.Prime 9929 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (73, 1)]) (.cons p2 (.cons p17 (.cons p73 .nil))) (by decide +kernel)
private theorem p7089306001 : Nat.Prime 7089306001 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 1), (5, 3), (7, 1), (17, 1), (9929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p9929 .nil)))))) (by decide +kernel)
private theorem row21048 : Covered 21048 21049 :=
  one (certified_pair (j:=21048) (d:=2799) p7089300403 p7089306001 (by decide +kernel))
private theorem p7723 : Nat.Prime 7723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7089976583 : Nat.Prime 7089976583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (31, 1), (67, 1), (7723, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p31 (.cons p67 (.cons p7723 .nil)))))) (by decide +kernel)
private theorem p36277 : Nat.Prime 36277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3023, 1)]) (.cons p2 (.cons p3 (.cons p3023 .nil))) (by decide +kernel)
private theorem p50642693 : Nat.Prime 50642693 :=
  certified_prime (a:=2) (f:=[(2, 2), (349, 1), (36277, 1)]) (.cons p2 (.cons p349 (.cons p36277 .nil))) (by decide +kernel)
private theorem p7089977021 : Nat.Prime 7089977021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (50642693, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p50642693 .nil)))) (by decide +kernel)
private theorem row21049 : Covered 21049 21050 :=
  one (certified_pair (j:=21049) (d:=219) p7089976583 p7089977021 (by decide +kernel))
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p28362601 : Nat.Prime 28362601 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (7, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2251 .nil))))) (by decide +kernel)
private theorem p7090650251 : Nat.Prime 7090650251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (28362601, 1)]) (.cons p2 (.cons p5 (.cons p28362601 .nil))) (by decide +kernel)
private theorem p126618761 : Nat.Prime 126618761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (109, 1), (113, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p113 (.cons p257 .nil))))) (by decide +kernel)
private theorem p7090650617 : Nat.Prime 7090650617 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (126618761, 1)]) (.cons p2 (.cons p7 (.cons p126618761 .nil))) (by decide +kernel)
private theorem row21050 : Covered 21050 21051 :=
  one (certified_pair (j:=21050) (d:=183) p7090650251 p7090650617 (by decide +kernel))
private theorem p43133 : Nat.Prime 43133 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (263, 1)]) (.cons p2 (.cons p41 (.cons p263 .nil))) (by decide +kernel)
private theorem p7091323999 : Nat.Prime 7091323999 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (11, 1), (47, 1), (53, 1), (43133, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p53 (.cons p43133 .nil)))))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p18131 : Nat.Prime 18131 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p7091324197 : Nat.Prime 7091324197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (2963, 1), (18131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2963 (.cons p18131 .nil))))) (by decide +kernel)
private theorem row21051 : Covered 21051 21052 :=
  one (certified_pair (j:=21051) (d:=99) p7091323999 p7091324197 (by decide +kernel))
private theorem p8419 : Nat.Prime 8419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p7091997221 : Nat.Prime 7091997221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (547, 1), (8419, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p547 (.cons p8419 .nil)))))) (by decide +kernel)
private theorem p5669 : Nat.Prime 5669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p109 .nil))) (by decide +kernel)
private theorem p625507 : Nat.Prime 625507 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p281 .nil))))) (by decide +kernel)
private theorem p7091998367 : Nat.Prime 7091998367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (5669, 1), (625507, 1)]) (.cons p2 (.cons p5669 (.cons p625507 .nil))) (by decide +kernel)
private theorem row21052 : Covered 21052 21053 :=
  one (certified_pair (j:=21052) (d:=573) p7091997221 p7091998367 (by decide +kernel))
private theorem p23887 : Nat.Prime 23887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p7092671363 : Nat.Prime 7092671363 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (127, 1), (167, 1), (23887, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p167 (.cons p23887 .nil))))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p30197 : Nat.Prime 30197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7549, 1)]) (.cons p2 (.cons p7549 .nil)) (by decide +kernel)
private theorem p22164599 : Nat.Prime 22164599 :=
  certified_prime (a:=7) (f:=[(2, 1), (367, 1), (30197, 1)]) (.cons p2 (.cons p367 (.cons p30197 .nil))) (by decide +kernel)
private theorem p7092671681 : Nat.Prime 7092671681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (22164599, 1)]) (.cons p2 (.cons p5 (.cons p22164599 .nil))) (by decide +kernel)
private theorem row21053 : Covered 21053 21054 :=
  one (certified_pair (j:=21053) (d:=159) p7092671363 p7092671681 (by decide +kernel))
private theorem p62459 : Nat.Prime 62459 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (17, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p167 .nil)))) (by decide +kernel)
private theorem p6495737 : Nat.Prime 6495737 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (62459, 1)]) (.cons p2 (.cons p13 (.cons p62459 .nil))) (by decide +kernel)
private theorem p168889163 : Nat.Prime 168889163 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (6495737, 1)]) (.cons p2 (.cons p13 (.cons p6495737 .nil))) (by decide +kernel)
private theorem p7093344847 : Nat.Prime 7093344847 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (168889163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p168889163 .nil)))) (by decide +kernel)
private theorem p1076707 : Nat.Prime 1076707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (127, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p157 .nil)))) (by decide +kernel)
private theorem p7093345717 : Nat.Prime 7093345717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (61, 1), (1076707, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1076707 .nil)))) (by decide +kernel)
private theorem row21054 : Covered 21054 21055 :=
  one (certified_pair (j:=21054) (d:=435) p7093344847 p7093345717 (by decide +kernel))
private theorem p26987 : Nat.Prime 26987 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (131, 1)]) (.cons p2 (.cons p103 (.cons p131 .nil))) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p65717 : Nat.Prime 65717 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2347, 1)]) (.cons p2 (.cons p7 (.cons p2347 .nil))) (by decide +kernel)
private theorem p7094018717 : Nat.Prime 7094018717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (26987, 1), (65717, 1)]) (.cons p2 (.cons p26987 (.cons p65717 .nil))) (by decide +kernel)
private theorem p709401943 : Nat.Prime 709401943 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (17, 2), (131, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p131 (.cons p347 .nil))))) (by decide +kernel)
private theorem p7094019431 : Nat.Prime 7094019431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (709401943, 1)]) (.cons p2 (.cons p5 (.cons p709401943 .nil))) (by decide +kernel)
private theorem row21055 : Covered 21055 21056 :=
  one (certified_pair (j:=21055) (d:=357) p7094018717 p7094019431 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p82483 : Nat.Prime 82483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p233 .nil)))) (by decide +kernel)
private theorem p7094692763 : Nat.Prime 7094692763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (1483, 1), (82483, 1)]) (.cons p2 (.cons p29 (.cons p1483 (.cons p82483 .nil)))) (by decide +kernel)
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p31649 : Nat.Prime 31649 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p7094693033 : Nat.Prime 7094693033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (4003, 1), (31649, 1)]) (.cons p2 (.cons p7 (.cons p4003 (.cons p31649 .nil)))) (by decide +kernel)
private theorem row21056 : Covered 21056 21057 :=
  one (certified_pair (j:=21056) (d:=135) p7094692763 p7094693033 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p7095366601 : Nat.Prime 7095366601 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (7, 3), (23, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p1499 .nil)))))) (by decide +kernel)
private theorem p15161 : Nat.Prime 15161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p379 .nil))) (by decide +kernel)
private theorem p394187 : Nat.Prime 394187 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (15161, 1)]) (.cons p2 (.cons p13 (.cons p15161 .nil))) (by decide +kernel)
private theorem p7883741 : Nat.Prime 7883741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (394187, 1)]) (.cons p2 (.cons p5 (.cons p394187 .nil))) (by decide +kernel)
private theorem p1182561151 : Nat.Prime 1182561151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7883741, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7883741 .nil)))) (by decide +kernel)
private theorem p7095366907 : Nat.Prime 7095366907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1182561151, 1)]) (.cons p2 (.cons p3 (.cons p1182561151 .nil))) (by decide +kernel)
private theorem row21057 : Covered 21057 21058 :=
  one (certified_pair (j:=21057) (d:=153) p7095366601 p7095366907 (by decide +kernel))
private theorem p14431 : Nat.Prime 14431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p7096040183 : Nat.Prime 7096040183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (31, 1), (103, 1), (14431, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p31 (.cons p103 (.cons p14431 .nil)))))) (by decide +kernel)
private theorem p788449 : Nat.Prime 788449 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (43, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p191 .nil)))) (by decide +kernel)
private theorem p70960411 : Nat.Prime 70960411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (788449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p788449 .nil)))) (by decide +kernel)
private theorem p7096041101 : Nat.Prime 7096041101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (70960411, 1)]) (.cons p2 (.cons p5 (.cons p70960411 .nil))) (by decide +kernel)
private theorem row21058 : Covered 21058 21059 :=
  one (certified_pair (j:=21058) (d:=459) p7096040183 p7096041101 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p38569099 : Nat.Prime 38569099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1181, 1), (5443, 1)]) (.cons p2 (.cons p3 (.cons p1181 (.cons p5443 .nil)))) (by decide +kernel)
private theorem p7096714217 : Nat.Prime 7096714217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (38569099, 1)]) (.cons p2 (.cons p23 (.cons p38569099 .nil))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p16931 : Nat.Prime 16931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1693, 1)]) (.cons p2 (.cons p5 (.cons p1693 .nil))) (by decide +kernel)
private theorem p135449 : Nat.Prime 135449 :=
  certified_prime (a:=3) (f:=[(2, 3), (16931, 1)]) (.cons p2 (.cons p16931 .nil)) (by decide +kernel)
private theorem p7096714907 : Nat.Prime 7096714907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (23, 1), (67, 1), (135449, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p67 (.cons p135449 .nil))))) (by decide +kernel)
private theorem row21059 : Covered 21059 21060 :=
  one (certified_pair (j:=21059) (d:=345) p7096714217 p7096714907 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p58921 : Nat.Prime 58921 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p491 .nil)))) (by decide +kernel)
private theorem p28164239 : Nat.Prime 28164239 :=
  certified_prime (a:=11) (f:=[(2, 1), (239, 1), (58921, 1)]) (.cons p2 (.cons p239 (.cons p58921 .nil))) (by decide +kernel)
private theorem p7097388229 : Nat.Prime 7097388229 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 2), (7, 1), (28164239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p28164239 .nil)))) (by decide +kernel)
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p73181 : Nat.Prime 73181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3659, 1)]) (.cons p2 (.cons p5 (.cons p3659 .nil))) (by decide +kernel)
private theorem p2634517 : Nat.Prime 2634517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (73181, 1)]) (.cons p2 (.cons p3 (.cons p73181 .nil))) (by decide +kernel)
private theorem p7097388799 : Nat.Prime 7097388799 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (449, 1), (2634517, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p2634517 .nil)))) (by decide +kernel)
private theorem row21060 : Covered 21060 21061 :=
  one (certified_pair (j:=21060) (d:=285) p7097388229 p7097388799 (by decide +kernel))
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p7409251 : Nat.Prime 7409251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 3), (37, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p89 .nil))))) (by decide +kernel)
private theorem p7098062459 : Nat.Prime 7098062459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (479, 1), (7409251, 1)]) (.cons p2 (.cons p479 (.cons p7409251 .nil))) (by decide +kernel)
private theorem p24979 : Nat.Prime 24979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p181 .nil)))) (by decide +kernel)
private theorem p299749 : Nat.Prime 299749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (24979, 1)]) (.cons p2 (.cons p3 (.cons p24979 .nil))) (by decide +kernel)
private theorem p1198997 : Nat.Prime 1198997 :=
  certified_prime (a:=2) (f:=[(2, 2), (299749, 1)]) (.cons p2 (.cons p299749 .nil)) (by decide +kernel)
private theorem p23979941 : Nat.Prime 23979941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1198997, 1)]) (.cons p2 (.cons p5 (.cons p1198997 .nil))) (by decide +kernel)
private theorem p7098062537 : Nat.Prime 7098062537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (37, 1), (23979941, 1)]) (.cons p2 (.cons p37 (.cons p23979941 .nil))) (by decide +kernel)
private theorem row21061 : Covered 21061 21062 :=
  one (certified_pair (j:=21061) (d:=39) p7098062459 p7098062537 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p7098736181 : Nat.Prime 7098736181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (79, 1), (109, 1), (877, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p79 (.cons p109 (.cons p877 .nil)))))) (by decide +kernel)
private theorem p9293 : Nat.Prime 9293 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (101, 1)]) (.cons p2 (.cons p23 (.cons p101 .nil))) (by decide +kernel)
private theorem p1774684211 : Nat.Prime 1774684211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 2), (113, 1), (9293, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p113 (.cons p9293 .nil))))) (by decide +kernel)
private theorem p3549368423 : Nat.Prime 3549368423 :=
  certified_prime (a:=5) (f:=[(2, 1), (1774684211, 1)]) (.cons p2 (.cons p1774684211 .nil)) (by decide +kernel)
private theorem p7098736847 : Nat.Prime 7098736847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3549368423, 1)]) (.cons p2 (.cons p3549368423 .nil)) (by decide +kernel)
private theorem row21062 : Covered 21062 21063 :=
  one (certified_pair (j:=21062) (d:=333) p7098736181 p7098736847 (by decide +kernel))
private theorem p925849 : Nat.Prime 925849 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p167 .nil))))) (by decide +kernel)
private theorem p7099410133 : Nat.Prime 7099410133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (71, 1), (925849, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p925849 .nil)))) (by decide +kernel)
private theorem p1779301 : Nat.Prime 1779301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 2), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p659 .nil)))) (by decide +kernel)
private theorem p7099410991 : Nat.Prime 7099410991 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (1779301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p1779301 .nil)))))) (by decide +kernel)
private theorem row21063 : Covered 21063 21064 :=
  one (certified_pair (j:=21063) (d:=429) p7099410133 p7099410991 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p51539 : Nat.Prime 51539 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (353, 1)]) (.cons p2 (.cons p73 (.cons p353 .nil))) (by decide +kernel)
private theorem p103079 : Nat.Prime 103079 :=
  certified_prime (a:=7) (f:=[(2, 1), (51539, 1)]) (.cons p2 (.cons p51539 .nil)) (by decide +kernel)
private theorem p3092371 : Nat.Prime 3092371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (103079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103079 .nil)))) (by decide +kernel)
private theorem p7100083817 : Nat.Prime 7100083817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (41, 1), (3092371, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p3092371 .nil)))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p37139 : Nat.Prime 37139 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (599, 1)]) (.cons p2 (.cons p31 (.cons p599 .nil))) (by decide +kernel)
private theorem p3550042733 : Nat.Prime 3550042733 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1039, 1), (37139, 1)]) (.cons p2 (.cons p23 (.cons p1039 (.cons p37139 .nil)))) (by decide +kernel)
private theorem p7100085467 : Nat.Prime 7100085467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3550042733, 1)]) (.cons p2 (.cons p3550042733 .nil)) (by decide +kernel)
private theorem row21064 : Covered 21064 21065 :=
  one (certified_pair (j:=21064) (d:=825) p7100083817 p7100085467 (by decide +kernel))
private theorem p73613 : Nat.Prime 73613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p239 .nil)))) (by decide +kernel)
private theorem p147227 : Nat.Prime 147227 :=
  certified_prime (a:=2) (f:=[(2, 1), (73613, 1)]) (.cons p2 (.cons p73613 .nil)) (by decide +kernel)
private theorem p7100758211 : Nat.Prime 7100758211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (53, 1), (147227, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p53 (.cons p147227 .nil)))))) (by decide +kernel)
private theorem p183691 : Nat.Prime 183691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p157 .nil))))) (by decide +kernel)
private theorem p7100759297 : Nat.Prime 7100759297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (151, 1), (183691, 1)]) (.cons p2 (.cons p151 (.cons p183691 .nil))) (by decide +kernel)
private theorem row21065 : Covered 21065 21066 :=
  one (certified_pair (j:=21065) (d:=543) p7100758211 p7100759297 (by decide +kernel))
private theorem p79847 : Nat.Prime 79847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p83 .nil)))) (by decide +kernel)
private theorem p7101432487 : Nat.Prime 7101432487 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 6), (61, 1), (79847, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p79847 .nil)))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p501089 : Nat.Prime 501089 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (2237, 1)]) (.cons p2 (.cons p7 (.cons p2237 .nil))) (by decide +kernel)
private theorem p7101433309 : Nat.Prime 7101433309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1181, 1), (501089, 1)]) (.cons p2 (.cons p3 (.cons p1181 (.cons p501089 .nil)))) (by decide +kernel)
private theorem row21066 : Covered 21066 21067 :=
  one (certified_pair (j:=21066) (d:=411) p7101432487 p7101433309 (by decide +kernel))
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p25547147 : Nat.Prime 25547147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3191, 1), (4003, 1)]) (.cons p2 (.cons p3191 (.cons p4003 .nil))) (by decide +kernel)
private theorem p7102106867 : Nat.Prime 7102106867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (139, 1), (25547147, 1)]) (.cons p2 (.cons p139 (.cons p25547147 .nil))) (by decide +kernel)
private theorem p65809 : Nat.Prime 65809 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p7102107281 : Nat.Prime 7102107281 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (19, 1), (71, 1), (65809, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p71 (.cons p65809 .nil))))) (by decide +kernel)
private theorem row21067 : Covered 21067 21068 :=
  one (certified_pair (j:=21067) (d:=207) p7102106867 p7102107281 (by decide +kernel))
private theorem p273289 : Nat.Prime 273289 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (59, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p193 .nil)))) (by decide +kernel)
private theorem p7102781111 : Nat.Prime 7102781111 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (23, 1), (113, 1), (273289, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p113 (.cons p273289 .nil))))) (by decide +kernel)
private theorem p77477 : Nat.Prime 77477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2767, 1)]) (.cons p2 (.cons p7 (.cons p2767 .nil))) (by decide +kernel)
private theorem p7102781453 : Nat.Prime 7102781453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (41, 1), (43, 1), (77477, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p43 (.cons p77477 .nil))))) (by decide +kernel)
private theorem row21068 : Covered 21068 21069 :=
  one (certified_pair (j:=21068) (d:=171) p7102781111 p7102781453 (by decide +kernel))
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p238451 : Nat.Prime 238451 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (19, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p251 .nil)))) (by decide +kernel)
private theorem p7103455291 : Nat.Prime 7103455291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (331, 1), (238451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 (.cons p238451 .nil))))) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p924929 : Nat.Prime 924929 :=
  certified_prime (a:=3) (f:=[(2, 8), (3613, 1)]) (.cons p2 (.cons p3613 .nil)) (by decide +kernel)
private theorem p7399433 : Nat.Prime 7399433 :=
  certified_prime (a:=3) (f:=[(2, 3), (924929, 1)]) (.cons p2 (.cons p924929 .nil)) (by decide +kernel)
private theorem p147988661 : Nat.Prime 147988661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7399433, 1)]) (.cons p2 (.cons p5 (.cons p7399433 .nil))) (by decide +kernel)
private theorem p295977323 : Nat.Prime 295977323 :=
  certified_prime (a:=2) (f:=[(2, 1), (147988661, 1)]) (.cons p2 (.cons p147988661 .nil)) (by decide +kernel)
private theorem p7103455753 : Nat.Prime 7103455753 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (295977323, 1)]) (.cons p2 (.cons p3 (.cons p295977323 .nil))) (by decide +kernel)
private theorem row21069 : Covered 21069 21070 :=
  one (certified_pair (j:=21069) (d:=231) p7103455291 p7103455753 (by decide +kernel))
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p303959 : Nat.Prime 303959 :=
  certified_prime (a:=13) (f:=[(2, 1), (379, 1), (401, 1)]) (.cons p2 (.cons p379 (.cons p401 .nil))) (by decide +kernel)
private theorem p7104129749 : Nat.Prime 7104129749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5843, 1), (303959, 1)]) (.cons p2 (.cons p5843 (.cons p303959 .nil))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7927 : Nat.Prime 7927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p34469 : Nat.Prime 34469 :=
  certified_prime (a:=10) (f:=[(2, 2), (7, 1), (1231, 1)]) (.cons p2 (.cons p7 (.cons p1231 .nil))) (by decide +kernel)
private theorem p7104129839 : Nat.Prime 7104129839 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (13, 1), (7927, 1), (34469, 1)]) (.cons p2 (.cons p13 (.cons p7927 (.cons p34469 .nil)))) (by decide +kernel)
private theorem row21070 : Covered 21070 21071 :=
  one (certified_pair (j:=21070) (d:=45) p7104129749 p7104129839 (by decide +kernel))
private theorem p612061 : Nat.Prime 612061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (101, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p7104804089 : Nat.Prime 7104804089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1451, 1), (612061, 1)]) (.cons p2 (.cons p1451 (.cons p612061 .nil))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p711049 : Nat.Prime 711049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (43, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2844197 : Nat.Prime 2844197 :=
  certified_prime (a:=2) (f:=[(2, 2), (711049, 1)]) (.cons p2 (.cons p711049 .nil)) (by decide +kernel)
private theorem p7104804107 : Nat.Prime 7104804107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1249, 1), (2844197, 1)]) (.cons p2 (.cons p1249 (.cons p2844197 .nil))) (by decide +kernel)
private theorem row21071 : Covered 21071 21072 :=
  one (certified_pair (j:=21071) (d:=9) p7104804089 p7104804107 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p754297 : Nat.Prime 754297 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (53, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p593 .nil)))) (by decide +kernel)
private theorem p7105477741 : Nat.Prime 7105477741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (157, 1), (754297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p754297 .nil))))) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p7105479127 : Nat.Prime 7105479127 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (293, 1), (1049, 1), (3853, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p1049 (.cons p3853 .nil))))) (by decide +kernel)
private theorem row21072 : Covered 21072 21073 :=
  one (certified_pair (j:=21072) (d:=693) p7105477741 p7105479127 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p255617 : Nat.Prime 255617 :=
  certified_prime (a:=3) (f:=[(2, 7), (1997, 1)]) (.cons p2 (.cons p1997 .nil)) (by decide +kernel)
private theorem p7106152601 : Nat.Prime 7106152601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (139, 1), (255617, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p255617 .nil)))) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p7106153003 : Nat.Prime 7106153003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (31, 1), (71, 1), (5399, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p31 (.cons p71 (.cons p5399 .nil)))))) (by decide +kernel)
private theorem row21073 : Covered 21073 21074 :=
  one (certified_pair (j:=21073) (d:=201) p7106152601 p7106153003 (by decide +kernel))
private theorem p3305501 : Nat.Prime 3305501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p601 .nil)))) (by decide +kernel)
private theorem p7106827151 : Nat.Prime 7106827151 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (43, 1), (3305501, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p3305501 .nil)))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7106827253 : Nat.Prime 7106827253 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (967, 1), (8467, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p967 (.cons p8467 .nil))))) (by decide +kernel)
private theorem row21074 : Covered 21074 21075 :=
  one (certified_pair (j:=21074) (d:=51) p7106827151 p7106827253 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p4261 : Nat.Prime 4261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p7107501397 : Nat.Prime 7107501397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (229, 1), (607, 1), (4261, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p607 (.cons p4261 .nil))))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p11159 : Nat.Prime 11159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (797, 1)]) (.cons p2 (.cons p7 (.cons p797 .nil))) (by decide +kernel)
private theorem p7107501871 : Nat.Prime 7107501871 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (337, 1), (11159, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p337 (.cons p11159 .nil)))))) (by decide +kernel)
private theorem row21075 : Covered 21075 21076 :=
  one (certified_pair (j:=21075) (d:=237) p7107501397 p7107501871 (by decide +kernel))
private theorem p90313 : Nat.Prime 90313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p71 .nil)))) (by decide +kernel)
private theorem p7108174979 : Nat.Prime 7108174979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (29, 1), (59, 1), (90313, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p59 (.cons p90313 .nil))))) (by decide +kernel)
private theorem p193493 : Nat.Prime 193493 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (61, 2)]) (.cons p2 (.cons p13 (.cons p61 .nil))) (by decide +kernel)
private theorem p386987 : Nat.Prime 386987 :=
  certified_prime (a:=2) (f:=[(2, 1), (193493, 1)]) (.cons p2 (.cons p193493 .nil)) (by decide +kernel)
private theorem p7108177217 : Nat.Prime 7108177217 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 6), (7, 1), (41, 1), (386987, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p386987 .nil)))) (by decide +kernel)
private theorem row21076 : Covered 21076 21077 :=
  one (certified_pair (j:=21076) (d:=1119) p7108174979 p7108177217 (by decide +kernel))
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p836729 : Nat.Prime 836729 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (2551, 1)]) (.cons p2 (.cons p41 (.cons p2551 .nil))) (by decide +kernel)
private theorem p1777212397 : Nat.Prime 1777212397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (59, 1), (836729, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p836729 .nil)))) (by decide +kernel)
private theorem p7108849589 : Nat.Prime 7108849589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1777212397, 1)]) (.cons p2 (.cons p1777212397 .nil)) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p13627 : Nat.Prime 13627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p7108851599 : Nat.Prime 7108851599 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (109, 1), (2393, 1), (13627, 1)]) (.cons p2 (.cons p109 (.cons p2393 (.cons p13627 .nil)))) (by decide +kernel)
private theorem row21077 : Covered 21077 21078 :=
  one (certified_pair (j:=21077) (d:=1005) p7108849589 p7108851599 (by decide +kernel))
private theorem p152147 : Nat.Prime 152147 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (599, 1)]) (.cons p2 (.cons p127 (.cons p599 .nil))) (by decide +kernel)
private theorem p107720077 : Nat.Prime 107720077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (152147, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p152147 .nil)))) (by decide +kernel)
private theorem p7109525083 : Nat.Prime 7109525083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (107720077, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107720077 .nil)))) (by decide +kernel)
private theorem p680989 : Nat.Prime 680989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p67 .nil))))) (by decide +kernel)
private theorem p7109525161 : Nat.Prime 7109525161 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (29, 1), (680989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p680989 .nil))))) (by decide +kernel)
private theorem row21078 : Covered 21078 21079 :=
  one (certified_pair (j:=21078) (d:=39) p7109525083 p7109525161 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5847203 : Nat.Prime 5847203 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1), (4561, 1)]) (.cons p2 (.cons p641 (.cons p4561 .nil))) (by decide +kernel)
private theorem p11694407 : Nat.Prime 11694407 :=
  certified_prime (a:=5) (f:=[(2, 1), (5847203, 1)]) (.cons p2 (.cons p5847203 .nil)) (by decide +kernel)
private theorem p7110199457 : Nat.Prime 7110199457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (19, 1), (11694407, 1)]) (.cons p2 (.cons p19 (.cons p11694407 .nil))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4114699 : Nat.Prime 4114699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (313, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p222193747 : Nat.Prime 222193747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (4114699, 1)]) (.cons p2 (.cons p3 (.cons p4114699 .nil))) (by decide +kernel)
private theorem p3555099953 : Nat.Prime 3555099953 :=
  certified_prime (a:=3) (f:=[(2, 4), (222193747, 1)]) (.cons p2 (.cons p222193747 .nil)) (by decide +kernel)
private theorem p7110199907 : Nat.Prime 7110199907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3555099953, 1)]) (.cons p2 (.cons p3555099953 .nil)) (by decide +kernel)
private theorem row21079 : Covered 21079 21080 :=
  one (certified_pair (j:=21079) (d:=225) p7110199457 p7110199907 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p21929 : Nat.Prime 21929 :=
  certified_prime (a:=3) (f:=[(2, 3), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p11359223 : Nat.Prime 11359223 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (21929, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p21929 .nil)))) (by decide +kernel)
private theorem p7110873599 : Nat.Prime 7110873599 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (313, 1), (11359223, 1)]) (.cons p2 (.cons p313 (.cons p11359223 .nil))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p354551 : Nat.Prime 354551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p77292119 : Nat.Prime 77292119 :=
  certified_prime (a:=7) (f:=[(2, 1), (109, 1), (354551, 1)]) (.cons p2 (.cons p109 (.cons p354551 .nil))) (by decide +kernel)
private theorem p7110874949 : Nat.Prime 7110874949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (77292119, 1)]) (.cons p2 (.cons p23 (.cons p77292119 .nil))) (by decide +kernel)
private theorem row21080 : Covered 21080 21081 :=
  one (certified_pair (j:=21080) (d:=675) p7110873599 p7110874949 (by decide +kernel))
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p81299 : Nat.Prime 81299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (5807, 1)]) (.cons p2 (.cons p7 (.cons p5807 .nil))) (by decide +kernel)
private theorem p7111548727 : Nat.Prime 7111548727 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (61, 1), (239, 1), (81299, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p239 (.cons p81299 .nil))))) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p7111549069 : Nat.Prime 7111549069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (1307, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1307 (.cons p2683 .nil))))) (by decide +kernel)
private theorem row21081 : Covered 21081 21082 :=
  one (certified_pair (j:=21081) (d:=171) p7111548727 p7111549069 (by decide +kernel))
private theorem p121369 : Nat.Prime 121369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p389 .nil)))) (by decide +kernel)
private theorem p7112223401 : Nat.Prime 7112223401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (293, 1), (121369, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p121369 .nil)))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p21347 : Nat.Prime 21347 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (821, 1)]) (.cons p2 (.cons p13 (.cons p821 .nil))) (by decide +kernel)
private theorem p6959123 : Nat.Prime 6959123 :=
  certified_prime (a:=2) (f:=[(2, 1), (163, 1), (21347, 1)]) (.cons p2 (.cons p163 (.cons p21347 .nil))) (by decide +kernel)
private theorem p7112223707 : Nat.Prime 7112223707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (73, 1), (6959123, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p6959123 .nil)))) (by decide +kernel)
private theorem row21082 : Covered 21082 21083 :=
  one (certified_pair (j:=21082) (d:=153) p7112223401 p7112223707 (by decide +kernel))
private theorem p208223 : Nat.Prime 208223 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (107, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p139 .nil)))) (by decide +kernel)
private theorem p7112897681 : Nat.Prime 7112897681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (61, 1), (208223, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 (.cons p208223 .nil))))) (by decide +kernel)
private theorem p362903 : Nat.Prime 362903 :=
  certified_prime (a:=5) (f:=[(2, 1), (421, 1), (431, 1)]) (.cons p2 (.cons p421 (.cons p431 .nil))) (by decide +kernel)
private theorem p3556449401 : Nat.Prime 3556449401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 2), (362903, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p362903 .nil)))) (by decide +kernel)
private theorem p7112898803 : Nat.Prime 7112898803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3556449401, 1)]) (.cons p2 (.cons p3556449401 .nil)) (by decide +kernel)
private theorem row21083 : Covered 21083 21084 :=
  one (certified_pair (j:=21083) (d:=561) p7112897681 p7112898803 (by decide +kernel))
private theorem p26017 : Nat.Prime 26017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p1821191 : Nat.Prime 1821191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (26017, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p26017 .nil)))) (by decide +kernel)
private theorem p7113572047 : Nat.Prime 7113572047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (31, 1), (1821191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p1821191 .nil))))) (by decide +kernel)
private theorem p15139 : Nat.Prime 15139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p39157 : Nat.Prime 39157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p251 .nil)))) (by decide +kernel)
private theorem p7113573877 : Nat.Prime 7113573877 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (15139, 1), (39157, 1)]) (.cons p2 (.cons p3 (.cons p15139 (.cons p39157 .nil)))) (by decide +kernel)
private theorem row21084 : Covered 21084 21085 :=
  one (certified_pair (j:=21084) (d:=915) p7113572047 p7113573877 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p122659441 : Nat.Prime 122659441 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 1), (5, 1), (19, 1), (37, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p37 (.cons p727 .nil)))))) (by decide +kernel)
private theorem p7114247579 : Nat.Prime 7114247579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (122659441, 1)]) (.cons p2 (.cons p29 (.cons p122659441 .nil))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p53639 : Nat.Prime 53639 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (2063, 1)]) (.cons p2 (.cons p13 (.cons p2063 .nil))) (by decide +kernel)
private theorem p7114247849 : Nat.Prime 7114247849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (59, 1), (281, 1), (53639, 1)]) (.cons p2 (.cons p59 (.cons p281 (.cons p53639 .nil)))) (by decide +kernel)
private theorem row21085 : Covered 21085 21086 :=
  one (certified_pair (j:=21085) (d:=135) p7114247579 p7114247849 (by decide +kernel))
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p60295951 : Nat.Prime 60295951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (13, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p937 .nil)))))) (by decide +kernel)
private theorem p7114922219 : Nat.Prime 7114922219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (60295951, 1)]) (.cons p2 (.cons p59 (.cons p60295951 .nil))) (by decide +kernel)
private theorem p409657 : Nat.Prime 409657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p7114922777 : Nat.Prime 7114922777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (167, 1), (409657, 1)]) (.cons p2 (.cons p13 (.cons p167 (.cons p409657 .nil)))) (by decide +kernel)
private theorem row21086 : Covered 21086 21087 :=
  one (certified_pair (j:=21086) (d:=279) p7114922219 p7114922777 (by decide +kernel))
private theorem p9431 : Nat.Prime 9431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p339517 : Nat.Prime 339517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (9431, 1)]) (.cons p2 (.cons p3 (.cons p9431 .nil))) (by decide +kernel)
private theorem p7115597287 : Nat.Prime 7115597287 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (499, 1), (339517, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p499 (.cons p339517 .nil))))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7115597341 : Nat.Prime 7115597341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (193, 1), (653, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p653 (.cons p941 .nil)))))) (by decide +kernel)
private theorem row21087 : Covered 21087 21088 :=
  one (certified_pair (j:=21087) (d:=27) p7115597287 p7115597341 (by decide +kernel))
private theorem p10859 : Nat.Prime 10859 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p61 (.cons p89 .nil))) (by decide +kernel)
private theorem p327667 : Nat.Prime 327667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (97, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p563 .nil)))) (by decide +kernel)
private theorem p7116271907 : Nat.Prime 7116271907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (10859, 1), (327667, 1)]) (.cons p2 (.cons p10859 (.cons p327667 .nil))) (by decide +kernel)
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p174281 : Nat.Prime 174281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (4357, 1)]) (.cons p2 (.cons p5 (.cons p4357 .nil))) (by decide +kernel)
private theorem p348563 : Nat.Prime 348563 :=
  certified_prime (a:=2) (f:=[(2, 1), (174281, 1)]) (.cons p2 (.cons p174281 .nil)) (by decide +kernel)
private theorem p697127 : Nat.Prime 697127 :=
  certified_prime (a:=5) (f:=[(2, 1), (348563, 1)]) (.cons p2 (.cons p348563 .nil)) (by decide +kernel)
private theorem p7116272417 : Nat.Prime 7116272417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 1), (29, 1), (697127, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p697127 .nil)))) (by decide +kernel)
private theorem row21088 : Covered 21088 21089 :=
  one (certified_pair (j:=21088) (d:=255) p7116271907 p7116272417 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p29153 : Nat.Prime 29153 :=
  certified_prime (a:=3) (f:=[(2, 5), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p61031 : Nat.Prime 61031 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (17, 1), (359, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p359 .nil)))) (by decide +kernel)
private theorem p7116946973 : Nat.Prime 7116946973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29153, 1), (61031, 1)]) (.cons p2 (.cons p29153 (.cons p61031 .nil))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p7820821 : Nat.Prime 7820821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2069 .nil))))) (by decide +kernel)
private theorem p7116947111 : Nat.Prime 7116947111 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (7820821, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p7820821 .nil))))) (by decide +kernel)
private theorem row21089 : Covered 21089 21090 :=
  one (certified_pair (j:=21089) (d:=69) p7116946973 p7116947111 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p102203 : Nat.Prime 102203 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (373, 1)]) (.cons p2 (.cons p137 (.cons p373 .nil))) (by decide +kernel)
private theorem p7117621327 : Nat.Prime 7117621327 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (53, 1), (73, 1), (102203, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p73 (.cons p102203 .nil))))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p62011 : Nat.Prime 62011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p7117622581 : Nat.Prime 7117622581 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (1913, 1), (62011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1913 (.cons p62011 .nil))))) (by decide +kernel)
private theorem row21090 : Covered 21090 21091 :=
  one (certified_pair (j:=21090) (d:=627) p7117621327 p7117622581 (by decide +kernel))
private theorem p6089 : Nat.Prime 6089 :=
  certified_prime (a:=3) (f:=[(2, 3), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p7118296739 : Nat.Prime 7118296739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (79, 1), (151, 1), (6089, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p151 (.cons p6089 .nil))))) (by decide +kernel)
private theorem p7118297057 : Nat.Prime 7118297057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (13, 1), (43, 1), (383, 1), (1039, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p383 (.cons p1039 .nil))))) (by decide +kernel)
private theorem row21091 : Covered 21091 21092 :=
  one (certified_pair (j:=21091) (d:=159) p7118296739 p7118297057 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p37181 : Nat.Prime 37181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7118971709 : Nat.Prime 7118971709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (151, 1), (317, 1), (37181, 1)]) (.cons p2 (.cons p151 (.cons p317 (.cons p37181 .nil)))) (by decide +kernel)
private theorem p7118972039 : Nat.Prime 7118972039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (67, 1), (131, 1), (307, 1), (1321, 1)]) (.cons p2 (.cons p67 (.cons p131 (.cons p307 (.cons p1321 .nil))))) (by decide +kernel)
private theorem row21092 : Covered 21092 21093 :=
  one (certified_pair (j:=21092) (d:=165) p7118971709 p7118972039 (by decide +kernel))
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p145757 : Nat.Prime 145757 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2803, 1)]) (.cons p2 (.cons p13 (.cons p2803 .nil))) (by decide +kernel)
private theorem p7119646423 : Nat.Prime 7119646423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (1163, 1), (145757, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1163 (.cons p145757 .nil))))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9127753 : Nat.Prime 9127753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (37, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p541 .nil))))) (by decide +kernel)
private theorem p7119647341 : Nat.Prime 7119647341 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (9127753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p9127753 .nil))))) (by decide +kernel)
private theorem row21093 : Covered 21093 21094 :=
  one (certified_pair (j:=21093) (d:=459) p7119646423 p7119647341 (by decide +kernel))
private theorem p105097 : Nat.Prime 105097 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (29, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p151 .nil)))) (by decide +kernel)
private theorem p7120321751 : Nat.Prime 7120321751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 3), (271, 1), (105097, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p105097 .nil)))) (by decide +kernel)
private theorem p277747 : Nat.Prime 277747 :=
  certified_prime (a:=28) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p389 .nil))))) (by decide +kernel)
private theorem p7120322093 : Nat.Prime 7120322093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (29, 1), (277747, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p29 (.cons p277747 .nil))))) (by decide +kernel)
private theorem row21094 : Covered 21094 21095 :=
  one (certified_pair (j:=21094) (d:=171) p7120321751 p7120322093 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p33713 : Nat.Prime 33713 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p5259229 : Nat.Prime 5259229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (33713, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p33713 .nil)))) (by decide +kernel)
private theorem p7120996067 : Nat.Prime 7120996067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (677, 1), (5259229, 1)]) (.cons p2 (.cons p677 (.cons p5259229 .nil))) (by decide +kernel)
private theorem p37717 : Nat.Prime 37717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p449 .nil)))) (by decide +kernel)
private theorem p377171 : Nat.Prime 377171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (37717, 1)]) (.cons p2 (.cons p5 (.cons p37717 .nil))) (by decide +kernel)
private theorem p754343 : Nat.Prime 754343 :=
  certified_prime (a:=5) (f:=[(2, 1), (377171, 1)]) (.cons p2 (.cons p377171 .nil)) (by decide +kernel)
private theorem p7120997921 : Nat.Prime 7120997921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (59, 1), (754343, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p754343 .nil)))) (by decide +kernel)
private theorem row21095 : Covered 21095 21096 :=
  one (certified_pair (j:=21095) (d:=927) p7120996067 p7120997921 (by decide +kernel))
private theorem p2407597 : Nat.Prime 2407597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (313, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p641 .nil)))) (by decide +kernel)
private theorem p7121671927 : Nat.Prime 7121671927 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (29, 1), (2407597, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p2407597 .nil))))) (by decide +kernel)
private theorem p13049 : Nat.Prime 13049 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p233 .nil))) (by decide +kernel)
private theorem p156589 : Nat.Prime 156589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13049, 1)]) (.cons p2 (.cons p3 (.cons p13049 .nil))) (by decide +kernel)
private theorem p1565891 : Nat.Prime 1565891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (156589, 1)]) (.cons p2 (.cons p5 (.cons p156589 .nil))) (by decide +kernel)
private theorem p7121672269 : Nat.Prime 7121672269 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (379, 1), (1565891, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p1565891 .nil)))) (by decide +kernel)
private theorem row21096 : Covered 21096 21097 :=
  one (certified_pair (j:=21096) (d:=171) p7121671927 p7121672269 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p7122347207 : Nat.Prime 7122347207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (103, 1), (1117, 1), (2381, 1)]) (.cons p2 (.cons p13 (.cons p103 (.cons p1117 (.cons p2381 .nil))))) (by decide +kernel)
private theorem p5273 : Nat.Prime 5273 :=
  certified_prime (a:=3) (f:=[(2, 3), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p12718477 : Nat.Prime 12718477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (67, 1), (5273, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p5273 .nil)))) (by decide +kernel)
private theorem p50873909 : Nat.Prime 50873909 :=
  certified_prime (a:=2) (f:=[(2, 2), (12718477, 1)]) (.cons p2 (.cons p12718477 .nil)) (by decide +kernel)
private theorem p7122347261 : Nat.Prime 7122347261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (50873909, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p50873909 .nil)))) (by decide +kernel)
private theorem row21097 : Covered 21097 21098 :=
  one (certified_pair (j:=21097) (d:=27) p7122347207 p7122347261 (by decide +kernel))
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2480161 : Nat.Prime 2480161 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (5167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5167 .nil)))) (by decide +kernel)
private theorem p7123022393 : Nat.Prime 7123022393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (359, 1), (2480161, 1)]) (.cons p2 (.cons p359 (.cons p2480161 .nil))) (by decide +kernel)
private theorem p139969 : Nat.Prime 139969 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 7)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7123022411 : Nat.Prime 7123022411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (727, 1), (139969, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p727 (.cons p139969 .nil))))) (by decide +kernel)
private theorem row21098 : Covered 21098 21099 :=
  one (certified_pair (j:=21098) (d:=9) p7123022393 p7123022411 (by decide +kernel))
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p7709629 : Nat.Prime 7709629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (601, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p601 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p7123697197 : Nat.Prime 7123697197 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (7709629, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p7709629 .nil))))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p32029 : Nat.Prime 32029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p157 .nil)))) (by decide +kernel)
private theorem p7123698007 : Nat.Prime 7123698007 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (1951, 1), (32029, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1951 (.cons p32029 .nil))))) (by decide +kernel)
private theorem row21099 : Covered 21099 21100 :=
  one (certified_pair (j:=21099) (d:=405) p7123697197 p7123698007 (by decide +kernel))
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p530087 : Nat.Prime 530087 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (3733, 1)]) (.cons p2 (.cons p71 (.cons p3733 .nil))) (by decide +kernel)
private theorem p3180523 : Nat.Prime 3180523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (530087, 1)]) (.cons p2 (.cons p3 (.cons p530087 .nil))) (by decide +kernel)
private theorem p12722093 : Nat.Prime 12722093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3180523, 1)]) (.cons p2 (.cons p3180523 .nil)) (by decide +kernel)
private theorem p7124372081 : Nat.Prime 7124372081 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (12722093, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p12722093 .nil)))) (by decide +kernel)
private theorem p22501 : Nat.Prime 22501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 4)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p630029 : Nat.Prime 630029 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (22501, 1)]) (.cons p2 (.cons p7 (.cons p22501 .nil))) (by decide +kernel)
private theorem p1260059 : Nat.Prime 1260059 :=
  certified_prime (a:=2) (f:=[(2, 1), (630029, 1)]) (.cons p2 (.cons p630029 .nil)) (by decide +kernel)
private theorem p7124373587 : Nat.Prime 7124373587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (257, 1), (1260059, 1)]) (.cons p2 (.cons p11 (.cons p257 (.cons p1260059 .nil)))) (by decide +kernel)
private theorem row21100 : Covered 21100 21101 :=
  one (certified_pair (j:=21100) (d:=753) p7124372081 p7124373587 (by decide +kernel))
private theorem p5591 : Nat.Prime 5591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p7125047399 : Nat.Prime 7125047399 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (227, 1), (401, 1), (5591, 1)]) (.cons p2 (.cons p7 (.cons p227 (.cons p401 (.cons p5591 .nil))))) (by decide +kernel)
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p5802157 : Nat.Prime 5802157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (41, 1), (3931, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3931 .nil)))) (by decide +kernel)
private theorem p7125048797 : Nat.Prime 7125048797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (307, 1), (5802157, 1)]) (.cons p2 (.cons p307 (.cons p5802157 .nil))) (by decide +kernel)
private theorem row21101 : Covered 21101 21102 :=
  one (certified_pair (j:=21101) (d:=699) p7125047399 p7125048797 (by decide +kernel))
private theorem p10150603 : Nat.Prime 10150603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (127, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p127 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p7125723307 : Nat.Prime 7125723307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (10150603, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p10150603 .nil)))) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p59381029 : Nat.Prime 59381029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (67, 1), (3517, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p3517 .nil))))) (by decide +kernel)
private theorem p7125723481 : Nat.Prime 7125723481 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (59381029, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59381029 .nil)))) (by decide +kernel)
private theorem row21102 : Covered 21102 21103 :=
  one (certified_pair (j:=21102) (d:=87) p7125723307 p7125723481 (by decide +kernel))
private theorem p5477 : Nat.Prime 5477 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p7126398551 : Nat.Prime 7126398551 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 2), (53, 1), (491, 1), (5477, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p491 (.cons p5477 .nil))))) (by decide +kernel)
private theorem p5519 : Nat.Prime 5519 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p6059863 : Nat.Prime 6059863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (61, 1), (5519, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p5519 .nil)))) (by decide +kernel)
private theorem p1781599723 : Nat.Prime 1781599723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (6059863, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6059863 .nil)))) (by decide +kernel)
private theorem p7126398893 : Nat.Prime 7126398893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1781599723, 1)]) (.cons p2 (.cons p1781599723 .nil)) (by decide +kernel)
private theorem row21103 : Covered 21103 21104 :=
  one (certified_pair (j:=21103) (d:=171) p7126398551 p7126398893 (by decide +kernel))
private theorem p99191 : Nat.Prime 99191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p109 .nil))))) (by decide +kernel)
private theorem p7127071733 : Nat.Prime 7127071733 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (23, 1), (71, 1), (99191, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p71 (.cons p99191 .nil))))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p9839 : Nat.Prime 9839 :=
  certified_prime (a:=7) (f:=[(2, 1), (4919, 1)]) (.cons p2 (.cons p4919 .nil)) (by decide +kernel)
private theorem p7127076431 : Nat.Prime 7127076431 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (17, 1), (4261, 1), (9839, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p4261 (.cons p9839 .nil))))) (by decide +kernel)
private theorem row21104 : Covered 21104 21105 :=
  one (certified_pair (j:=21104) (d:=2349) p7127071733 p7127076431 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p7127749201 : Nat.Prime 7127749201 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (13, 1), (73, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p73 (.cons p569 .nil))))))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p7127749747 : Nat.Prime 7127749747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (13, 2), (29, 1), (43, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p43 (.cons p1879 .nil)))))) (by decide +kernel)
private theorem row21105 : Covered 21105 21106 :=
  one (certified_pair (j:=21105) (d:=273) p7127749201 p7127749747 (by decide +kernel))
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p42209 : Nat.Prime 42209 :=
  certified_prime (a:=3) (f:=[(2, 5), (1319, 1)]) (.cons p2 (.cons p1319 .nil)) (by decide +kernel)
private theorem p42221 : Nat.Prime 42221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2111, 1)]) (.cons p2 (.cons p5 (.cons p2111 .nil))) (by decide +kernel)
private theorem p7128424757 : Nat.Prime 7128424757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (42209, 1), (42221, 1)]) (.cons p2 (.cons p42209 (.cons p42221 .nil))) (by decide +kernel)
private theorem p98429 : Nat.Prime 98429 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (2237, 1)]) (.cons p2 (.cons p11 (.cons p2237 .nil))) (by decide +kernel)
private theorem p7128425039 : Nat.Prime 7128425039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 2), (739, 1), (98429, 1)]) (.cons p2 (.cons p7 (.cons p739 (.cons p98429 .nil)))) (by decide +kernel)
private theorem row21106 : Covered 21106 21107 :=
  one (certified_pair (j:=21106) (d:=141) p7128424757 p7128425039 (by decide +kernel))
private theorem p12583 : Nat.Prime 12583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p7129099979 : Nat.Prime 7129099979 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (283, 1), (12583, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p283 (.cons p12583 .nil)))))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p891137591 : Nat.Prime 891137591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (43, 1), (383, 1), (773, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p383 (.cons p773 .nil)))))) (by decide +kernel)
private theorem p7129100729 : Nat.Prime 7129100729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (891137591, 1)]) (.cons p2 (.cons p891137591 .nil)) (by decide +kernel)
private theorem row21107 : Covered 21107 21108 :=
  one (certified_pair (j:=21107) (d:=375) p7129099979 p7129100729 (by decide +kernel))
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p58207 : Nat.Prime 58207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (89, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p109 .nil)))) (by decide +kernel)
private theorem p7129775431 : Nat.Prime 7129775431 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (1361, 1), (58207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1361 (.cons p58207 .nil))))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p6803 : Nat.Prime 6803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p19 (.cons p179 .nil))) (by decide +kernel)
private theorem p489817 : Nat.Prime 489817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (6803, 1)]) (.cons p2 (.cons p3 (.cons p6803 .nil))) (by decide +kernel)
private theorem p7129776253 : Nat.Prime 7129776253 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1213, 1), (489817, 1)]) (.cons p2 (.cons p3 (.cons p1213 (.cons p489817 .nil)))) (by decide +kernel)
private theorem row21108 : Covered 21108 21109 :=
  one (certified_pair (j:=21108) (d:=411) p7129775431 p7129776253 (by decide +kernel))
private theorem p21107 : Nat.Prime 21107 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (173, 1)]) (.cons p2 (.cons p61 (.cons p173 .nil))) (by decide +kernel)
private theorem p38752453 : Nat.Prime 38752453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (17, 1), (21107, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p21107 .nil)))) (by decide +kernel)
private theorem p7130451353 : Nat.Prime 7130451353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (38752453, 1)]) (.cons p2 (.cons p23 (.cons p38752453 .nil))) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p17737 : Nat.Prime 17737 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p739 .nil))) (by decide +kernel)
private theorem p7130451371 : Nat.Prime 7130451371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (5743, 1), (17737, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5743 (.cons p17737 .nil))))) (by decide +kernel)
private theorem row21109 : Covered 21109 21110 :=
  one (certified_pair (j:=21109) (d:=9) p7130451353 p7130451371 (by decide +kernel))
private theorem p337201 : Nat.Prime 337201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p7131126749 : Nat.Prime 7131126749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (311, 1), (337201, 1)]) (.cons p2 (.cons p17 (.cons p311 (.cons p337201 .nil)))) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p36073 : Nat.Prime 36073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p7131127079 : Nat.Prime 7131127079 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (97, 1), (1019, 1), (36073, 1)]) (.cons p2 (.cons p97 (.cons p1019 (.cons p36073 .nil)))) (by decide +kernel)
private theorem row21110 : Covered 21110 21111 :=
  one (certified_pair (j:=21110) (d:=165) p7131126749 p7131127079 (by decide +kernel))
private theorem p10909 : Nat.Prime 10909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p108959 : Nat.Prime 108959 :=
  certified_prime (a:=11) (f:=[(2, 1), (157, 1), (347, 1)]) (.cons p2 (.cons p157 (.cons p347 .nil))) (by decide +kernel)
private theorem p7131802387 : Nat.Prime 7131802387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (10909, 1), (108959, 1)]) (.cons p2 (.cons p3 (.cons p10909 (.cons p108959 .nil)))) (by decide +kernel)
private theorem p53197 : Nat.Prime 53197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p7131802609 : Nat.Prime 7131802609 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 2), (7, 2), (19, 1), (53197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p53197 .nil))))) (by decide +kernel)
private theorem row21111 : Covered 21111 21112 :=
  one (certified_pair (j:=21111) (d:=111) p7131802387 p7131802609 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p47407 : Nat.Prime 47407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7901, 1)]) (.cons p2 (.cons p3 (.cons p7901 .nil))) (by decide +kernel)
private theorem p3566238983 : Nat.Prime 3566238983 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1297, 1), (47407, 1)]) (.cons p2 (.cons p29 (.cons p1297 (.cons p47407 .nil)))) (by decide +kernel)
private theorem p7132477967 : Nat.Prime 7132477967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3566238983, 1)]) (.cons p2 (.cons p3566238983 .nil)) (by decide +kernel)
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p32441 : Nat.Prime 32441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p7132478261 : Nat.Prime 7132478261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (10993, 1), (32441, 1)]) (.cons p2 (.cons p5 (.cons p10993 (.cons p32441 .nil)))) (by decide +kernel)
private theorem row21112 : Covered 21112 21113 :=
  one (certified_pair (j:=21112) (d:=147) p7132477967 p7132478261 (by decide +kernel))
private theorem p16451 : Nat.Prime 16451 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p89164421 : Nat.Prime 89164421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (271, 1), (16451, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p16451 .nil)))) (by decide +kernel)
private theorem p7133153681 : Nat.Prime 7133153681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (89164421, 1)]) (.cons p2 (.cons p5 (.cons p89164421 .nil))) (by decide +kernel)
private theorem p5683 : Nat.Prime 5683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p15307 : Nat.Prime 15307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p2551 .nil))) (by decide +kernel)
private theorem p7133153843 : Nat.Prime 7133153843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (5683, 1), (15307, 1)]) (.cons p2 (.cons p41 (.cons p5683 (.cons p15307 .nil)))) (by decide +kernel)
private theorem row21113 : Covered 21113 21114 :=
  one (certified_pair (j:=21113) (d:=81) p7133153681 p7133153843 (by decide +kernel))
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p657617 : Nat.Prime 657617 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (1787, 1)]) (.cons p2 (.cons p23 (.cons p1787 .nil))) (by decide +kernel)
private theorem p7133829217 : Nat.Prime 7133829217 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (113, 1), (657617, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p657617 .nil)))) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p445141 : Nat.Prime 445141 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (2473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2473 .nil)))) (by decide +kernel)
private theorem p7133829667 : Nat.Prime 7133829667 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (2671, 1), (445141, 1)]) (.cons p2 (.cons p3 (.cons p2671 (.cons p445141 .nil)))) (by decide +kernel)
private theorem row21114 : Covered 21114 21115 :=
  one (certified_pair (j:=21114) (d:=225) p7133829217 p7133829667 (by decide +kernel))
private theorem p20981 : Nat.Prime 20981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1049, 1)]) (.cons p2 (.cons p5 (.cons p1049 .nil))) (by decide +kernel)
private theorem p7134505127 : Nat.Prime 7134505127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (107, 1), (227, 1), (20981, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p227 (.cons p20981 .nil))))) (by decide +kernel)
private theorem p1118261 : Nat.Prime 1118261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p17 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p7134505181 : Nat.Prime 7134505181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (29, 1), (1118261, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p1118261 .nil))))) (by decide +kernel)
private theorem row21115 : Covered 21115 21116 :=
  one (certified_pair (j:=21115) (d:=27) p7134505127 p7134505181 (by decide +kernel))
private theorem p5926229 : Nat.Prime 5926229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (71, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p71 (.cons p271 .nil))))) (by decide +kernel)
private theorem p11852459 : Nat.Prime 11852459 :=
  certified_prime (a:=2) (f:=[(2, 1), (5926229, 1)]) (.cons p2 (.cons p5926229 .nil)) (by decide +kernel)
private theorem p7135180319 : Nat.Prime 7135180319 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (7, 1), (43, 1), (11852459, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p11852459 .nil)))) (by decide +kernel)
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p163997 : Nat.Prime 163997 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (5857, 1)]) (.cons p2 (.cons p7 (.cons p5857 .nil))) (by decide +kernel)
private theorem p7135181477 : Nat.Prime 7135181477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (73, 1), (149, 1), (163997, 1)]) (.cons p2 (.cons p73 (.cons p149 (.cons p163997 .nil)))) (by decide +kernel)
private theorem row21116 : Covered 21116 21117 :=
  one (certified_pair (j:=21116) (d:=579) p7135180319 p7135181477 (by decide +kernel))
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p13363027 : Nat.Prime 13363027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (61, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p61 (.cons p1259 .nil))))) (by decide +kernel)
private theorem p7135856419 : Nat.Prime 7135856419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (13363027, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p13363027 .nil)))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p4337 : Nat.Prime 4337 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1)]) (.cons p2 (.cons p271 .nil)) (by decide +kernel)
private theorem p7135856929 : Nat.Prime 7135856929 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 2), (29, 1), (197, 1), (4337, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p197 (.cons p4337 .nil))))) (by decide +kernel)
private theorem row21117 : Covered 21117 21118 :=
  one (certified_pair (j:=21117) (d:=255) p7135856419 p7135856929 (by decide +kernel))
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p7136532383 : Nat.Prime 7136532383 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (31, 1), (439, 1), (5351, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p439 (.cons p5351 .nil))))) (by decide +kernel)
private theorem p14723 : Nat.Prime 14723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (433, 1)]) (.cons p2 (.cons p17 (.cons p433 .nil))) (by decide +kernel)
private theorem p356826629 : Nat.Prime 356826629 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (83, 1), (14723, 1)]) (.cons p2 (.cons p73 (.cons p83 (.cons p14723 .nil)))) (by decide +kernel)
private theorem p7136532581 : Nat.Prime 7136532581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (356826629, 1)]) (.cons p2 (.cons p5 (.cons p356826629 .nil))) (by decide +kernel)
private theorem row21118 : Covered 21118 21119 :=
  one (certified_pair (j:=21118) (d:=99) p7136532383 p7136532581 (by decide +kernel))
private theorem p13451 : Nat.Prime 13451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p892151027 : Nat.Prime 892151027 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (2551, 1), (13451, 1)]) (.cons p2 (.cons p13 (.cons p2551 (.cons p13451 .nil)))) (by decide +kernel)
private theorem p7137208217 : Nat.Prime 7137208217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (892151027, 1)]) (.cons p2 (.cons p892151027 .nil)) (by decide +kernel)
private theorem p42257 : Nat.Prime 42257 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (139, 1)]) (.cons p2 (.cons p19 (.cons p139 .nil))) (by decide +kernel)
private theorem p6338551 : Nat.Prime 6338551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (42257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p42257 .nil)))) (by decide +kernel)
private theorem p7137208427 : Nat.Prime 7137208427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (563, 1), (6338551, 1)]) (.cons p2 (.cons p563 (.cons p6338551 .nil))) (by decide +kernel)
private theorem row21119 : Covered 21119 21120 :=
  one (certified_pair (j:=21119) (d:=105) p7137208217 p7137208427 (by decide +kernel))
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p20849 : Nat.Prime 20849 :=
  certified_prime (a:=3) (f:=[(2, 4), (1303, 1)]) (.cons p2 (.cons p1303 .nil)) (by decide +kernel)
private theorem p375283 : Nat.Prime 375283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (20849, 1)]) (.cons p2 (.cons p3 (.cons p20849 .nil))) (by decide +kernel)
private theorem p237929423 : Nat.Prime 237929423 :=
  certified_prime (a:=5) (f:=[(2, 1), (317, 1), (375283, 1)]) (.cons p2 (.cons p317 (.cons p375283 .nil))) (by decide +kernel)
private theorem p7137882691 : Nat.Prime 7137882691 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (237929423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p237929423 .nil)))) (by decide +kernel)
private theorem p4647061 : Nat.Prime 4647061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (2347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2347 .nil))))) (by decide +kernel)
private theorem p7137885697 : Nat.Prime 7137885697 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 9), (3, 1), (4647061, 1)]) (.cons p2 (.cons p3 (.cons p4647061 .nil))) (by decide +kernel)
private theorem row21120 : Covered 21120 21121 :=
  one (certified_pair (j:=21120) (d:=1503) p7137882691 p7137885697 (by decide +kernel))
private theorem p1576537 : Nat.Prime 1576537 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (13, 1), (31, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p163 .nil))))) (by decide +kernel)
private theorem p7138559537 : Nat.Prime 7138559537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (283, 1), (1576537, 1)]) (.cons p2 (.cons p283 (.cons p1576537 .nil))) (by decide +kernel)
private theorem p29611 : Nat.Prime 29611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p5479 : Nat.Prime 5479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p120539 : Nat.Prime 120539 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (5479, 1)]) (.cons p2 (.cons p11 (.cons p5479 .nil))) (by decide +kernel)
private theorem p7138560659 : Nat.Prime 7138560659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29611, 1), (120539, 1)]) (.cons p2 (.cons p29611 (.cons p120539 .nil))) (by decide +kernel)
private theorem row21121 : Covered 21121 21122 :=
  one (certified_pair (j:=21121) (d:=561) p7138559537 p7138560659 (by decide +kernel))
private theorem p48238081 : Nat.Prime 48238081 :=
  certified_prime (a:=14) (f:=[(2, 9), (3, 1), (5, 1), (11, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p571 .nil))))) (by decide +kernel)
private theorem p7139235989 : Nat.Prime 7139235989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (48238081, 1)]) (.cons p2 (.cons p37 (.cons p48238081 .nil))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p20599 : Nat.Prime 20599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3433, 1)]) (.cons p2 (.cons p3 (.cons p3433 .nil))) (by decide +kernel)
private theorem p205991 : Nat.Prime 205991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (20599, 1)]) (.cons p2 (.cons p5 (.cons p20599 .nil))) (by decide +kernel)
private theorem p7139236079 : Nat.Prime 7139236079 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (13, 1), (31, 1), (43, 1), (205991, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p43 (.cons p205991 .nil))))) (by decide +kernel)
private theorem row21122 : Covered 21122 21123 :=
  one (certified_pair (j:=21122) (d:=45) p7139235989 p7139236079 (by decide +kernel))
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p7139911813 : Nat.Prime 7139911813 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (227, 1), (239, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p227 (.cons p239 (.cons p997 .nil)))))) (by decide +kernel)
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p123059 : Nat.Prime 123059 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (4733, 1)]) (.cons p2 (.cons p13 (.cons p4733 .nil))) (by decide +kernel)
private theorem p246119 : Nat.Prime 246119 :=
  certified_prime (a:=11) (f:=[(2, 1), (123059, 1)]) (.cons p2 (.cons p123059 .nil)) (by decide +kernel)
private theorem p7139912191 : Nat.Prime 7139912191 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (967, 1), (246119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p967 (.cons p246119 .nil))))) (by decide +kernel)
private theorem row21123 : Covered 21123 21124 :=
  one (certified_pair (j:=21123) (d:=189) p7139911813 p7139912191 (by decide +kernel))
private theorem p24121 : Nat.Prime 24121 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7140587873 : Nat.Prime 7140587873 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (11, 1), (29, 2), (24121, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p24121 .nil)))) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p10753 : Nat.Prime 10753 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p43013 : Nat.Prime 43013 :=
  certified_prime (a:=2) (f:=[(2, 2), (10753, 1)]) (.cons p2 (.cons p10753 .nil)) (by decide +kernel)
private theorem p7140588131 : Nat.Prime 7140588131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (1277, 1), (43013, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1277 (.cons p43013 .nil))))) (by decide +kernel)
private theorem row21124 : Covered 21124 21125 :=
  one (certified_pair (j:=21124) (d:=129) p7140587873 p7140588131 (by decide +kernel))
private theorem p25237 : Nat.Prime 25237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (701, 1)]) (.cons p2 (.cons p3 (.cons p701 .nil))) (by decide +kernel)
private theorem p3570631709 : Nat.Prime 3570631709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (163, 1), (25237, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p163 (.cons p25237 .nil))))) (by decide +kernel)
private theorem p7141263419 : Nat.Prime 7141263419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3570631709, 1)]) (.cons p2 (.cons p3570631709 .nil)) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p7141264649 : Nat.Prime 7141264649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (199, 1), (773, 1), (829, 1)]) (.cons p2 (.cons p7 (.cons p199 (.cons p773 (.cons p829 .nil))))) (by decide +kernel)
private theorem row21125 : Covered 21125 21126 :=
  one (certified_pair (j:=21125) (d:=615) p7141263419 p7141264649 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p2114251 : Nat.Prime 2114251 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 3), (2819, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2819 .nil)))) (by decide +kernel)
private theorem p7141939879 : Nat.Prime 7141939879 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (563, 1), (2114251, 1)]) (.cons p2 (.cons p3 (.cons p563 (.cons p2114251 .nil)))) (by decide +kernel)
private theorem p7141940317 : Nat.Prime 7141940317 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 3), (7, 2), (29, 1), (173, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p173 (.cons p269 .nil)))))) (by decide +kernel)
private theorem row21126 : Covered 21126 21127 :=
  one (certified_pair (j:=21126) (d:=219) p7141939879 p7141940317 (by decide +kernel))
private theorem p58477 : Nat.Prime 58477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p443 .nil)))) (by decide +kernel)
private theorem p5145977 : Nat.Prime 5145977 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (58477, 1)]) (.cons p2 (.cons p11 (.cons p58477 .nil))) (by decide +kernel)
private theorem p7142616077 : Nat.Prime 7142616077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (347, 1), (5145977, 1)]) (.cons p2 (.cons p347 (.cons p5145977 .nil))) (by decide +kernel)
private theorem p84011 : Nat.Prime 84011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (31, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p271 .nil)))) (by decide +kernel)
private theorem p6552859 : Nat.Prime 6552859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (84011, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p84011 .nil)))) (by decide +kernel)
private theorem p7142616311 : Nat.Prime 7142616311 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (109, 1), (6552859, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p6552859 .nil)))) (by decide +kernel)
private theorem row21127 : Covered 21127 21128 :=
  one (certified_pair (j:=21127) (d:=117) p7142616077 p7142616311 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7143292157 : Nat.Prime 7143292157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (13, 1), (661, 1), (2699, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p661 (.cons p2699 .nil)))))) (by decide +kernel)
private theorem p7457 : Nat.Prime 7457 :=
  certified_prime (a:=3) (f:=[(2, 5), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p134227 : Nat.Prime 134227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7457, 1)]) (.cons p2 (.cons p3 (.cons p7457 .nil))) (by decide +kernel)
private theorem p7143292487 : Nat.Prime 7143292487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (41, 1), (59, 1), (134227, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p59 (.cons p134227 .nil))))) (by decide +kernel)
private theorem row21128 : Covered 21128 21129 :=
  one (certified_pair (j:=21128) (d:=165) p7143292157 p7143292487 (by decide +kernel))
private theorem p115151 : Nat.Prime 115151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p54120971 : Nat.Prime 54120971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (47, 1), (115151, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p115151 .nil)))) (by decide +kernel)
private theorem p7143968173 : Nat.Prime 7143968173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (54120971, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p54120971 .nil)))) (by decide +kernel)
private theorem p11339633 : Nat.Prime 11339633 :=
  certified_prime (a:=3) (f:=[(2, 4), (503, 1), (1409, 1)]) (.cons p2 (.cons p503 (.cons p1409 .nil))) (by decide +kernel)
private theorem p7143968791 : Nat.Prime 7143968791 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11339633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11339633 .nil))))) (by decide +kernel)
private theorem row21129 : Covered 21129 21130 :=
  one (certified_pair (j:=21129) (d:=309) p7143968173 p7143968791 (by decide +kernel))
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p73553 : Nat.Prime 73553 :=
  certified_prime (a:=3) (f:=[(2, 4), (4597, 1)]) (.cons p2 (.cons p4597 .nil)) (by decide +kernel)
private theorem p7144644209 : Nat.Prime 7144644209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (467, 1), (73553, 1)]) (.cons p2 (.cons p13 (.cons p467 (.cons p73553 .nil)))) (by decide +kernel)
private theorem p46309 : Nat.Prime 46309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p227 .nil)))) (by decide +kernel)
private theorem p77141 : Nat.Prime 77141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p7144645139 : Nat.Prime 7144645139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (46309, 1), (77141, 1)]) (.cons p2 (.cons p46309 (.cons p77141 .nil))) (by decide +kernel)
private theorem row21130 : Covered 21130 21131 :=
  one (certified_pair (j:=21130) (d:=465) p7144644209 p7144645139 (by decide +kernel))
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p10313 : Nat.Prime 10313 :=
  certified_prime (a:=3) (f:=[(2, 3), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p7145320799 : Nat.Prime 7145320799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 2), (409, 1), (10313, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p409 (.cons p10313 .nil))))) (by decide +kernel)
private theorem p114847 : Nat.Prime 114847 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19141, 1)]) (.cons p2 (.cons p3 (.cons p19141 .nil))) (by decide +kernel)
private theorem p162393659 : Nat.Prime 162393659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (101, 1), (114847, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p114847 .nil)))) (by decide +kernel)
private theorem p7145320997 : Nat.Prime 7145320997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (162393659, 1)]) (.cons p2 (.cons p11 (.cons p162393659 .nil))) (by decide +kernel)
private theorem row21131 : Covered 21131 21132 :=
  one (certified_pair (j:=21131) (d:=99) p7145320799 p7145320997 (by decide +kernel))
private theorem p7039 : Nat.Prime 7039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2534041 : Nat.Prime 2534041 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (7039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7039 .nil)))) (by decide +kernel)
private theorem p7145995621 : Nat.Prime 7145995621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (2534041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p2534041 .nil))))) (by decide +kernel)
private theorem p773879 : Nat.Prime 773879 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (167, 1), (331, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p331 .nil)))) (by decide +kernel)
private theorem p7145998687 : Nat.Prime 7145998687 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (19, 1), (773879, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p773879 .nil)))) (by decide +kernel)
private theorem row21132 : Covered 21132 21133 :=
  one (certified_pair (j:=21132) (d:=1533) p7145995621 p7145998687 (by decide +kernel))
private theorem p206051 : Nat.Prime 206051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (13, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p317 .nil)))) (by decide +kernel)
private theorem p3573336443 : Nat.Prime 3573336443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (29, 1), (206051, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p29 (.cons p206051 .nil))))) (by decide +kernel)
private theorem p7146672887 : Nat.Prime 7146672887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3573336443, 1)]) (.cons p2 (.cons p3573336443 .nil)) (by decide +kernel)
private theorem p45497 : Nat.Prime 45497 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p1364911 : Nat.Prime 1364911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (45497, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p45497 .nil)))) (by decide +kernel)
private theorem p7146673997 : Nat.Prime 7146673997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (17, 1), (1364911, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p1364911 .nil))))) (by decide +kernel)
private theorem row21133 : Covered 21133 21134 :=
  one (certified_pair (j:=21133) (d:=555) p7146672887 p7146673997 (by decide +kernel))
private theorem p2872729 : Nat.Prime 2872729 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (17, 1), (2347, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2347 .nil)))) (by decide +kernel)
private theorem p7147349753 : Nat.Prime 7147349753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (311, 1), (2872729, 1)]) (.cons p2 (.cons p311 (.cons p2872729 .nil))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p74857 : Nat.Prime 74857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3119, 1)]) (.cons p2 (.cons p3 (.cons p3119 .nil))) (by decide +kernel)
private theorem p2095997 : Nat.Prime 2095997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (74857, 1)]) (.cons p2 (.cons p7 (.cons p74857 .nil))) (by decide +kernel)
private theorem p7147349771 : Nat.Prime 7147349771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (31, 1), (2095997, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p2095997 .nil))))) (by decide +kernel)
private theorem row21134 : Covered 21134 21135 :=
  one (certified_pair (j:=21134) (d:=9) p7147349753 p7147349771 (by decide +kernel))
private theorem p456451 : Nat.Prime 456451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p179 .nil))))) (by decide +kernel)
private theorem p2738707 : Nat.Prime 2738707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (456451, 1)]) (.cons p2 (.cons p3 (.cons p456451 .nil))) (by decide +kernel)
private theorem p7148025271 : Nat.Prime 7148025271 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (29, 1), (2738707, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p2738707 .nil))))) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p7148026957 : Nat.Prime 7148026957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (71, 1), (571, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p571 (.cons p2099 .nil)))))) (by decide +kernel)
private theorem row21135 : Covered 21135 21136 :=
  one (certified_pair (j:=21135) (d:=843) p7148025271 p7148026957 (by decide +kernel))
private theorem p54647 : Nat.Prime 54647 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (307, 1)]) (.cons p2 (.cons p89 (.cons p307 .nil))) (by decide +kernel)
private theorem p127655393 : Nat.Prime 127655393 :=
  certified_prime (a:=3) (f:=[(2, 5), (73, 1), (54647, 1)]) (.cons p2 (.cons p73 (.cons p54647 .nil))) (by decide +kernel)
private theorem p7148702009 : Nat.Prime 7148702009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (127655393, 1)]) (.cons p2 (.cons p7 (.cons p127655393 .nil))) (by decide +kernel)
private theorem p24439 : Nat.Prime 24439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4073, 1)]) (.cons p2 (.cons p3 (.cons p4073 .nil))) (by decide +kernel)
private theorem p3225949 : Nat.Prime 3225949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (24439, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p24439 .nil)))) (by decide +kernel)
private theorem p3574351493 : Nat.Prime 3574351493 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1), (3225949, 1)]) (.cons p2 (.cons p277 (.cons p3225949 .nil))) (by decide +kernel)
private theorem p7148702987 : Nat.Prime 7148702987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3574351493, 1)]) (.cons p2 (.cons p3574351493 .nil)) (by decide +kernel)
private theorem row21136 : Covered 21136 21137 :=
  one (certified_pair (j:=21136) (d:=489) p7148702009 p7148702987 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p7771063 : Nat.Prime 7771063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (67, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p1487 .nil))))) (by decide +kernel)
private theorem p357468899 : Nat.Prime 357468899 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (7771063, 1)]) (.cons p2 (.cons p23 (.cons p7771063 .nil))) (by decide +kernel)
private theorem p7149377981 : Nat.Prime 7149377981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (357468899, 1)]) (.cons p2 (.cons p5 (.cons p357468899 .nil))) (by decide +kernel)
private theorem p27011 : Nat.Prime 27011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p73 .nil)))) (by decide +kernel)
private theorem p22203043 : Nat.Prime 22203043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (137, 1), (27011, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p27011 .nil)))) (by decide +kernel)
private theorem p7149379847 : Nat.Prime 7149379847 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (7, 1), (23, 1), (22203043, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p22203043 .nil)))) (by decide +kernel)
private theorem row21137 : Covered 21137 21138 :=
  one (certified_pair (j:=21137) (d:=933) p7149377981 p7149379847 (by decide +kernel))
private theorem p52543 : Nat.Prime 52543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p2101721 : Nat.Prime 2101721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (52543, 1)]) (.cons p2 (.cons p5 (.cons p52543 .nil))) (by decide +kernel)
private theorem p7150054843 : Nat.Prime 7150054843 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (7, 1), (2101721, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2101721 .nil)))) (by decide +kernel)
private theorem p5416709 : Nat.Prime 5416709 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (307, 1), (401, 1)]) (.cons p2 (.cons p11 (.cons p307 (.cons p401 .nil)))) (by decide +kernel)
private theorem p7150055881 : Nat.Prime 7150055881 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (5416709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p5416709 .nil))))) (by decide +kernel)
private theorem row21138 : Covered 21138 21139 :=
  one (certified_pair (j:=21138) (d:=519) p7150054843 p7150055881 (by decide +kernel))
private theorem p8167 : Nat.Prime 8167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p11646143 : Nat.Prime 11646143 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (31, 1), (8167, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p8167 .nil)))) (by decide +kernel)
private theorem p7150731803 : Nat.Prime 7150731803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (307, 1), (11646143, 1)]) (.cons p2 (.cons p307 (.cons p11646143 .nil))) (by decide +kernel)
private theorem p178768297 : Nat.Prime 178768297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 6), (7, 1), (29, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p151 .nil))))) (by decide +kernel)
private theorem p7150731881 : Nat.Prime 7150731881 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (178768297, 1)]) (.cons p2 (.cons p5 (.cons p178768297 .nil))) (by decide +kernel)
private theorem row21139 : Covered 21139 21140 :=
  one (certified_pair (j:=21139) (d:=39) p7150731803 p7150731881 (by decide +kernel))
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p7789 : Nat.Prime 7789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p7151408039 : Nat.Prime 7151408039 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 1), (103, 1), (4457, 1), (7789, 1)]) (.cons p2 (.cons p103 (.cons p4457 (.cons p7789 .nil)))) (by decide +kernel)
private theorem p4967 : Nat.Prime 4967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p13 (.cons p191 .nil))) (by decide +kernel)
private theorem p29803 : Nat.Prime 29803 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (4967, 1)]) (.cons p2 (.cons p3 (.cons p4967 .nil))) (by decide +kernel)
private theorem p7151408669 : Nat.Prime 7151408669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (239, 1), (251, 1), (29803, 1)]) (.cons p2 (.cons p239 (.cons p251 (.cons p29803 .nil)))) (by decide +kernel)
private theorem row21140 : Covered 21140 21141 :=
  one (certified_pair (j:=21140) (d:=315) p7151408039 p7151408669 (by decide +kernel))
private theorem p30703 : Nat.Prime 30703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p43 .nil))))) (by decide +kernel)
private theorem p1412339 : Nat.Prime 1412339 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (30703, 1)]) (.cons p2 (.cons p23 (.cons p30703 .nil))) (by decide +kernel)
private theorem p7152084697 : Nat.Prime 7152084697 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (211, 1), (1412339, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p1412339 .nil)))) (by decide +kernel)
private theorem p397338061 : Nat.Prime 397338061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 3), (43, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p449 .nil)))))) (by decide +kernel)
private theorem p7152085099 : Nat.Prime 7152085099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (397338061, 1)]) (.cons p2 (.cons p3 (.cons p397338061 .nil))) (by decide +kernel)
private theorem row21141 : Covered 21141 21142 :=
  one (certified_pair (j:=21141) (d:=201) p7152084697 p7152085099 (by decide +kernel))
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p16691 : Nat.Prime 16691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1669, 1)]) (.cons p2 (.cons p5 (.cons p1669 .nil))) (by decide +kernel)
private theorem p7152761141 : Nat.Prime 7152761141 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (3061, 1), (16691, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3061 (.cons p16691 .nil))))) (by decide +kernel)
private theorem p72103 : Nat.Prime 72103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p197 .nil)))) (by decide +kernel)
private theorem p7152761807 : Nat.Prime 7152761807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (193, 1), (257, 1), (72103, 1)]) (.cons p2 (.cons p193 (.cons p257 (.cons p72103 .nil)))) (by decide +kernel)
private theorem row21142 : Covered 21142 21143 :=
  one (certified_pair (j:=21142) (d:=333) p7152761141 p7152761807 (by decide +kernel))
private theorem p43093 : Nat.Prime 43093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7153438001 : Nat.Prime 7153438001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 3), (83, 1), (43093, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p43093 .nil)))) (by decide +kernel)
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p81569 : Nat.Prime 81569 :=
  certified_prime (a:=3) (f:=[(2, 5), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p7153438163 : Nat.Prime 7153438163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (3373, 1), (81569, 1)]) (.cons p2 (.cons p13 (.cons p3373 (.cons p81569 .nil)))) (by decide +kernel)
private theorem row21143 : Covered 21143 21144 :=
  one (certified_pair (j:=21143) (d:=81) p7153438001 p7153438163 (by decide +kernel))
private theorem p480013 : Nat.Prime 480013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p181 .nil))))) (by decide +kernel)
private theorem p22080599 : Nat.Prime 22080599 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (480013, 1)]) (.cons p2 (.cons p23 (.cons p480013 .nil))) (by decide +kernel)
private theorem p1192352347 : Nat.Prime 1192352347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (22080599, 1)]) (.cons p2 (.cons p3 (.cons p22080599 .nil))) (by decide +kernel)
private theorem p7154114083 : Nat.Prime 7154114083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1192352347, 1)]) (.cons p2 (.cons p3 (.cons p1192352347 .nil))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10091 : Nat.Prime 10091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p1009 .nil))) (by decide +kernel)
private theorem p7154115361 : Nat.Prime 7154115361 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (211, 1), (10091, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p211 (.cons p10091 .nil)))))) (by decide +kernel)
private theorem row21144 : Covered 21144 21145 :=
  one (certified_pair (j:=21144) (d:=639) p7154114083 p7154115361 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p7154791271 : Nat.Prime 7154791271 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (229, 1), (439, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p229 (.cons p439 (.cons p647 .nil)))))) (by decide +kernel)
private theorem p27617 : Nat.Prime 27617 :=
  certified_prime (a:=3) (f:=[(2, 5), (863, 1)]) (.cons p2 (.cons p863 .nil)) (by decide +kernel)
private theorem p77769473 : Nat.Prime 77769473 :=
  certified_prime (a:=3) (f:=[(2, 8), (11, 1), (27617, 1)]) (.cons p2 (.cons p11 (.cons p27617 .nil))) (by decide +kernel)
private theorem p7154791517 : Nat.Prime 7154791517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (77769473, 1)]) (.cons p2 (.cons p23 (.cons p77769473 .nil))) (by decide +kernel)
private theorem row21145 : Covered 21145 21146 :=
  one (certified_pair (j:=21145) (d:=123) p7154791271 p7154791517 (by decide +kernel))
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p1740143 : Nat.Prime 1740143 :=
  certified_prime (a:=5) (f:=[(2, 1), (733, 1), (1187, 1)]) (.cons p2 (.cons p733 (.cons p1187 .nil))) (by decide +kernel)
private theorem p7155468017 : Nat.Prime 7155468017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (257, 1), (1740143, 1)]) (.cons p2 (.cons p257 (.cons p1740143 .nil))) (by decide +kernel)
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p123370141 : Nat.Prime 123370141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (907, 1), (2267, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p907 (.cons p2267 .nil))))) (by decide +kernel)
private theorem p7155468179 : Nat.Prime 7155468179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (123370141, 1)]) (.cons p2 (.cons p29 (.cons p123370141 .nil))) (by decide +kernel)
private theorem row21146 : Covered 21146 21147 :=
  one (certified_pair (j:=21146) (d:=81) p7155468017 p7155468179 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p14198699 : Nat.Prime 14198699 :=
  certified_prime (a:=2) (f:=[(2, 1), (1571, 1), (4519, 1)]) (.cons p2 (.cons p1571 (.cons p4519 .nil))) (by decide +kernel)
private theorem p28397399 : Nat.Prime 28397399 :=
  certified_prime (a:=7) (f:=[(2, 1), (14198699, 1)]) (.cons p2 (.cons p14198699 .nil)) (by decide +kernel)
private theorem p7156144549 : Nat.Prime 7156144549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (28397399, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p28397399 .nil)))) (by decide +kernel)
private theorem p98269 : Nat.Prime 98269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p431 .nil)))) (by decide +kernel)
private theorem p7156145119 : Nat.Prime 7156145119 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (53, 1), (229, 1), (98269, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p229 (.cons p98269 .nil))))) (by decide +kernel)
private theorem row21147 : Covered 21147 21148 :=
  one (certified_pair (j:=21147) (d:=285) p7156144549 p7156145119 (by decide +kernel))
private theorem p376081 : Nat.Prime 376081 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1567 .nil)))) (by decide +kernel)
private theorem p7156821431 : Nat.Prime 7156821431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (173, 1), (376081, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p173 (.cons p376081 .nil))))) (by decide +kernel)
private theorem p12301 : Nat.Prime 12301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4575973 : Nat.Prime 4575973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (12301, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p12301 .nil)))) (by decide +kernel)
private theorem p7156821773 : Nat.Prime 7156821773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (23, 1), (4575973, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p4575973 .nil)))) (by decide +kernel)
private theorem row21148 : Covered 21148 21149 :=
  one (certified_pair (j:=21148) (d:=171) p7156821431 p7156821773 (by decide +kernel))
private theorem p4801 : Nat.Prime 4801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p518509 : Nat.Prime 518509 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (4801, 1)]) (.cons p2 (.cons p3 (.cons p4801 .nil))) (by decide +kernel)
private theorem p7157498237 : Nat.Prime 7157498237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (29, 1), (518509, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p29 (.cons p518509 .nil))))) (by decide +kernel)
private theorem p113539 : Nat.Prime 113539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (127, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p149 .nil)))) (by decide +kernel)
private theorem p1789374641 : Nat.Prime 1789374641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (197, 1), (113539, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p113539 .nil)))) (by decide +kernel)
private theorem p3578749283 : Nat.Prime 3578749283 :=
  certified_prime (a:=2) (f:=[(2, 1), (1789374641, 1)]) (.cons p2 (.cons p1789374641 .nil)) (by decide +kernel)
private theorem p7157498567 : Nat.Prime 7157498567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3578749283, 1)]) (.cons p2 (.cons p3578749283 .nil)) (by decide +kernel)
private theorem row21149 : Covered 21149 21150 :=
  one (certified_pair (j:=21149) (d:=165) p7157498237 p7157498567 (by decide +kernel))
private theorem p28729 : Nat.Prime 28729 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 3), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7158175099 : Nat.Prime 7158175099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (131, 1), (317, 1), (28729, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p317 (.cons p28729 .nil))))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p682511 : Nat.Prime 682511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (131, 1), (521, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p521 .nil)))) (by decide +kernel)
private theorem p7158175369 : Nat.Prime 7158175369 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (19, 1), (23, 1), (682511, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p682511 .nil))))) (by decide +kernel)
private theorem row21150 : Covered 21150 21151 :=
  one (certified_pair (j:=21150) (d:=135) p7158175099 p7158175369 (by decide +kernel))
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p196499 : Nat.Prime 196499 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (5171, 1)]) (.cons p2 (.cons p19 (.cons p5171 .nil))) (by decide +kernel)
private theorem p27116863 : Nat.Prime 27116863 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (196499, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p196499 .nil)))) (by decide +kernel)
private theorem p1789712959 : Nat.Prime 1789712959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (27116863, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p27116863 .nil)))) (by decide +kernel)
private theorem p7158851837 : Nat.Prime 7158851837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1789712959, 1)]) (.cons p2 (.cons p1789712959 .nil)) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p7158852359 : Nat.Prime 7158852359 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (53, 1), (2663, 1), (3623, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p2663 (.cons p3623 .nil))))) (by decide +kernel)
private theorem row21151 : Covered 21151 21152 :=
  one (certified_pair (j:=21151) (d:=261) p7158851837 p7158852359 (by decide +kernel))
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p21647 : Nat.Prime 21647 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (137, 1)]) (.cons p2 (.cons p79 (.cons p137 .nil))) (by decide +kernel)
private theorem p7159528781 : Nat.Prime 7159528781 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (23, 1), (719, 1), (21647, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p719 (.cons p21647 .nil))))) (by decide +kernel)
private theorem p44281 : Nat.Prime 44281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3579764603 : Nat.Prime 3579764603 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (487, 1), (44281, 1)]) (.cons p2 (.cons p83 (.cons p487 (.cons p44281 .nil)))) (by decide +kernel)
private theorem p7159529207 : Nat.Prime 7159529207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3579764603, 1)]) (.cons p2 (.cons p3579764603 .nil)) (by decide +kernel)
private theorem row21152 : Covered 21152 21153 :=
  one (certified_pair (j:=21152) (d:=213) p7159528781 p7159529207 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p15271 : Nat.Prime 15271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p509 .nil)))) (by decide +kernel)
private theorem p29106527 : Nat.Prime 29106527 :=
  certified_prime (a:=5) (f:=[(2, 1), (953, 1), (15271, 1)]) (.cons p2 (.cons p953 (.cons p15271 .nil))) (by decide +kernel)
private theorem p7160205643 : Nat.Prime 7160205643 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (29106527, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p29106527 .nil)))) (by decide +kernel)
private theorem p7160206201 : Nat.Prime 7160206201 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (17, 3), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p347 .nil)))))) (by decide +kernel)
private theorem row21153 : Covered 21153 21154 :=
  one (certified_pair (j:=21153) (d:=279) p7160205643 p7160206201 (by decide +kernel))
private theorem p11369 : Nat.Prime 11369 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p22739 : Nat.Prime 22739 :=
  certified_prime (a:=2) (f:=[(2, 1), (11369, 1)]) (.cons p2 (.cons p11369 .nil)) (by decide +kernel)
private theorem p955039 : Nat.Prime 955039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (22739, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p22739 .nil)))) (by decide +kernel)
private theorem p7160882423 : Nat.Prime 7160882423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (163, 1), (955039, 1)]) (.cons p2 (.cons p23 (.cons p163 (.cons p955039 .nil)))) (by decide +kernel)
private theorem p585997 : Nat.Prime 585997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p7160883341 : Nat.Prime 7160883341 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (47, 1), (585997, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p47 (.cons p585997 .nil))))) (by decide +kernel)
private theorem row21154 : Covered 21154 21155 :=
  one (certified_pair (j:=21154) (d:=459) p7160882423 p7160883341 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p716155987 : Nat.Prime 716155987 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (29, 1), (31, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p29 (.cons p31 (.cons p1459 .nil))))))) (by decide +kernel)
private theorem p7161559871 : Nat.Prime 7161559871 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (716155987, 1)]) (.cons p2 (.cons p5 (.cons p716155987 .nil))) (by decide +kernel)
private theorem p7161559877 : Nat.Prime 7161559877 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (17, 2), (19, 2), (131, 2)]) (.cons p2 (.cons p17 (.cons p19 (.cons p131 .nil)))) (by decide +kernel)
private theorem row21155 : Covered 21155 21156 :=
  one (certified_pair (j:=21155) (d:=3) p7161559871 p7161559877 (by decide +kernel))
private theorem p276833 : Nat.Prime 276833 :=
  certified_prime (a:=3) (f:=[(2, 5), (41, 1), (211, 1)]) (.cons p2 (.cons p41 (.cons p211 .nil))) (by decide +kernel)
private theorem p553667 : Nat.Prime 553667 :=
  certified_prime (a:=2) (f:=[(2, 1), (276833, 1)]) (.cons p2 (.cons p276833 .nil)) (by decide +kernel)
private theorem p7162236313 : Nat.Prime 7162236313 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (11, 1), (553667, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p553667 .nil))))) (by decide +kernel)
private theorem p11689 : Nat.Prime 11689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p487 .nil))) (by decide +kernel)
private theorem p46757 : Nat.Prime 46757 :=
  certified_prime (a:=2) (f:=[(2, 2), (11689, 1)]) (.cons p2 (.cons p11689 .nil)) (by decide +kernel)
private theorem p32262331 : Nat.Prime 32262331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (46757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p46757 .nil))))) (by decide +kernel)
private theorem p7162237483 : Nat.Prime 7162237483 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (32262331, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p32262331 .nil)))) (by decide +kernel)
private theorem row21156 : Covered 21156 21157 :=
  one (certified_pair (j:=21156) (d:=585) p7162236313 p7162237483 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p22961 : Nat.Prime 22961 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p7162913561 : Nat.Prime 7162913561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (709, 1), (22961, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p709 (.cons p22961 .nil))))) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p74161 : Nat.Prime 74161 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p7162914347 : Nat.Prime 7162914347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (6899, 1), (74161, 1)]) (.cons p2 (.cons p7 (.cons p6899 (.cons p74161 .nil)))) (by decide +kernel)
private theorem row21157 : Covered 21157 21158 :=
  one (certified_pair (j:=21157) (d:=393) p7162913561 p7162914347 (by decide +kernel))
private theorem p102337 : Nat.Prime 102337 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p7163590001 : Nat.Prime 7163590001 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 4), (7, 1), (102337, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p102337 .nil)))) (by decide +kernel)
private theorem p37633 : Nat.Prime 37633 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p11897 : Nat.Prime 11897 :=
  certified_prime (a:=3) (f:=[(2, 3), (1487, 1)]) (.cons p2 (.cons p1487 .nil)) (by decide +kernel)
private theorem p95177 : Nat.Prime 95177 :=
  certified_prime (a:=3) (f:=[(2, 3), (11897, 1)]) (.cons p2 (.cons p11897 .nil)) (by decide +kernel)
private theorem p7163592083 : Nat.Prime 7163592083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37633, 1), (95177, 1)]) (.cons p2 (.cons p37633 (.cons p95177 .nil))) (by decide +kernel)
private theorem row21158 : Covered 21158 21159 :=
  one (certified_pair (j:=21158) (d:=1041) p7163590001 p7163592083 (by decide +kernel))
private theorem p284161 : Nat.Prime 284161 :=
  certified_prime (a:=13) (f:=[(2, 9), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p7164267133 : Nat.Prime 7164267133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (191, 1), (284161, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p191 (.cons p284161 .nil))))) (by decide +kernel)
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p7164269191 : Nat.Prime 7164269191 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (1483, 1), (4129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1483 (.cons p4129 .nil)))))) (by decide +kernel)
private theorem row21159 : Covered 21159 21160 :=
  one (certified_pair (j:=21159) (d:=1029) p7164267133 p7164269191 (by decide +kernel))
private theorem p124529 : Nat.Prime 124529 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (181, 1)]) (.cons p2 (.cons p43 (.cons p181 .nil))) (by decide +kernel)
private theorem p249059 : Nat.Prime 249059 :=
  certified_prime (a:=2) (f:=[(2, 1), (124529, 1)]) (.cons p2 (.cons p124529 .nil)) (by decide +kernel)
private theorem p498119 : Nat.Prime 498119 :=
  certified_prime (a:=13) (f:=[(2, 1), (249059, 1)]) (.cons p2 (.cons p249059 .nil)) (by decide +kernel)
private theorem p7164943697 : Nat.Prime 7164943697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (29, 1), (31, 1), (498119, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p498119 .nil)))) (by decide +kernel)
private theorem p333719 : Nat.Prime 333719 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (11, 2), (197, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p197 .nil)))) (by decide +kernel)
private theorem p7164946931 : Nat.Prime 7164946931 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (113, 1), (333719, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p113 (.cons p333719 .nil))))) (by decide +kernel)
private theorem row21160 : Covered 21160 21161 :=
  one (certified_pair (j:=21160) (d:=1617) p7164943697 p7164946931 (by decide +kernel))
private theorem p8423 : Nat.Prime 8423 :=
  certified_prime (a:=5) (f:=[(2, 1), (4211, 1)]) (.cons p2 (.cons p4211 .nil)) (by decide +kernel)
private theorem p50539 : Nat.Prime 50539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (8423, 1)]) (.cons p2 (.cons p3 (.cons p8423 .nil))) (by decide +kernel)
private theorem p7165621577 : Nat.Prime 7165621577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (37, 1), (479, 1), (50539, 1)]) (.cons p2 (.cons p37 (.cons p479 (.cons p50539 .nil)))) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7165623419 : Nat.Prime 7165623419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (557, 1), (1997, 1), (3221, 1)]) (.cons p2 (.cons p557 (.cons p1997 (.cons p3221 .nil)))) (by decide +kernel)
private theorem row21161 : Covered 21161 21162 :=
  one (certified_pair (j:=21161) (d:=921) p7165621577 p7165623419 (by decide +kernel))
private theorem p7166299687 : Nat.Prime 7166299687 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 3), (13, 1), (277, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p277 (.cons p967 .nil)))))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p119438329 : Nat.Prime 119438329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (83, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 (.cons p3527 .nil))))) (by decide +kernel)
private theorem p7166299741 : Nat.Prime 7166299741 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (119438329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p119438329 .nil)))) (by decide +kernel)
private theorem row21162 : Covered 21162 21163 :=
  one (certified_pair (j:=21162) (d:=27) p7166299687 p7166299741 (by decide +kernel))
private theorem p19727 : Nat.Prime 19727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1409, 1)]) (.cons p2 (.cons p7 (.cons p1409 .nil))) (by decide +kernel)
private theorem p7166976917 : Nat.Prime 7166976917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (359, 1), (19727, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p359 (.cons p19727 .nil))))) (by decide +kernel)
private theorem p196291 : Nat.Prime 196291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p727 .nil)))) (by decide +kernel)
private theorem p511926929 : Nat.Prime 511926929 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1), (196291, 1)]) (.cons p2 (.cons p163 (.cons p196291 .nil))) (by decide +kernel)
private theorem p7166977007 : Nat.Prime 7166977007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (511926929, 1)]) (.cons p2 (.cons p7 (.cons p511926929 .nil))) (by decide +kernel)
private theorem row21163 : Covered 21163 21164 :=
  one (certified_pair (j:=21163) (d:=45) p7166976917 p7166977007 (by decide +kernel))
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p79939 : Nat.Prime 79939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4441, 1)]) (.cons p2 (.cons p3 (.cons p4441 .nil))) (by decide +kernel)
private theorem p1918537 : Nat.Prime 1918537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (79939, 1)]) (.cons p2 (.cons p3 (.cons p79939 .nil))) (by decide +kernel)
private theorem p7167654233 : Nat.Prime 7167654233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (467, 1), (1918537, 1)]) (.cons p2 (.cons p467 (.cons p1918537 .nil))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p30631 : Nat.Prime 30631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p28670617 : Nat.Prime 28670617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (30631, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p30631 .nil)))) (by decide +kernel)
private theorem p7167654251 : Nat.Prime 7167654251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (28670617, 1)]) (.cons p2 (.cons p5 (.cons p28670617 .nil))) (by decide +kernel)
private theorem row21164 : Covered 21164 21165 :=
  one (certified_pair (j:=21164) (d:=9) p7167654233 p7167654251 (by decide +kernel))
private theorem p7057 : Nat.Prime 7057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p298680469 : Nat.Prime 298680469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3527, 1), (7057, 1)]) (.cons p2 (.cons p3 (.cons p3527 (.cons p7057 .nil)))) (by decide +kernel)
private theorem p7168331257 : Nat.Prime 7168331257 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (298680469, 1)]) (.cons p2 (.cons p3 (.cons p298680469 .nil))) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p20249 : Nat.Prime 20249 :=
  certified_prime (a:=3) (f:=[(2, 3), (2531, 1)]) (.cons p2 (.cons p2531 .nil)) (by decide +kernel)
private theorem p40499 : Nat.Prime 40499 :=
  certified_prime (a:=2) (f:=[(2, 1), (20249, 1)]) (.cons p2 (.cons p20249 .nil)) (by decide +kernel)
private theorem p809981 : Nat.Prime 809981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (40499, 1)]) (.cons p2 (.cons p5 (.cons p40499 .nil))) (by decide +kernel)
private theorem p7168331851 : Nat.Prime 7168331851 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (59, 1), (809981, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p809981 .nil))))) (by decide +kernel)
private theorem row21165 : Covered 21165 21166 :=
  one (certified_pair (j:=21165) (d:=297) p7168331257 p7168331851 (by decide +kernel))
private theorem p325863991 : Nat.Prime 325863991 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (373, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p373 (.cons p571 .nil)))))) (by decide +kernel)
private theorem p7169007803 : Nat.Prime 7169007803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (325863991, 1)]) (.cons p2 (.cons p11 (.cons p325863991 .nil))) (by decide +kernel)
private theorem p9227 : Nat.Prime 9227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (659, 1)]) (.cons p2 (.cons p7 (.cons p659 .nil))) (by decide +kernel)
private theorem p112015781 : Nat.Prime 112015781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (607, 1), (9227, 1)]) (.cons p2 (.cons p5 (.cons p607 (.cons p9227 .nil)))) (by decide +kernel)
private theorem p896126249 : Nat.Prime 896126249 :=
  certified_prime (a:=3) (f:=[(2, 3), (112015781, 1)]) (.cons p2 (.cons p112015781 .nil)) (by decide +kernel)
private theorem p7169009993 : Nat.Prime 7169009993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (896126249, 1)]) (.cons p2 (.cons p896126249 .nil)) (by decide +kernel)
private theorem row21166 : Covered 21166 21167 :=
  one (certified_pair (j:=21166) (d:=1095) p7169007803 p7169009993 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p9643 : Nat.Prime 9643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p1607 .nil))) (by decide +kernel)
private theorem p7169686217 : Nat.Prime 7169686217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (17, 1), (71, 1), (9643, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p71 (.cons p9643 .nil)))))) (by decide +kernel)
private theorem p5473043 : Nat.Prime 5473043 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (113, 1), (397, 1)]) (.cons p2 (.cons p61 (.cons p113 (.cons p397 .nil)))) (by decide +kernel)
private theorem p7169686331 : Nat.Prime 7169686331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (131, 1), (5473043, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p5473043 .nil)))) (by decide +kernel)
private theorem row21167 : Covered 21167 21168 :=
  one (certified_pair (j:=21167) (d:=57) p7169686217 p7169686331 (by decide +kernel))
private theorem p45613 : Nat.Prime 45613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p7170363601 : Nat.Prime 7170363601 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 1), (5, 2), (131, 1), (45613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p45613 .nil))))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p51427 : Nat.Prime 51427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2857, 1)]) (.cons p2 (.cons p3 (.cons p2857 .nil))) (by decide +kernel)
private theorem p1195060627 : Nat.Prime 1195060627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1291, 1), (51427, 1)]) (.cons p2 (.cons p3 (.cons p1291 (.cons p51427 .nil)))) (by decide +kernel)
private theorem p7170363763 : Nat.Prime 7170363763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1195060627, 1)]) (.cons p2 (.cons p3 (.cons p1195060627 .nil))) (by decide +kernel)
private theorem row21168 : Covered 21168 21169 :=
  one (certified_pair (j:=21168) (d:=81) p7170363601 p7170363763 (by decide +kernel))
private theorem p789067 : Nat.Prime 789067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (59, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p743 .nil)))) (by decide +kernel)
private theorem p7171040897 : Nat.Prime 7171040897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (71, 1), (789067, 1)]) (.cons p2 (.cons p71 (.cons p789067 .nil))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p56989 : Nat.Prime 56989 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1583, 1)]) (.cons p2 (.cons p3 (.cons p1583 .nil))) (by decide +kernel)
private theorem p4787077 : Nat.Prime 4787077 :=
  certified_prime (a:=15) (f:=[(2, 2), (3, 1), (7, 1), (56989, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p56989 .nil)))) (by decide +kernel)
private theorem p7171041347 : Nat.Prime 7171041347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (107, 1), (4787077, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p4787077 .nil)))) (by decide +kernel)
private theorem row21169 : Covered 21169 21170 :=
  one (certified_pair (j:=21169) (d:=225) p7171040897 p7171041347 (by decide +kernel))
private theorem p256132801 : Nat.Prime 256132801 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 3), (5, 2), (7, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p7171718429 : Nat.Prime 7171718429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (256132801, 1)]) (.cons p2 (.cons p7 (.cons p256132801 .nil))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p47147 : Nat.Prime 47147 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2143, 1)]) (.cons p2 (.cons p11 (.cons p2143 .nil))) (by decide +kernel)
private theorem p7171718759 : Nat.Prime 7171718759 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (19, 1), (4003, 1), (47147, 1)]) (.cons p2 (.cons p19 (.cons p4003 (.cons p47147 .nil)))) (by decide +kernel)
private theorem row21170 : Covered 21170 21171 :=
  one (certified_pair (j:=21170) (d:=165) p7171718429 p7171718759 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p5387 : Nat.Prime 5387 :=
  certified_prime (a:=2) (f:=[(2, 1), (2693, 1)]) (.cons p2 (.cons p2693 .nil)) (by decide +kernel)
private theorem p721859 : Nat.Prime 721859 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (5387, 1)]) (.cons p2 (.cons p67 (.cons p5387 .nil))) (by decide +kernel)
private theorem p1443719 : Nat.Prime 1443719 :=
  certified_prime (a:=7) (f:=[(2, 1), (721859, 1)]) (.cons p2 (.cons p721859 .nil)) (by decide +kernel)
private theorem p132822149 : Nat.Prime 132822149 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1443719, 1)]) (.cons p2 (.cons p23 (.cons p1443719 .nil))) (by decide +kernel)
private theorem p7172396047 : Nat.Prime 7172396047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (132822149, 1)]) (.cons p2 (.cons p3 (.cons p132822149 .nil))) (by decide +kernel)
private theorem p2112013 : Nat.Prime 2112013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (17, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p7172396149 : Nat.Prime 7172396149 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (283, 1), (2112013, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p2112013 .nil)))) (by decide +kernel)
private theorem row21171 : Covered 21171 21172 :=
  one (certified_pair (j:=21171) (d:=51) p7172396047 p7172396149 (by decide +kernel))
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7173073001 : Nat.Prime 7173073001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 3), (41, 1), (53, 1), (3301, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p53 (.cons p3301 .nil))))) (by decide +kernel)
private theorem p4038893 : Nat.Prime 4038893 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (23, 1), (307, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23 (.cons p307 .nil))))) (by decide +kernel)
private theorem p24233359 : Nat.Prime 24233359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4038893, 1)]) (.cons p2 (.cons p3 (.cons p4038893 .nil))) (by decide +kernel)
private theorem p3586537133 : Nat.Prime 3586537133 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (24233359, 1)]) (.cons p2 (.cons p37 (.cons p24233359 .nil))) (by decide +kernel)
private theorem p7173074267 : Nat.Prime 7173074267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3586537133, 1)]) (.cons p2 (.cons p3586537133 .nil)) (by decide +kernel)
private theorem row21172 : Covered 21172 21173 :=
  one (certified_pair (j:=21172) (d:=633) p7173073001 p7173074267 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p7173750737 : Nat.Prime 7173750737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (131, 1), (1481, 1), (2311, 1)]) (.cons p2 (.cons p131 (.cons p1481 (.cons p2311 .nil)))) (by decide +kernel)
private theorem p10433 : Nat.Prime 10433 :=
  certified_prime (a:=3) (f:=[(2, 6), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p343801 : Nat.Prime 343801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 .nil)))) (by decide +kernel)
private theorem p7173751667 : Nat.Prime 7173751667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (10433, 1), (343801, 1)]) (.cons p2 (.cons p10433 (.cons p343801 .nil))) (by decide +kernel)
private theorem row21173 : Covered 21173 21174 :=
  one (certified_pair (j:=21173) (d:=465) p7173750737 p7173751667 (by decide +kernel))
private theorem p10067 : Nat.Prime 10067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p719 .nil))) (by decide +kernel)
private theorem p1195738127 : Nat.Prime 1195738127 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (5399, 1), (10067, 1)]) (.cons p2 (.cons p11 (.cons p5399 (.cons p10067 .nil)))) (by decide +kernel)
private theorem p7174428763 : Nat.Prime 7174428763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1195738127, 1)]) (.cons p2 (.cons p3 (.cons p1195738127 .nil))) (by decide +kernel)
private theorem p223921 : Nat.Prime 223921 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (5, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 .nil)))) (by decide +kernel)
private theorem p7174428841 : Nat.Prime 7174428841 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (89, 1), (223921, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p223921 .nil))))) (by decide +kernel)
private theorem row21174 : Covered 21174 21175 :=
  one (certified_pair (j:=21174) (d:=39) p7174428763 p7174428841 (by decide +kernel))
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p10709113 : Nat.Prime 10709113 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (239, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p1867 .nil)))) (by decide +kernel)
private theorem p7175105711 : Nat.Prime 7175105711 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (67, 1), (10709113, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p10709113 .nil)))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p7175107157 : Nat.Prime 7175107157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (181, 1), (881, 1), (1607, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p881 (.cons p1607 .nil))))) (by decide +kernel)
private theorem row21175 : Covered 21175 21176 :=
  one (certified_pair (j:=21175) (d:=723) p7175105711 p7175107157 (by decide +kernel))
private theorem p34217 : Nat.Prime 34217 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p7175783939 : Nat.Prime 7175783939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (47, 1), (97, 1), (34217, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p97 (.cons p34217 .nil))))) (by decide +kernel)
private theorem p8089 : Nat.Prime 8089 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p7175784257 : Nat.Prime 7175784257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (83, 1), (167, 1), (8089, 1)]) (.cons p2 (.cons p83 (.cons p167 (.cons p8089 .nil)))) (by decide +kernel)
private theorem row21176 : Covered 21176 21177 :=
  one (certified_pair (j:=21176) (d:=159) p7175783939 p7175784257 (by decide +kernel))
private theorem p2539441 : Nat.Prime 2539441 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (5, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3527 .nil)))) (by decide +kernel)
private theorem p7176460267 : Nat.Prime 7176460267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (157, 1), (2539441, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p2539441 .nil)))) (by decide +kernel)
private theorem p353869 : Nat.Prime 353869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p797 .nil)))) (by decide +kernel)
private theorem p7176463321 : Nat.Prime 7176463321 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (13, 2), (353869, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p353869 .nil))))) (by decide +kernel)
private theorem row21177 : Covered 21177 21178 :=
  one (certified_pair (j:=21177) (d:=1527) p7176460267 p7176463321 (by decide +kernel))
private theorem p11117 : Nat.Prime 11117 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (397, 1)]) (.cons p2 (.cons p7 (.cons p397 .nil))) (by decide +kernel)
private theorem p1667551 : Nat.Prime 1667551 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 2), (11117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11117 .nil)))) (by decide +kernel)
private theorem p3588569753 : Nat.Prime 3588569753 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1), (1667551, 1)]) (.cons p2 (.cons p269 (.cons p1667551 .nil))) (by decide +kernel)
private theorem p7177139507 : Nat.Prime 7177139507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3588569753, 1)]) (.cons p2 (.cons p3588569753 .nil)) (by decide +kernel)
private theorem p64081603 : Nat.Prime 64081603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (17, 1), (89, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p89 (.cons p181 .nil)))))) (by decide +kernel)
private theorem p7177139537 : Nat.Prime 7177139537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (64081603, 1)]) (.cons p2 (.cons p7 (.cons p64081603 .nil))) (by decide +kernel)
private theorem row21178 : Covered 21178 21179 :=
  one (certified_pair (j:=21178) (d:=15) p7177139507 p7177139537 (by decide +kernel))
private theorem p25274003 : Nat.Prime 25274003 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (211, 1), (271, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p211 (.cons p271 .nil))))) (by decide +kernel)
private theorem p7177816853 : Nat.Prime 7177816853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (71, 1), (25274003, 1)]) (.cons p2 (.cons p71 (.cons p25274003 .nil))) (by decide +kernel)
private theorem p10253 : Nat.Prime 10253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (233, 1)]) (.cons p2 (.cons p11 (.cons p233 .nil))) (by decide +kernel)
private theorem p7177817711 : Nat.Prime 7177817711 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (73, 1), (137, 1), (10253, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 (.cons p137 (.cons p10253 .nil)))))) (by decide +kernel)
private theorem row21179 : Covered 21179 21180 :=
  one (certified_pair (j:=21179) (d:=429) p7177816853 p7177817711 (by decide +kernel))
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p418181 : Nat.Prime 418181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p103 .nil))))) (by decide +kernel)
private theorem p7178495047 : Nat.Prime 7178495047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (2861, 1), (418181, 1)]) (.cons p2 (.cons p3 (.cons p2861 (.cons p418181 .nil)))) (by decide +kernel)
private theorem p9391 : Nat.Prime 9391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 .nil)))) (by decide +kernel)
private theorem p488333 : Nat.Prime 488333 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (9391, 1)]) (.cons p2 (.cons p13 (.cons p9391 .nil))) (by decide +kernel)
private theorem p7178495101 : Nat.Prime 7178495101 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (7, 2), (488333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p488333 .nil))))) (by decide +kernel)
private theorem row21180 : Covered 21180 21181 :=
  one (certified_pair (j:=21180) (d:=27) p7178495047 p7178495101 (by decide +kernel))
private theorem p53239 : Nat.Prime 53239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p467 .nil)))) (by decide +kernel)
private theorem p64099757 : Nat.Prime 64099757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (53239, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p53239 .nil)))) (by decide +kernel)
private theorem p512798057 : Nat.Prime 512798057 :=
  certified_prime (a:=3) (f:=[(2, 3), (64099757, 1)]) (.cons p2 (.cons p64099757 .nil)) (by decide +kernel)
private theorem p7179172799 : Nat.Prime 7179172799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (512798057, 1)]) (.cons p2 (.cons p7 (.cons p512798057 .nil))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p344887 : Nat.Prime 344887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p1379549 : Nat.Prime 1379549 :=
  certified_prime (a:=2) (f:=[(2, 2), (344887, 1)]) (.cons p2 (.cons p344887 .nil)) (by decide +kernel)
private theorem p7179172997 : Nat.Prime 7179172997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1301, 1), (1379549, 1)]) (.cons p2 (.cons p1301 (.cons p1379549 .nil))) (by decide +kernel)
private theorem row21181 : Covered 21181 21182 :=
  one (certified_pair (j:=21181) (d:=99) p7179172799 p7179172997 (by decide +kernel))
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1794962647 : Nat.Prime 1794962647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 1), (587, 1), (3331, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p587 (.cons p3331 .nil))))) (by decide +kernel)
private theorem p7179850589 : Nat.Prime 7179850589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1794962647, 1)]) (.cons p2 (.cons p1794962647 .nil)) (by decide +kernel)
private theorem p3348811 : Nat.Prime 3348811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (79, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p157 .nil))))) (by decide +kernel)
private theorem p53580977 : Nat.Prime 53580977 :=
  certified_prime (a:=3) (f:=[(2, 4), (3348811, 1)]) (.cons p2 (.cons p3348811 .nil)) (by decide +kernel)
private theorem p7179850919 : Nat.Prime 7179850919 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (67, 1), (53580977, 1)]) (.cons p2 (.cons p67 (.cons p53580977 .nil))) (by decide +kernel)
private theorem row21182 : Covered 21182 21183 :=
  one (certified_pair (j:=21182) (d:=165) p7179850589 p7179850919 (by decide +kernel))
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p404309 : Nat.Prime 404309 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (1657, 1)]) (.cons p2 (.cons p61 (.cons p1657 .nil))) (by decide +kernel)
private theorem p7180527841 : Nat.Prime 7180527841 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (37, 1), (404309, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p404309 .nil))))) (by decide +kernel)
private theorem p8969 : Nat.Prime 8969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p17939 : Nat.Prime 17939 :=
  certified_prime (a:=2) (f:=[(2, 1), (8969, 1)]) (.cons p2 (.cons p8969 .nil)) (by decide +kernel)
private theorem p143513 : Nat.Prime 143513 :=
  certified_prime (a:=3) (f:=[(2, 3), (17939, 1)]) (.cons p2 (.cons p17939 .nil)) (by decide +kernel)
private theorem p7180529443 : Nat.Prime 7180529443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (269, 1), (143513, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p269 (.cons p143513 .nil))))) (by decide +kernel)
private theorem row21183 : Covered 21183 21184 :=
  one (certified_pair (j:=21183) (d:=801) p7180527841 p7180529443 (by decide +kernel))
private theorem p31277 : Nat.Prime 31277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1117, 1)]) (.cons p2 (.cons p7 (.cons p1117 .nil))) (by decide +kernel)
private theorem p1563851 : Nat.Prime 1563851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (31277, 1)]) (.cons p2 (.cons p5 (.cons p31277 .nil))) (by decide +kernel)
private theorem p3127703 : Nat.Prime 3127703 :=
  certified_prime (a:=5) (f:=[(2, 1), (1563851, 1)]) (.cons p2 (.cons p1563851 .nil)) (by decide +kernel)
private theorem p512943293 : Nat.Prime 512943293 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (3127703, 1)]) (.cons p2 (.cons p41 (.cons p3127703 .nil))) (by decide +kernel)
private theorem p7181206103 : Nat.Prime 7181206103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (512943293, 1)]) (.cons p2 (.cons p7 (.cons p512943293 .nil))) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p13999 : Nat.Prime 13999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p2333 .nil))) (by decide +kernel)
private theorem p7181207021 : Nat.Prime 7181207021 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (1973, 1), (13999, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1973 (.cons p13999 .nil))))) (by decide +kernel)
private theorem row21184 : Covered 21184 21185 :=
  one (certified_pair (j:=21184) (d:=459) p7181206103 p7181207021 (by decide +kernel))
private theorem p54499 : Nat.Prime 54499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p293 .nil)))) (by decide +kernel)
private theorem p1198979 : Nat.Prime 1198979 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (54499, 1)]) (.cons p2 (.cons p11 (.cons p54499 .nil))) (by decide +kernel)
private theorem p7181884211 : Nat.Prime 7181884211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (599, 1), (1198979, 1)]) (.cons p2 (.cons p5 (.cons p599 (.cons p1198979 .nil)))) (by decide +kernel)
private theorem p8599 : Nat.Prime 8599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p1433 .nil))) (by decide +kernel)
private theorem p448867801 : Nat.Prime 448867801 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (29, 1), (8599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p8599 .nil))))) (by decide +kernel)
private theorem p7181884817 : Nat.Prime 7181884817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (448867801, 1)]) (.cons p2 (.cons p448867801 .nil)) (by decide +kernel)
private theorem row21185 : Covered 21185 21186 :=
  one (certified_pair (j:=21185) (d:=303) p7181884211 p7181884817 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p285839 : Nat.Prime 285839 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (1201, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p7182562393 : Nat.Prime 7182562393 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (349, 1), (285839, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p285839 .nil)))) (by decide +kernel)
private theorem p54413353 : Nat.Prime 54413353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (107, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p1009 .nil))))) (by decide +kernel)
private theorem p1197093767 : Nat.Prime 1197093767 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (54413353, 1)]) (.cons p2 (.cons p11 (.cons p54413353 .nil))) (by decide +kernel)
private theorem p7182562603 : Nat.Prime 7182562603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1197093767, 1)]) (.cons p2 (.cons p3 (.cons p1197093767 .nil))) (by decide +kernel)
private theorem row21186 : Covered 21186 21187 :=
  one (certified_pair (j:=21186) (d:=105) p7182562393 p7182562603 (by decide +kernel))
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p133801 : Nat.Prime 133801 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p7183240487 : Nat.Prime 7183240487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (1579, 1), (133801, 1)]) (.cons p2 (.cons p17 (.cons p1579 (.cons p133801 .nil)))) (by decide +kernel)
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p13513 : Nat.Prime 13513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p563 .nil))) (by decide +kernel)
private theorem p7183240541 : Nat.Prime 7183240541 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (3797, 1), (13513, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3797 (.cons p13513 .nil))))) (by decide +kernel)
private theorem row21187 : Covered 21187 21188 :=
  one (certified_pair (j:=21187) (d:=27) p7183240487 p7183240541 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p7183918127 : Nat.Prime 7183918127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (11, 1), (19, 1), (359, 1), (977, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p359 (.cons p977 .nil)))))) (by decide +kernel)
private theorem p4093 : Nat.Prime 4093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p438793 : Nat.Prime 438793 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (47, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p389 .nil)))) (by decide +kernel)
private theorem p7183918997 : Nat.Prime 7183918997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (4093, 1), (438793, 1)]) (.cons p2 (.cons p4093 (.cons p438793 .nil))) (by decide +kernel)
private theorem row21188 : Covered 21188 21189 :=
  one (certified_pair (j:=21188) (d:=435) p7183918127 p7183918997 (by decide +kernel))
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p149679077 : Nat.Prime 149679077 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (137, 1), (3847, 1)]) (.cons p2 (.cons p71 (.cons p137 (.cons p3847 .nil)))) (by decide +kernel)
private theorem p7184595697 : Nat.Prime 7184595697 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (149679077, 1)]) (.cons p2 (.cons p3 (.cons p149679077 .nil))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p3900433 : Nat.Prime 3900433 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (23, 1), (3533, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3533 .nil)))) (by decide +kernel)
private theorem p7184597587 : Nat.Prime 7184597587 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (307, 1), (3900433, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p3900433 .nil)))) (by decide +kernel)
private theorem row21189 : Covered 21189 21190 :=
  one (certified_pair (j:=21189) (d:=945) p7184595697 p7184597587 (by decide +kernel))
private theorem p92857 : Nat.Prime 92857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p73 .nil)))) (by decide +kernel)
private theorem p7185274661 : Nat.Prime 7185274661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (73, 1), (92857, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p73 (.cons p92857 .nil))))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p43573 : Nat.Prime 43573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3631, 1)]) (.cons p2 (.cons p3 (.cons p3631 .nil))) (by decide +kernel)
private theorem p7185274847 : Nat.Prime 7185274847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41, 1), (2011, 1), (43573, 1)]) (.cons p2 (.cons p41 (.cons p2011 (.cons p43573 .nil)))) (by decide +kernel)
private theorem row21190 : Covered 21190 21191 :=
  one (certified_pair (j:=21190) (d:=93) p7185274661 p7185274847 (by decide +kernel))
private theorem p7185952283 : Nat.Prime 7185952283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (277, 1), (313, 1), (1429, 1)]) (.cons p2 (.cons p29 (.cons p277 (.cons p313 (.cons p1429 .nil))))) (by decide +kernel)
private theorem p2069687 : Nat.Prime 2069687 :=
  certified_prime (a:=5) (f:=[(2, 1), (269, 1), (3847, 1)]) (.cons p2 (.cons p269 (.cons p3847 .nil))) (by decide +kernel)
private theorem p28975619 : Nat.Prime 28975619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2069687, 1)]) (.cons p2 (.cons p7 (.cons p2069687 .nil))) (by decide +kernel)
private theorem p7185953513 : Nat.Prime 7185953513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (31, 1), (28975619, 1)]) (.cons p2 (.cons p31 (.cons p28975619 .nil))) (by decide +kernel)
private theorem row21191 : Covered 21191 21192 :=
  one (certified_pair (j:=21191) (d:=615) p7185952283 p7185953513 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p615821 : Nat.Prime 615821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (751, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p751 .nil)))) (by decide +kernel)
private theorem p7186631071 : Nat.Prime 7186631071 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (389, 1), (615821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p389 (.cons p615821 .nil))))) (by decide +kernel)
private theorem p7186631077 : Nat.Prime 7186631077 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (71, 2), (199, 2)]) (.cons p2 (.cons p3 (.cons p71 (.cons p199 .nil)))) (by decide +kernel)
private theorem row21192 : Covered 21192 21193 :=
  one (certified_pair (j:=21192) (d:=3) p7186631071 p7186631077 (by decide +kernel))
private theorem p7187308001 : Nat.Prime 7187308001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 3), (439, 1), (4093, 1)]) (.cons p2 (.cons p5 (.cons p439 (.cons p4093 .nil)))) (by decide +kernel)
private theorem p33547 : Nat.Prime 33547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5591, 1)]) (.cons p2 (.cons p3 (.cons p5591 .nil))) (by decide +kernel)
private theorem p107123 : Nat.Prime 107123 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2819, 1)]) (.cons p2 (.cons p19 (.cons p2819 .nil))) (by decide +kernel)
private theorem p7187310563 : Nat.Prime 7187310563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (33547, 1), (107123, 1)]) (.cons p2 (.cons p33547 (.cons p107123 .nil))) (by decide +kernel)
private theorem row21193 : Covered 21193 21194 :=
  one (certified_pair (j:=21193) (d:=1281) p7187308001 p7187310563 (by decide +kernel))
private theorem p1676303 : Nat.Prime 1676303 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (47, 1), (1049, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p1049 .nil)))) (by decide +kernel)
private theorem p898498409 : Nat.Prime 898498409 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (1676303, 1)]) (.cons p2 (.cons p67 (.cons p1676303 .nil))) (by decide +kernel)
private theorem p7187987273 : Nat.Prime 7187987273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (898498409, 1)]) (.cons p2 (.cons p898498409 .nil)) (by decide +kernel)
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p13229 : Nat.Prime 13229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3307, 1)]) (.cons p2 (.cons p3307 .nil)) (by decide +kernel)
private theorem p26459 : Nat.Prime 26459 :=
  certified_prime (a:=2) (f:=[(2, 1), (13229, 1)]) (.cons p2 (.cons p13229 .nil)) (by decide +kernel)
private theorem p52919 : Nat.Prime 52919 :=
  certified_prime (a:=11) (f:=[(2, 1), (26459, 1)]) (.cons p2 (.cons p26459 .nil)) (by decide +kernel)
private theorem p7187987771 : Nat.Prime 7187987771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 2), (47, 1), (52919, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p47 (.cons p52919 .nil))))) (by decide +kernel)
private theorem row21194 : Covered 21194 21195 :=
  one (certified_pair (j:=21194) (d:=249) p7187987273 p7187987771 (by decide +kernel))
private theorem p7188665767 : Nat.Prime 7188665767 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (211, 1), (617, 1), (9203, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p617 (.cons p9203 .nil))))) (by decide +kernel)
private theorem p14717 : Nat.Prime 14717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (283, 1)]) (.cons p2 (.cons p13 (.cons p283 .nil))) (by decide +kernel)
private theorem p7188665821 : Nat.Prime 7188665821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1163, 1), (14717, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1163 (.cons p14717 .nil)))))) (by decide +kernel)
private theorem row21195 : Covered 21195 21196 :=
  one (certified_pair (j:=21195) (d:=27) p7188665767 p7188665821 (by decide +kernel))
private theorem p99852001 : Nat.Prime 99852001 :=
  certified_prime (a:=26) (f:=[(2, 5), (3, 1), (5, 3), (53, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p157 .nil))))) (by decide +kernel)
private theorem p1797336019 : Nat.Prime 1797336019 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (99852001, 1)]) (.cons p2 (.cons p3 (.cons p99852001 .nil))) (by decide +kernel)
private theorem p7189344077 : Nat.Prime 7189344077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1797336019, 1)]) (.cons p2 (.cons p1797336019 .nil)) (by decide +kernel)
private theorem p9817 : Nat.Prime 9817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p4476553 : Nat.Prime 4476553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (19, 1), (9817, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p9817 .nil)))) (by decide +kernel)
private theorem p7189344119 : Nat.Prime 7189344119 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (73, 1), (4476553, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p4476553 .nil)))) (by decide +kernel)
private theorem row21196 : Covered 21196 21197 :=
  one (certified_pair (j:=21196) (d:=21) p7189344077 p7189344119 (by decide +kernel))
private theorem p785623 : Nat.Prime 785623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (127, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p12569969 : Nat.Prime 12569969 :=
  certified_prime (a:=3) (f:=[(2, 4), (785623, 1)]) (.cons p2 (.cons p785623 .nil)) (by decide +kernel)
private theorem p7190022269 : Nat.Prime 7190022269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (12569969, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p12569969 .nil)))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p36833 : Nat.Prime 36833 :=
  certified_prime (a:=3) (f:=[(2, 5), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p7190022599 : Nat.Prime 7190022599 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (19, 1), (467, 1), (36833, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p467 (.cons p36833 .nil))))) (by decide +kernel)
private theorem row21197 : Covered 21197 21198 :=
  one (certified_pair (j:=21197) (d:=165) p7190022269 p7190022599 (by decide +kernel))
private theorem p7190700631 : Nat.Prime 7190700631 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (67, 1), (127, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p67 (.cons p127 (.cons p1657 .nil))))))) (by decide +kernel)
private theorem p153137 : Nat.Prime 153137 :=
  certified_prime (a:=5) (f:=[(2, 4), (17, 1), (563, 1)]) (.cons p2 (.cons p17 (.cons p563 .nil))) (by decide +kernel)
private theorem p7190700973 : Nat.Prime 7190700973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (43, 1), (153137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p43 (.cons p153137 .nil)))))) (by decide +kernel)
private theorem row21198 : Covered 21198 21199 :=
  one (certified_pair (j:=21198) (d:=171) p7190700631 p7190700973 (by decide +kernel))
private theorem p34127 : Nat.Prime 34127 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (151, 1)]) (.cons p2 (.cons p113 (.cons p151 .nil))) (by decide +kernel)
private theorem p9487307 : Nat.Prime 9487307 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (34127, 1)]) (.cons p2 (.cons p139 (.cons p34127 .nil))) (by decide +kernel)
private theorem p7191378707 : Nat.Prime 7191378707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (379, 1), (9487307, 1)]) (.cons p2 (.cons p379 (.cons p9487307 .nil))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p7717 : Nat.Prime 7717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p643 .nil))) (by decide +kernel)
private theorem p58243 : Nat.Prime 58243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p571 .nil)))) (by decide +kernel)
private theorem p7191379697 : Nat.Prime 7191379697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7717, 1), (58243, 1)]) (.cons p2 (.cons p7717 (.cons p58243 .nil))) (by decide +kernel)
private theorem row21199 : Covered 21199 21200 :=
  one (certified_pair (j:=21199) (d:=495) p7191378707 p7191379697 (by decide +kernel))
private theorem p13337 : Nat.Prime 13337 :=
  certified_prime (a:=3) (f:=[(2, 3), (1667, 1)]) (.cons p2 (.cons p1667 .nil)) (by decide +kernel)
private theorem p22469 : Nat.Prime 22469 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (137, 1)]) (.cons p2 (.cons p41 (.cons p137 .nil))) (by decide +kernel)
private theorem p1798014319 : Nat.Prime 1798014319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13337, 1), (22469, 1)]) (.cons p2 (.cons p3 (.cons p13337 (.cons p22469 .nil)))) (by decide +kernel)
private theorem p7192057277 : Nat.Prime 7192057277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1798014319, 1)]) (.cons p2 (.cons p1798014319 .nil)) (by decide +kernel)
private theorem p151157 : Nat.Prime 151157 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p906943 : Nat.Prime 906943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (151157, 1)]) (.cons p2 (.cons p3 (.cons p151157 .nil))) (by decide +kernel)
private theorem p7192057991 : Nat.Prime 7192057991 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 1), (13, 1), (61, 1), (906943, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p61 (.cons p906943 .nil))))) (by decide +kernel)
private theorem row21200 : Covered 21200 21201 :=
  one (certified_pair (j:=21200) (d:=357) p7192057277 p7192057991 (by decide +kernel))
private theorem p7069 : Nat.Prime 7069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1198789297 : Nat.Prime 1198789297 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (3533, 1), (7069, 1)]) (.cons p2 (.cons p3 (.cons p3533 (.cons p7069 .nil)))) (by decide +kernel)
private theorem p7192735783 : Nat.Prime 7192735783 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1198789297, 1)]) (.cons p2 (.cons p3 (.cons p1198789297 .nil))) (by decide +kernel)
private theorem p5934601 : Nat.Prime 5934601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 2), (7, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p157 .nil))))) (by decide +kernel)
private theorem p7192736413 : Nat.Prime 7192736413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (101, 1), (5934601, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p5934601 .nil)))) (by decide +kernel)
private theorem row21201 : Covered 21201 21202 :=
  one (certified_pair (j:=21201) (d:=315) p7192735783 p7192736413 (by decide +kernel))
private theorem p78233 : Nat.Prime 78233 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p156467 : Nat.Prime 156467 :=
  certified_prime (a:=2) (f:=[(2, 1), (78233, 1)]) (.cons p2 (.cons p78233 .nil)) (by decide +kernel)
private theorem p7193413859 : Nat.Prime 7193413859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (127, 1), (181, 1), (156467, 1)]) (.cons p2 (.cons p127 (.cons p181 (.cons p156467 .nil)))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p7193415329 : Nat.Prime 7193415329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 1), (73, 1), (271, 1), (1033, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p271 (.cons p1033 .nil))))) (by decide +kernel)
private theorem row21202 : Covered 21202 21203 :=
  one (certified_pair (j:=21202) (d:=735) p7193413859 p7193415329 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p1032151 : Nat.Prime 1032151 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p983 .nil))))) (by decide +kernel)
private theorem p7194092471 : Nat.Prime 7194092471 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (41, 1), (1032151, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p1032151 .nil))))) (by decide +kernel)
private theorem p78497 : Nat.Prime 78497 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (223, 1)]) (.cons p2 (.cons p11 (.cons p223 .nil))) (by decide +kernel)
private theorem p10047617 : Nat.Prime 10047617 :=
  certified_prime (a:=3) (f:=[(2, 7), (78497, 1)]) (.cons p2 (.cons p78497 .nil)) (by decide +kernel)
private theorem p7194093773 : Nat.Prime 7194093773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (179, 1), (10047617, 1)]) (.cons p2 (.cons p179 (.cons p10047617 .nil))) (by decide +kernel)
private theorem row21203 : Covered 21203 21204 :=
  one (certified_pair (j:=21203) (d:=651) p7194092471 p7194093773 (by decide +kernel))
private theorem p67801 : Nat.Prime 67801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p7194770917 : Nat.Prime 7194770917 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (239, 1), (67801, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p239 (.cons p67801 .nil))))) (by decide +kernel)
private theorem p79187 : Nat.Prime 79187 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 2), (137, 1)]) (.cons p2 (.cons p17 (.cons p137 .nil))) (by decide +kernel)
private theorem p7194772447 : Nat.Prime 7194772447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (797, 1), (79187, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p797 (.cons p79187 .nil))))) (by decide +kernel)
private theorem row21204 : Covered 21204 21205 :=
  one (certified_pair (j:=21204) (d:=765) p7194770917 p7194772447 (by decide +kernel))
private theorem p10513 : Nat.Prime 10513 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p441547 : Nat.Prime 441547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (10513, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10513 .nil)))) (by decide +kernel)
private theorem p1798862479 : Nat.Prime 1798862479 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (97, 1), (441547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p441547 .nil))))) (by decide +kernel)
private theorem p7195449917 : Nat.Prime 7195449917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1798862479, 1)]) (.cons p2 (.cons p1798862479 .nil)) (by decide +kernel)
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p120871 : Nat.Prime 120871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p79 .nil))))) (by decide +kernel)
private theorem p7195450631 : Nat.Prime 7195450631 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (5953, 1), (120871, 1)]) (.cons p2 (.cons p5 (.cons p5953 (.cons p120871 .nil)))) (by decide +kernel)
private theorem row21205 : Covered 21205 21206 :=
  one (certified_pair (j:=21205) (d:=357) p7195449917 p7195450631 (by decide +kernel))
private theorem p3598064381 : Nat.Prime 3598064381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (173, 2), (6011, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p6011 .nil)))) (by decide +kernel)
private theorem p7196128763 : Nat.Prime 7196128763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3598064381, 1)]) (.cons p2 (.cons p3598064381 .nil)) (by decide +kernel)
private theorem p7196129033 : Nat.Prime 7196129033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (149, 1), (2267, 1), (2663, 1)]) (.cons p2 (.cons p149 (.cons p2267 (.cons p2663 .nil)))) (by decide +kernel)
private theorem row21206 : Covered 21206 21207 :=
  one (certified_pair (j:=21206) (d:=135) p7196128763 p7196129033 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p74441 : Nat.Prime 74441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1861, 1)]) (.cons p2 (.cons p5 (.cons p1861 .nil))) (by decide +kernel)
private theorem p7196806999 : Nat.Prime 7196806999 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (131, 1), (74441, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p131 (.cons p74441 .nil))))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p9173 : Nat.Prime 9173 :=
  certified_prime (a:=2) (f:=[(2, 2), (2293, 1)]) (.cons p2 (.cons p2293 .nil)) (by decide +kernel)
private theorem p183461 : Nat.Prime 183461 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (9173, 1)]) (.cons p2 (.cons p5 (.cons p9173 .nil))) (by decide +kernel)
private theorem p7196808109 : Nat.Prime 7196808109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (467, 1), (183461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p467 (.cons p183461 .nil))))) (by decide +kernel)
private theorem row21207 : Covered 21207 21208 :=
  one (certified_pair (j:=21207) (d:=555) p7196806999 p7196808109 (by decide +kernel))
private theorem p1044931 : Nat.Prime 1044931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p571 .nil))))) (by decide +kernel)
private theorem p12539173 : Nat.Prime 12539173 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1044931, 1)]) (.cons p2 (.cons p3 (.cons p1044931 .nil))) (by decide +kernel)
private theorem p7197485303 : Nat.Prime 7197485303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (41, 1), (12539173, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p12539173 .nil)))) (by decide +kernel)
private theorem p20089 : Nat.Prime 20089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p27682643 : Nat.Prime 27682643 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (53, 1), (20089, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p20089 .nil)))) (by decide +kernel)
private theorem p7197487181 : Nat.Prime 7197487181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (27682643, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p27682643 .nil)))) (by decide +kernel)
private theorem row21208 : Covered 21208 21209 :=
  one (certified_pair (j:=21208) (d:=939) p7197485303 p7197487181 (by decide +kernel))
private theorem p10691 : Nat.Prime 10691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1069, 1)]) (.cons p2 (.cons p5 (.cons p1069 .nil))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p168323 : Nat.Prime 168323 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (1093, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p7198164773 : Nat.Prime 7198164773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (10691, 1), (168323, 1)]) (.cons p2 (.cons p10691 (.cons p168323 .nil))) (by decide +kernel)
private theorem p278459 : Nat.Prime 278459 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (4801, 1)]) (.cons p2 (.cons p29 (.cons p4801 .nil))) (by decide +kernel)
private theorem p7198165151 : Nat.Prime 7198165151 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (47, 1), (278459, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 (.cons p278459 .nil))))) (by decide +kernel)
private theorem row21209 : Covered 21209 21210 :=
  one (certified_pair (j:=21209) (d:=189) p7198164773 p7198165151 (by decide +kernel))
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p269317 : Nat.Prime 269317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7481, 1)]) (.cons p2 (.cons p3 (.cons p7481 .nil))) (by decide +kernel)
private theorem p7198843411 : Nat.Prime 7198843411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 5), (5, 1), (11, 1), (269317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p269317 .nil))))) (by decide +kernel)
private theorem p235441 : Nat.Prime 235441 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p7198844017 : Nat.Prime 7198844017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 2), (13, 1), (235441, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p235441 .nil))))) (by decide +kernel)
private theorem row21210 : Covered 21210 21211 :=
  one (certified_pair (j:=21210) (d:=303) p7198843411 p7198844017 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p117839 : Nat.Prime 117839 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p443 .nil)))) (by decide +kernel)
private theorem p235679 : Nat.Prime 235679 :=
  certified_prime (a:=11) (f:=[(2, 1), (117839, 1)]) (.cons p2 (.cons p117839 .nil)) (by decide +kernel)
private theorem p7199522093 : Nat.Prime 7199522093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (1091, 1), (235679, 1)]) (.cons p2 (.cons p7 (.cons p1091 (.cons p235679 .nil)))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p7199522903 : Nat.Prime 7199522903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (19, 1), (521, 1), (2543, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p521 (.cons p2543 .nil)))))) (by decide +kernel)
private theorem row21211 : Covered 21211 21212 :=
  one (certified_pair (j:=21211) (d:=405) p7199522093 p7199522903 (by decide +kernel))
private theorem p8849 : Nat.Prime 8849 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p406837 : Nat.Prime 406837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (3767, 1)]) (.cons p2 (.cons p3 (.cons p3767 .nil))) (by decide +kernel)
private theorem p7200201227 : Nat.Prime 7200201227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (8849, 1), (406837, 1)]) (.cons p2 (.cons p8849 (.cons p406837 .nil))) (by decide +kernel)
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p7200201401 : Nat.Prime 7200201401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (1013, 1), (5077, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1013 (.cons p5077 .nil))))) (by decide +kernel)
private theorem row21212 : Covered 21212 21213 :=
  one (certified_pair (j:=21212) (d:=87) p7200201227 p7200201401 (by decide +kernel))
private theorem p7200880021 : Nat.Prime 7200880021 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (23, 1), (41, 1), (79, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p41 (.cons p79 (.cons p179 .nil))))))) (by decide +kernel)
private theorem p23473 : Nat.Prime 23473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p93893 : Nat.Prime 93893 :=
  certified_prime (a:=2) (f:=[(2, 2), (23473, 1)]) (.cons p2 (.cons p23473 .nil)) (by decide +kernel)
private theorem p187787 : Nat.Prime 187787 :=
  certified_prime (a:=2) (f:=[(2, 1), (93893, 1)]) (.cons p2 (.cons p93893 .nil)) (by decide +kernel)
private theorem p7200880303 : Nat.Prime 7200880303 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (83, 1), (187787, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p83 (.cons p187787 .nil)))))) (by decide +kernel)
private theorem row21213 : Covered 21213 21214 :=
  one (certified_pair (j:=21213) (d:=141) p7200880021 p7200880303 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p178681 : Nat.Prime 178681 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p900194879 : Nat.Prime 900194879 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1), (178681, 1)]) (.cons p2 (.cons p11 (.cons p229 (.cons p178681 .nil)))) (by decide +kernel)
private theorem p7201559033 : Nat.Prime 7201559033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (900194879, 1)]) (.cons p2 (.cons p900194879 .nil)) (by decide +kernel)
private theorem p11579 : Nat.Prime 11579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (827, 1)]) (.cons p2 (.cons p7 (.cons p827 .nil))) (by decide +kernel)
private theorem p7201559051 : Nat.Prime 7201559051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (1777, 1), (11579, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1777 (.cons p11579 .nil))))) (by decide +kernel)
private theorem row21214 : Covered 21214 21215 :=
  one (certified_pair (j:=21214) (d:=9) p7201559033 p7201559051 (by decide +kernel))
private theorem p66569 : Nat.Prime 66569 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (157, 1)]) (.cons p2 (.cons p53 (.cons p157 .nil))) (by decide +kernel)
private theorem p1597657 : Nat.Prime 1597657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (66569, 1)]) (.cons p2 (.cons p3 (.cons p66569 .nil))) (by decide +kernel)
private theorem p3601118879 : Nat.Prime 3601118879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (23, 1), (1597657, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p1597657 .nil)))) (by decide +kernel)
private theorem p7202237759 : Nat.Prime 7202237759 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3601118879, 1)]) (.cons p2 (.cons p3601118879 .nil)) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p5827 : Nat.Prime 5827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p971 .nil))) (by decide +kernel)
private theorem p34963 : Nat.Prime 34963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5827, 1)]) (.cons p2 (.cons p3 (.cons p5827 .nil))) (by decide +kernel)
private theorem p7202238149 : Nat.Prime 7202238149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (1051, 1), (34963, 1)]) (.cons p2 (.cons p7 (.cons p1051 (.cons p34963 .nil)))) (by decide +kernel)
private theorem row21215 : Covered 21215 21216 :=
  one (certified_pair (j:=21215) (d:=195) p7202237759 p7202238149 (by decide +kernel))
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12983 : Nat.Prime 12983 :=
  certified_prime (a:=5) (f:=[(2, 1), (6491, 1)]) (.cons p2 (.cons p6491 .nil)) (by decide +kernel)
private theorem p36378367 : Nat.Prime 36378367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (467, 1), (12983, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p12983 .nil)))) (by decide +kernel)
private theorem p7202916667 : Nat.Prime 7202916667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (36378367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p36378367 .nil)))) (by decide +kernel)
private theorem p7202917129 : Nat.Prime 7202917129 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (191, 1), (211, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p191 (.cons p211 (.cons p677 .nil)))))) (by decide +kernel)
private theorem row21216 : Covered 21216 21217 :=
  one (certified_pair (j:=21216) (d:=231) p7202916667 p7202917129 (by decide +kernel))
private theorem p82421 : Nat.Prime 82421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p317 .nil)))) (by decide +kernel)
private theorem p18956831 : Nat.Prime 18956831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (82421, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p82421 .nil)))) (by decide +kernel)
private theorem p7203595781 : Nat.Prime 7203595781 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (5, 1), (19, 1), (18956831, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p18956831 .nil)))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1296077 : Nat.Prime 1296077 :=
  certified_prime (a:=2) (f:=[(2, 2), (223, 1), (1453, 1)]) (.cons p2 (.cons p223 (.cons p1453 .nil))) (by decide +kernel)
private theorem p7203595967 : Nat.Prime 7203595967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (397, 1), (1296077, 1)]) (.cons p2 (.cons p7 (.cons p397 (.cons p1296077 .nil)))) (by decide +kernel)
private theorem row21217 : Covered 21217 21218 :=
  one (certified_pair (j:=21217) (d:=93) p7203595781 p7203595967 (by decide +kernel))
private theorem p5993573 : Nat.Prime 5993573 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (79, 1), (1459, 1)]) (.cons p2 (.cons p13 (.cons p79 (.cons p1459 .nil)))) (by decide +kernel)
private theorem p7204274747 : Nat.Prime 7204274747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (601, 1), (5993573, 1)]) (.cons p2 (.cons p601 (.cons p5993573 .nil))) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p32077 : Nat.Prime 32077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 6), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p192463 : Nat.Prime 192463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (32077, 1)]) (.cons p2 (.cons p3 (.cons p32077 .nil))) (by decide +kernel)
private theorem p7204275017 : Nat.Prime 7204275017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (4679, 1), (192463, 1)]) (.cons p2 (.cons p4679 (.cons p192463 .nil))) (by decide +kernel)
private theorem row21218 : Covered 21218 21219 :=
  one (certified_pair (j:=21218) (d:=135) p7204274747 p7204275017 (by decide +kernel))
private theorem p526909 : Nat.Prime 526909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (2311, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2311 .nil)))) (by decide +kernel)
private theorem p7204953667 : Nat.Prime 7204953667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (53, 1), (526909, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p53 (.cons p526909 .nil))))) (by decide +kernel)
private theorem p10039 : Nat.Prime 10039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p1786943 : Nat.Prime 1786943 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (10039, 1)]) (.cons p2 (.cons p89 (.cons p10039 .nil))) (by decide +kernel)
private theorem p7204954177 : Nat.Prime 7204954177 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 2), (7, 1), (1786943, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1786943 .nil)))) (by decide +kernel)
private theorem row21219 : Covered 21219 21220 :=
  one (certified_pair (j:=21219) (d:=255) p7204953667 p7204954177 (by decide +kernel))
private theorem p186019 : Nat.Prime 186019 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p103 .nil))))) (by decide +kernel)
private theorem p1801407997 : Nat.Prime 1801407997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (269, 1), (186019, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p186019 .nil)))) (by decide +kernel)
private theorem p7205631989 : Nat.Prime 7205631989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1801407997, 1)]) (.cons p2 (.cons p1801407997 .nil)) (by decide +kernel)
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p33037 : Nat.Prime 33037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2753 .nil))) (by decide +kernel)
private theorem p3602816999 : Nat.Prime 3602816999 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (4957, 1), (33037, 1)]) (.cons p2 (.cons p11 (.cons p4957 (.cons p33037 .nil)))) (by decide +kernel)
private theorem p7205633999 : Nat.Prime 7205633999 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3602816999, 1)]) (.cons p2 (.cons p3602816999 .nil)) (by decide +kernel)
private theorem row21220 : Covered 21220 21221 :=
  one (certified_pair (j:=21220) (d:=1005) p7205631989 p7205633999 (by decide +kernel))
private theorem p1337971 : Nat.Prime 1337971 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (103, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p433 .nil))))) (by decide +kernel)
private theorem p7206311807 : Nat.Prime 7206311807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2693, 1), (1337971, 1)]) (.cons p2 (.cons p2693 (.cons p1337971 .nil))) (by decide +kernel)
private theorem p11503 : Nat.Prime 11503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p1449379 : Nat.Prime 1449379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11503 .nil)))) (by decide +kernel)
private theorem p7206312389 : Nat.Prime 7206312389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (113, 1), (1449379, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p1449379 .nil)))) (by decide +kernel)
private theorem row21221 : Covered 21221 21222 :=
  one (certified_pair (j:=21221) (d:=291) p7206311807 p7206312389 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p7206990937 : Nat.Prime 7206990937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (1993, 1), (6551, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1993 (.cons p6551 .nil))))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p80051 : Nat.Prime 80051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1601, 1)]) (.cons p2 (.cons p5 (.cons p1601 .nil))) (by decide +kernel)
private theorem p7206991531 : Nat.Prime 7206991531 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (3001, 1), (80051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3001 (.cons p80051 .nil))))) (by decide +kernel)
private theorem row21222 : Covered 21222 21223 :=
  one (certified_pair (j:=21222) (d:=297) p7206990937 p7206991531 (by decide +kernel))
private theorem p45757 : Nat.Prime 45757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 .nil)))) (by decide +kernel)
private theorem p457571 : Nat.Prime 457571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (45757, 1)]) (.cons p2 (.cons p5 (.cons p45757 .nil))) (by decide +kernel)
private theorem p915143 : Nat.Prime 915143 :=
  certified_prime (a:=5) (f:=[(2, 1), (457571, 1)]) (.cons p2 (.cons p457571 .nil)) (by decide +kernel)
private theorem p1830287 : Nat.Prime 1830287 :=
  certified_prime (a:=5) (f:=[(2, 1), (915143, 1)]) (.cons p2 (.cons p915143 .nil)) (by decide +kernel)
private theorem p7207670207 : Nat.Prime 7207670207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (179, 1), (1830287, 1)]) (.cons p2 (.cons p11 (.cons p179 (.cons p1830287 .nil)))) (by decide +kernel)
private theorem p366169 : Nat.Prime 366169 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (11, 1), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p73 .nil))))) (by decide +kernel)
private theorem p7207670597 : Nat.Prime 7207670597 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (19, 1), (37, 1), (366169, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 (.cons p366169 .nil))))) (by decide +kernel)
private theorem row21223 : Covered 21223 21224 :=
  one (certified_pair (j:=21223) (d:=195) p7207670207 p7207670597 (by decide +kernel))
private theorem p2677693 : Nat.Prime 2677693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (227, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p983 .nil)))) (by decide +kernel)
private theorem p7208349557 : Nat.Prime 7208349557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (673, 1), (2677693, 1)]) (.cons p2 (.cons p673 (.cons p2677693 .nil))) (by decide +kernel)
private theorem p21673 : Nat.Prime 21673 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p86693 : Nat.Prime 86693 :=
  certified_prime (a:=2) (f:=[(2, 2), (21673, 1)]) (.cons p2 (.cons p21673 .nil)) (by decide +kernel)
private theorem p87906703 : Nat.Prime 87906703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (86693, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p86693 .nil)))) (by decide +kernel)
private theorem p7208349647 : Nat.Prime 7208349647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41, 1), (87906703, 1)]) (.cons p2 (.cons p41 (.cons p87906703 .nil))) (by decide +kernel)
private theorem row21224 : Covered 21224 21225 :=
  one (certified_pair (j:=21224) (d:=45) p7208349557 p7208349647 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p778681 : Nat.Prime 778681 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p103 .nil))))) (by decide +kernel)
private theorem p7209028699 : Nat.Prime 7209028699 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1543, 1), (778681, 1)]) (.cons p2 (.cons p3 (.cons p1543 (.cons p778681 .nil)))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p5651 : Nat.Prime 5651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p101719 : Nat.Prime 101719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5651, 1)]) (.cons p2 (.cons p3 (.cons p5651 .nil))) (by decide +kernel)
private theorem p7209028969 : Nat.Prime 7209028969 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (2953, 1), (101719, 1)]) (.cons p2 (.cons p3 (.cons p2953 (.cons p101719 .nil)))) (by decide +kernel)
private theorem row21225 : Covered 21225 21226 :=
  one (certified_pair (j:=21225) (d:=135) p7209028699 p7209028969 (by decide +kernel))
private theorem p7209707969 : Nat.Prime 7209707969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (167, 1), (359, 1), (1879, 1)]) (.cons p2 (.cons p167 (.cons p359 (.cons p1879 .nil)))) (by decide +kernel)
private theorem p35897 : Nat.Prime 35897 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (641, 1)]) (.cons p2 (.cons p7 (.cons p641 .nil))) (by decide +kernel)
private theorem p646147 : Nat.Prime 646147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (35897, 1)]) (.cons p2 (.cons p3 (.cons p35897 .nil))) (by decide +kernel)
private theorem p7209708227 : Nat.Prime 7209708227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (797, 1), (646147, 1)]) (.cons p2 (.cons p7 (.cons p797 (.cons p646147 .nil)))) (by decide +kernel)
private theorem row21226 : Covered 21226 21227 :=
  one (certified_pair (j:=21226) (d:=129) p7209707969 p7209708227 (by decide +kernel))
private theorem p9877243 : Nat.Prime 9877243 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (61, 1), (26987, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p26987 .nil)))) (by decide +kernel)
private theorem p7210387391 : Nat.Prime 7210387391 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (73, 1), (9877243, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p9877243 .nil)))) (by decide +kernel)
private theorem p42457 : Nat.Prime 42457 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p61 .nil)))) (by decide +kernel)
private theorem p7210387397 : Nat.Prime 7210387397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (42457, 2)]) (.cons p2 (.cons p42457 .nil)) (by decide +kernel)
private theorem row21227 : Covered 21227 21228 :=
  one (certified_pair (j:=21227) (d:=3) p7210387391 p7210387397 (by decide +kernel))
private theorem p735073 : Nat.Prime 735073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p7211066131 : Nat.Prime 7211066131 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (109, 1), (735073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p735073 .nil))))) (by decide +kernel)
private theorem p2057953 : Nat.Prime 2057953 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p97 .nil))))) (by decide +kernel)
private theorem p7211067313 : Nat.Prime 7211067313 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (73, 1), (2057953, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p2057953 .nil)))) (by decide +kernel)
private theorem row21228 : Covered 21228 21229 :=
  one (certified_pair (j:=21228) (d:=591) p7211066131 p7211067313 (by decide +kernel))
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p862649 : Nat.Prime 862649 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (6343, 1)]) (.cons p2 (.cons p17 (.cons p6343 .nil))) (by decide +kernel)
private theorem p7211745641 : Nat.Prime 7211745641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (19, 1), (862649, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p862649 .nil))))) (by decide +kernel)
private theorem p232457 : Nat.Prime 232457 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (593, 1)]) (.cons p2 (.cons p7 (.cons p593 .nil))) (by decide +kernel)
private theorem p13017593 : Nat.Prime 13017593 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (232457, 1)]) (.cons p2 (.cons p7 (.cons p232457 .nil))) (by decide +kernel)
private theorem p7211746523 : Nat.Prime 7211746523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (277, 1), (13017593, 1)]) (.cons p2 (.cons p277 (.cons p13017593 .nil))) (by decide +kernel)
private theorem row21229 : Covered 21229 21230 :=
  one (certified_pair (j:=21229) (d:=441) p7211745641 p7211746523 (by decide +kernel))
private theorem p31231 : Nat.Prime 31231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p347 .nil)))) (by decide +kernel)
private theorem p28867 : Nat.Prime 28867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p283 .nil)))) (by decide +kernel)
private theorem p115469 : Nat.Prime 115469 :=
  certified_prime (a:=2) (f:=[(2, 2), (28867, 1)]) (.cons p2 (.cons p28867 .nil)) (by decide +kernel)
private theorem p7212424679 : Nat.Prime 7212424679 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (31231, 1), (115469, 1)]) (.cons p2 (.cons p31231 (.cons p115469 .nil))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p10853 : Nat.Prime 10853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2713, 1)]) (.cons p2 (.cons p2713 .nil)) (by decide +kernel)
private theorem p7212426269 : Nat.Prime 7212426269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (103, 1), (1613, 1), (10853, 1)]) (.cons p2 (.cons p103 (.cons p1613 (.cons p10853 .nil)))) (by decide +kernel)
private theorem row21230 : Covered 21230 21231 :=
  one (certified_pair (j:=21230) (d:=795) p7212424679 p7212426269 (by decide +kernel))
private theorem p1846673 : Nat.Prime 1846673 :=
  certified_prime (a:=3) (f:=[(2, 4), (211, 1), (547, 1)]) (.cons p2 (.cons p211 (.cons p547 .nil))) (by decide +kernel)
private theorem p7213104739 : Nat.Prime 7213104739 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (31, 1), (1846673, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p1846673 .nil))))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p26921 : Nat.Prime 26921 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p673 .nil))) (by decide +kernel)
private theorem p7213105057 : Nat.Prime 7213105057 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (2791, 1), (26921, 1)]) (.cons p2 (.cons p3 (.cons p2791 (.cons p26921 .nil)))) (by decide +kernel)
private theorem row21231 : Covered 21231 21232 :=
  one (certified_pair (j:=21231) (d:=159) p7213104739 p7213105057 (by decide +kernel))
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p236471 : Nat.Prime 236471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p107 .nil))))) (by decide +kernel)
private theorem p7213784327 : Nat.Prime 7213784327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (2179, 1), (236471, 1)]) (.cons p2 (.cons p7 (.cons p2179 (.cons p236471 .nil)))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p32789929 : Nat.Prime 32789929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (193, 1), (7079, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p7079 .nil)))) (by decide +kernel)
private theorem p7213784381 : Nat.Prime 7213784381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (32789929, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p32789929 .nil)))) (by decide +kernel)
private theorem row21232 : Covered 21232 21233 :=
  one (certified_pair (j:=21232) (d:=27) p7213784327 p7213784381 (by decide +kernel))
private theorem p733177 : Nat.Prime 733177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p599 .nil)))) (by decide +kernel)
private theorem p4399063 : Nat.Prime 4399063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (733177, 1)]) (.cons p2 (.cons p3 (.cons p733177 .nil))) (by decide +kernel)
private theorem p17596253 : Nat.Prime 17596253 :=
  certified_prime (a:=2) (f:=[(2, 2), (4399063, 1)]) (.cons p2 (.cons p4399063 .nil)) (by decide +kernel)
private theorem p7214463731 : Nat.Prime 7214463731 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (41, 1), (17596253, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p17596253 .nil)))) (by decide +kernel)
private theorem p16633 : Nat.Prime 16633 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p27109 : Nat.Prime 27109 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p7214463953 : Nat.Prime 7214463953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (16633, 1), (27109, 1)]) (.cons p2 (.cons p16633 (.cons p27109 .nil))) (by decide +kernel)
private theorem row21233 : Covered 21233 21234 :=
  one (certified_pair (j:=21233) (d:=111) p7214463731 p7214463953 (by decide +kernel))
private theorem p7687 : Nat.Prime 7687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4642949 : Nat.Prime 4642949 :=
  certified_prime (a:=2) (f:=[(2, 2), (151, 1), (7687, 1)]) (.cons p2 (.cons p151 (.cons p7687 .nil))) (by decide +kernel)
private theorem p7215142747 : Nat.Prime 7215142747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (4642949, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p4642949 .nil))))) (by decide +kernel)
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p82207 : Nat.Prime 82207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4567, 1)]) (.cons p2 (.cons p3 (.cons p4567 .nil))) (by decide +kernel)
private theorem p7215143977 : Nat.Prime 7215143977 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (23, 1), (53, 1), (82207, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 (.cons p82207 .nil))))) (by decide +kernel)
private theorem row21234 : Covered 21234 21235 :=
  one (certified_pair (j:=21234) (d:=615) p7215142747 p7215143977 (by decide +kernel))
private theorem p21019 : Nat.Prime 21019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p113 .nil)))) (by decide +kernel)
private theorem p7215822701 : Nat.Prime 7215822701 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (3433, 1), (21019, 1)]) (.cons p2 (.cons p5 (.cons p3433 (.cons p21019 .nil)))) (by decide +kernel)
private theorem p35171 : Nat.Prime 35171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3517, 1)]) (.cons p2 (.cons p5 (.cons p3517 .nil))) (by decide +kernel)
private theorem p87997843 : Nat.Prime 87997843 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (139, 1), (35171, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p35171 .nil)))) (by decide +kernel)
private theorem p7215823127 : Nat.Prime 7215823127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41, 1), (87997843, 1)]) (.cons p2 (.cons p41 (.cons p87997843 .nil))) (by decide +kernel)
private theorem row21235 : Covered 21235 21236 :=
  one (certified_pair (j:=21235) (d:=213) p7215822701 p7215823127 (by decide +kernel))
private theorem p12641 : Nat.Prime 12641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p1011281 : Nat.Prime 1011281 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (12641, 1)]) (.cons p2 (.cons p5 (.cons p12641 .nil))) (by decide +kernel)
private theorem p7216501217 : Nat.Prime 7216501217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (223, 1), (1011281, 1)]) (.cons p2 (.cons p223 (.cons p1011281 .nil))) (by decide +kernel)
private theorem p7216503779 : Nat.Prime 7216503779 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (503, 1), (719, 1), (907, 1)]) (.cons p2 (.cons p11 (.cons p503 (.cons p719 (.cons p907 .nil))))) (by decide +kernel)
private theorem row21236 : Covered 21236 21237 :=
  one (certified_pair (j:=21236) (d:=1281) p7216501217 p7216503779 (by decide +kernel))
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p10108097 : Nat.Prime 10108097 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1), (3673, 1)]) (.cons p2 (.cons p43 (.cons p3673 .nil))) (by decide +kernel)
private theorem p7217181259 : Nat.Prime 7217181259 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (10108097, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p10108097 .nil))))) (by decide +kernel)
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p7217182969 : Nat.Prime 7217182969 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (257, 1), (373, 1), (3137, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p373 (.cons p3137 .nil))))) (by decide +kernel)
private theorem row21237 : Covered 21237 21238 :=
  one (certified_pair (j:=21237) (d:=855) p7217181259 p7217182969 (by decide +kernel))
private theorem p1258783 : Nat.Prime 1258783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p41 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p7217861723 : Nat.Prime 7217861723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (61, 1), (1258783, 1)]) (.cons p2 (.cons p47 (.cons p61 (.cons p1258783 .nil)))) (by decide +kernel)
private theorem p134161 : Nat.Prime 134161 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p43 .nil))))) (by decide +kernel)
private theorem p7217861801 : Nat.Prime 7217861801 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (5, 2), (269, 1), (134161, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p134161 .nil)))) (by decide +kernel)
private theorem row21238 : Covered 21238 21239 :=
  one (certified_pair (j:=21238) (d:=39) p7217861723 p7217861801 (by decide +kernel))
private theorem p21023 : Nat.Prime 21023 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p23 (.cons p457 .nil))) (by decide +kernel)
private theorem p7218541373 : Nat.Prime 7218541373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (12263, 1), (21023, 1)]) (.cons p2 (.cons p7 (.cons p12263 (.cons p21023 .nil)))) (by decide +kernel)
private theorem p13789 : Nat.Prime 13789 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p721854151 : Nat.Prime 721854151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (349, 1), (13789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 (.cons p13789 .nil))))) (by decide +kernel)
private theorem p7218541511 : Nat.Prime 7218541511 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (721854151, 1)]) (.cons p2 (.cons p5 (.cons p721854151 .nil))) (by decide +kernel)
private theorem row21239 : Covered 21239 21240 :=
  one (certified_pair (j:=21239) (d:=69) p7218541373 p7218541511 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p7219220521 : Nat.Prime 7219220521 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (67, 1), (631, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p631 (.cons p1423 .nil)))))) (by decide +kernel)
private theorem p25601 : Nat.Prime 25601 :=
  certified_prime (a:=3) (f:=[(2, 10), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p153607 : Nat.Prime 153607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (25601, 1)]) (.cons p2 (.cons p3 (.cons p25601 .nil))) (by decide +kernel)
private theorem p7219221787 : Nat.Prime 7219221787 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (373, 1), (153607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p373 (.cons p153607 .nil))))) (by decide +kernel)
private theorem row21240 : Covered 21240 21241 :=
  one (certified_pair (j:=21240) (d:=633) p7219220521 p7219221787 (by decide +kernel))
private theorem p21191 : Nat.Prime 21191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p170353 : Nat.Prime 170353 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7219900847 : Nat.Prime 7219900847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (21191, 1), (170353, 1)]) (.cons p2 (.cons p21191 (.cons p170353 .nil))) (by decide +kernel)
private theorem p138844249 : Nat.Prime 138844249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (19, 1), (43, 1), (73, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p73 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p7219900949 : Nat.Prime 7219900949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (138844249, 1)]) (.cons p2 (.cons p13 (.cons p138844249 .nil))) (by decide +kernel)
private theorem row21241 : Covered 21241 21242 :=
  one (certified_pair (j:=21241) (d:=51) p7219900847 p7219900949 (by decide +kernel))
private theorem p8693 : Nat.Prime 8693 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (53, 1)]) (.cons p2 (.cons p41 (.cons p53 .nil))) (by decide +kernel)
private theorem p10344671 : Nat.Prime 10344671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (8693, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p8693 .nil))))) (by decide +kernel)
private theorem p7220580359 : Nat.Prime 7220580359 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (349, 1), (10344671, 1)]) (.cons p2 (.cons p349 (.cons p10344671 .nil))) (by decide +kernel)
private theorem p700211 : Nat.Prime 700211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (1429, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p1400423 : Nat.Prime 1400423 :=
  certified_prime (a:=5) (f:=[(2, 1), (700211, 1)]) (.cons p2 (.cons p700211 .nil)) (by decide +kernel)
private theorem p7220580989 : Nat.Prime 7220580989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1289, 1), (1400423, 1)]) (.cons p2 (.cons p1289 (.cons p1400423 .nil))) (by decide +kernel)
private theorem row21242 : Covered 21242 21243 :=
  one (certified_pair (j:=21242) (d:=315) p7220580359 p7220580989 (by decide +kernel))
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p5879 : Nat.Prime 5879 :=
  certified_prime (a:=11) (f:=[(2, 1), (2939, 1)]) (.cons p2 (.cons p2939 .nil)) (by decide +kernel)
private theorem p102359 : Nat.Prime 102359 :=
  certified_prime (a:=11) (f:=[(2, 1), (61, 1), (839, 1)]) (.cons p2 (.cons p61 (.cons p839 .nil))) (by decide +kernel)
private theorem p204719 : Nat.Prime 204719 :=
  certified_prime (a:=7) (f:=[(2, 1), (102359, 1)]) (.cons p2 (.cons p102359 .nil)) (by decide +kernel)
private theorem p7221258007 : Nat.Prime 7221258007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (5879, 1), (204719, 1)]) (.cons p2 (.cons p3 (.cons p5879 (.cons p204719 .nil)))) (by decide +kernel)
private theorem p10789 : Nat.Prime 10789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p129469 : Nat.Prime 129469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (10789, 1)]) (.cons p2 (.cons p3 (.cons p10789 .nil))) (by decide +kernel)
private theorem p601771913 : Nat.Prime 601771913 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1), (129469, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p129469 .nil)))) (by decide +kernel)
private theorem p7221262957 : Nat.Prime 7221262957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (601771913, 1)]) (.cons p2 (.cons p3 (.cons p601771913 .nil))) (by decide +kernel)
private theorem row21243 : Covered 21243 21244 :=
  one (certified_pair (j:=21243) (d:=2475) p7221258007 p7221262957 (by decide +kernel))
private theorem p20707 : Nat.Prime 20707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p7164623 : Nat.Prime 7164623 :=
  certified_prime (a:=5) (f:=[(2, 1), (173, 1), (20707, 1)]) (.cons p2 (.cons p173 (.cons p20707 .nil))) (by decide +kernel)
private theorem p257926429 : Nat.Prime 257926429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7164623, 1)]) (.cons p2 (.cons p3 (.cons p7164623 .nil))) (by decide +kernel)
private theorem p7221940013 : Nat.Prime 7221940013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (257926429, 1)]) (.cons p2 (.cons p7 (.cons p257926429 .nil))) (by decide +kernel)
private theorem p9141697 : Nat.Prime 9141697 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (59, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p269 .nil)))) (by decide +kernel)
private theorem p7221940631 : Nat.Prime 7221940631 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (79, 1), (9141697, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p9141697 .nil)))) (by decide +kernel)
private theorem row21244 : Covered 21244 21245 :=
  one (certified_pair (j:=21244) (d:=309) p7221940013 p7221940631 (by decide +kernel))
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p22391 : Nat.Prime 22391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2239, 1)]) (.cons p2 (.cons p5 (.cons p2239 .nil))) (by decide +kernel)
private theorem p7222620089 : Nat.Prime 7222620089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (61, 1), (661, 1), (22391, 1)]) (.cons p2 (.cons p61 (.cons p661 (.cons p22391 .nil)))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p3050093 : Nat.Prime 3050093 :=
  certified_prime (a:=2) (f:=[(2, 2), (491, 1), (1553, 1)]) (.cons p2 (.cons p491 (.cons p1553 .nil))) (by decide +kernel)
private theorem p97602977 : Nat.Prime 97602977 :=
  certified_prime (a:=3) (f:=[(2, 5), (3050093, 1)]) (.cons p2 (.cons p3050093 .nil)) (by decide +kernel)
private theorem p7222620299 : Nat.Prime 7222620299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (97602977, 1)]) (.cons p2 (.cons p37 (.cons p97602977 .nil))) (by decide +kernel)
private theorem row21245 : Covered 21245 21246 :=
  one (certified_pair (j:=21245) (d:=105) p7222620089 p7222620299 (by decide +kernel))
private theorem p712357 : Nat.Prime 712357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (29, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p89 .nil))))) (by decide +kernel)
private theorem p92606411 : Nat.Prime 92606411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (712357, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p712357 .nil)))) (by decide +kernel)
private theorem p7223300059 : Nat.Prime 7223300059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (92606411, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p92606411 .nil)))) (by decide +kernel)
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p12269 : Nat.Prime 12269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3067, 1)]) (.cons p2 (.cons p3067 .nil)) (by decide +kernel)
private theorem p7223300137 : Nat.Prime 7223300137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (17, 1), (37, 1), (12269, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p37 (.cons p12269 .nil)))))) (by decide +kernel)
private theorem row21246 : Covered 21246 21247 :=
  one (certified_pair (j:=21246) (d:=39) p7223300059 p7223300137 (by decide +kernel))
private theorem p15704303 : Nat.Prime 15704303 :=
  certified_prime (a:=5) (f:=[(2, 1), (149, 1), (151, 1), (349, 1)]) (.cons p2 (.cons p149 (.cons p151 (.cons p349 .nil)))) (by decide +kernel)
private theorem p31408607 : Nat.Prime 31408607 :=
  certified_prime (a:=5) (f:=[(2, 1), (15704303, 1)]) (.cons p2 (.cons p15704303 .nil)) (by decide +kernel)
private theorem p7223979611 : Nat.Prime 7223979611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (31408607, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31408607 .nil)))) (by decide +kernel)
private theorem p35111 : Nat.Prime 35111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (3511, 1)]) (.cons p2 (.cons p5 (.cons p3511 .nil))) (by decide +kernel)
private theorem p70223 : Nat.Prime 70223 :=
  certified_prime (a:=5) (f:=[(2, 1), (35111, 1)]) (.cons p2 (.cons p35111 .nil)) (by decide +kernel)
private theorem p7223980457 : Nat.Prime 7223980457 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (11, 1), (167, 1), (70223, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p167 (.cons p70223 .nil))))) (by decide +kernel)
private theorem row21247 : Covered 21247 21248 :=
  one (certified_pair (j:=21247) (d:=423) p7223979611 p7223980457 (by decide +kernel))
private theorem p275393 : Nat.Prime 275393 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (331, 1)]) (.cons p2 (.cons p13 (.cons p331 .nil))) (by decide +kernel)
private theorem p7224659963 : Nat.Prime 7224659963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (1009, 1), (275393, 1)]) (.cons p2 (.cons p13 (.cons p1009 (.cons p275393 .nil)))) (by decide +kernel)
private theorem p18257 : Nat.Prime 18257 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (163, 1)]) (.cons p2 (.cons p7 (.cons p163 .nil))) (by decide +kernel)
private theorem p7224660041 : Nat.Prime 7224660041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (761, 1), (18257, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p761 (.cons p18257 .nil))))) (by decide +kernel)
private theorem row21248 : Covered 21248 21249 :=
  one (certified_pair (j:=21248) (d:=39) p7224659963 p7224660041 (by decide +kernel))
private theorem p2718337 : Nat.Prime 2718337 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (7079, 1)]) (.cons p2 (.cons p3 (.cons p7079 .nil))) (by decide +kernel)
private theorem p7225339747 : Nat.Prime 7225339747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (443, 1), (2718337, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p2718337 .nil)))) (by decide +kernel)
private theorem p865103 : Nat.Prime 865103 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (61, 1), (1013, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p7225340257 : Nat.Prime 7225340257 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (29, 1), (865103, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p865103 .nil)))) (by decide +kernel)
private theorem row21249 : Covered 21249 21250 :=
  one (certified_pair (j:=21249) (d:=255) p7225339747 p7225340257 (by decide +kernel))
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p18679 : Nat.Prime 18679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p635087 : Nat.Prime 635087 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (18679, 1)]) (.cons p2 (.cons p17 (.cons p18679 .nil))) (by decide +kernel)
private theorem p7226019887 : Nat.Prime 7226019887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (5689, 1), (635087, 1)]) (.cons p2 (.cons p5689 (.cons p635087 .nil))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p585577 : Nat.Prime 585577 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (2711, 1)]) (.cons p2 (.cons p3 (.cons p2711 .nil))) (by decide +kernel)
private theorem p7226020181 : Nat.Prime 7226020181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (617, 1), (585577, 1)]) (.cons p2 (.cons p5 (.cons p617 (.cons p585577 .nil)))) (by decide +kernel)
private theorem row21250 : Covered 21250 21251 :=
  one (certified_pair (j:=21250) (d:=147) p7226019887 p7226020181 (by decide +kernel))
private theorem p31051 : Nat.Prime 31051 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p496817 : Nat.Prime 496817 :=
  certified_prime (a:=3) (f:=[(2, 4), (31051, 1)]) (.cons p2 (.cons p31051 .nil)) (by decide +kernel)
private theorem p7226700083 : Nat.Prime 7226700083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (1039, 1), (496817, 1)]) (.cons p2 (.cons p7 (.cons p1039 (.cons p496817 .nil)))) (by decide +kernel)
private theorem p451668757 : Nat.Prime 451668757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (23, 1), (53, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p53 (.cons p401 .nil))))))) (by decide +kernel)
private theorem p7226700113 : Nat.Prime 7226700113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (451668757, 1)]) (.cons p2 (.cons p451668757 .nil)) (by decide +kernel)
private theorem row21251 : Covered 21251 21252 :=
  one (certified_pair (j:=21251) (d:=15) p7226700083 p7226700113 (by decide +kernel))
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p26777 : Nat.Prime 26777 :=
  certified_prime (a:=3) (f:=[(2, 3), (3347, 1)]) (.cons p2 (.cons p3347 .nil)) (by decide +kernel)
private theorem p7227380071 : Nat.Prime 7227380071 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (2999, 1), (26777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2999 (.cons p26777 .nil))))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p7227380317 : Nat.Prime 7227380317 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (13, 2), (43, 1), (67, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p67 (.cons p1237 .nil)))))) (by decide +kernel)
private theorem row21252 : Covered 21252 21253 :=
  one (certified_pair (j:=21252) (d:=123) p7227380071 p7227380317 (by decide +kernel))
private theorem p24551 : Nat.Prime 24551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (491, 1)]) (.cons p2 (.cons p5 (.cons p491 .nil))) (by decide +kernel)
private theorem p7228059911 : Nat.Prime 7228059911 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (59, 1), (499, 1), (24551, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p499 (.cons p24551 .nil))))) (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p8564053 : Nat.Prime 8564053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (43, 1), (2371, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p2371 .nil))))) (by decide +kernel)
private theorem p7228060733 : Nat.Prime 7228060733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (211, 1), (8564053, 1)]) (.cons p2 (.cons p211 (.cons p8564053 .nil))) (by decide +kernel)
private theorem row21253 : Covered 21253 21254 :=
  one (certified_pair (j:=21253) (d:=411) p7228059911 p7228060733 (by decide +kernel))
private theorem p332417 : Nat.Prime 332417 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 2), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p7228740083 : Nat.Prime 7228740083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (83, 1), (131, 1), (332417, 1)]) (.cons p2 (.cons p83 (.cons p131 (.cons p332417 .nil)))) (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p15973 : Nat.Prime 15973 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 3)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p7228740881 : Nat.Prime 7228740881 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (5657, 1), (15973, 1)]) (.cons p2 (.cons p5 (.cons p5657 (.cons p15973 .nil)))) (by decide +kernel)
private theorem row21254 : Covered 21254 21255 :=
  one (certified_pair (j:=21254) (d:=399) p7228740083 p7228740881 (by decide +kernel))
private theorem p36217 : Nat.Prime 36217 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p7229420239 : Nat.Prime 7229420239 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (103, 1), (36217, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p103 (.cons p36217 .nil)))))) (by decide +kernel)
private theorem p122599 : Nat.Prime 122599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p2206783 : Nat.Prime 2206783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (122599, 1)]) (.cons p2 (.cons p3 (.cons p122599 .nil))) (by decide +kernel)
private theorem p7229421109 : Nat.Prime 7229421109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (13, 1), (2206783, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p2206783 .nil))))) (by decide +kernel)
private theorem row21255 : Covered 21255 21256 :=
  one (certified_pair (j:=21255) (d:=435) p7229420239 p7229421109 (by decide +kernel))
private theorem p30937 : Nat.Prime 30937 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p7230100649 : Nat.Prime 7230100649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (131, 1), (223, 1), (30937, 1)]) (.cons p2 (.cons p131 (.cons p223 (.cons p30937 .nil)))) (by decide +kernel)
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p58211 : Nat.Prime 58211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5821, 1)]) (.cons p2 (.cons p5 (.cons p5821 .nil))) (by decide +kernel)
private theorem p116423 : Nat.Prime 116423 :=
  certified_prime (a:=5) (f:=[(2, 1), (58211, 1)]) (.cons p2 (.cons p58211 .nil)) (by decide +kernel)
private theorem p7230101147 : Nat.Prime 7230101147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31051, 1), (116423, 1)]) (.cons p2 (.cons p31051 (.cons p116423 .nil))) (by decide +kernel)
private theorem row21256 : Covered 21256 21257 :=
  one (certified_pair (j:=21256) (d:=249) p7230100649 p7230101147 (by decide +kernel))
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p221477 : Nat.Prime 221477 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (3257, 1)]) (.cons p2 (.cons p17 (.cons p3257 .nil))) (by decide +kernel)
private theorem p7230781097 : Nat.Prime 7230781097 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (11, 1), (53, 1), (221477, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p53 (.cons p221477 .nil))))) (by decide +kernel)
private theorem p12373 : Nat.Prime 12373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p1031 .nil))) (by decide +kernel)
private theorem p723078121 : Nat.Prime 723078121 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (487, 1), (12373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p487 (.cons p12373 .nil))))) (by decide +kernel)
private theorem p7230781211 : Nat.Prime 7230781211 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (723078121, 1)]) (.cons p2 (.cons p5 (.cons p723078121 .nil))) (by decide +kernel)
private theorem row21257 : Covered 21257 21258 :=
  one (certified_pair (j:=21257) (d:=57) p7230781097 p7230781211 (by decide +kernel))
private theorem p7231461301 : Nat.Prime 7231461301 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 6), (5, 2), (7, 1), (37, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p383 .nil)))))) (by decide +kernel)
private theorem p5333 : Nat.Prime 5333 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p10667 : Nat.Prime 10667 :=
  certified_prime (a:=2) (f:=[(2, 1), (5333, 1)]) (.cons p2 (.cons p5333 .nil)) (by decide +kernel)
private theorem p2005397 : Nat.Prime 2005397 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (10667, 1)]) (.cons p2 (.cons p47 (.cons p10667 .nil))) (by decide +kernel)
private theorem p7231461583 : Nat.Prime 7231461583 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (601, 1), (2005397, 1)]) (.cons p2 (.cons p3 (.cons p601 (.cons p2005397 .nil)))) (by decide +kernel)
private theorem row21258 : Covered 21258 21259 :=
  one (certified_pair (j:=21258) (d:=141) p7231461301 p7231461583 (by decide +kernel))
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p685511 : Nat.Prime 685511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 2), (1399, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1399 .nil)))) (by decide +kernel)
private theorem p7232141051 : Nat.Prime 7232141051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (211, 1), (685511, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p685511 .nil)))) (by decide +kernel)
private theorem p3360661 : Nat.Prime 3360661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (79, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p709 .nil))))) (by decide +kernel)
private theorem p7232142473 : Nat.Prime 7232142473 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (269, 1), (3360661, 1)]) (.cons p2 (.cons p269 (.cons p3360661 .nil))) (by decide +kernel)
private theorem row21259 : Covered 21259 21260 :=
  one (certified_pair (j:=21259) (d:=711) p7232141051 p7232142473 (by decide +kernel))
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p7232821727 : Nat.Prime 7232821727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (41, 1), (1031, 1), (6581, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p1031 (.cons p6581 .nil))))) (by decide +kernel)
private theorem p2893129 : Nat.Prime 2893129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p1013 .nil))))) (by decide +kernel)
private theorem p7232822501 : Nat.Prime 7232822501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 4), (2893129, 1)]) (.cons p2 (.cons p5 (.cons p2893129 .nil))) (by decide +kernel)
private theorem row21260 : Covered 21260 21261 :=
  one (certified_pair (j:=21260) (d:=387) p7232821727 p7232822501 (by decide +kernel))
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p172226233 : Nat.Prime 172226233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (547, 1), (4373, 1)]) (.cons p2 (.cons p3 (.cons p547 (.cons p4373 .nil)))) (by decide +kernel)
private theorem p7233501787 : Nat.Prime 7233501787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (172226233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p172226233 .nil)))) (by decide +kernel)
private theorem p20939 : Nat.Prime 20939 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 2), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p301395967 : Nat.Prime 301395967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2399, 1), (20939, 1)]) (.cons p2 (.cons p3 (.cons p2399 (.cons p20939 .nil)))) (by decide +kernel)
private theorem p7233503209 : Nat.Prime 7233503209 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 3), (3, 1), (301395967, 1)]) (.cons p2 (.cons p3 (.cons p301395967 .nil))) (by decide +kernel)
private theorem row21261 : Covered 21261 21262 :=
  one (certified_pair (j:=21261) (d:=711) p7233501787 p7233503209 (by decide +kernel))
private theorem p9444103 : Nat.Prime 9444103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (37, 1), (2239, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p2239 .nil))))) (by decide +kernel)
private theorem p7234182899 : Nat.Prime 7234182899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (383, 1), (9444103, 1)]) (.cons p2 (.cons p383 (.cons p9444103 .nil))) (by decide +kernel)
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p12343 : Nat.Prime 12343 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7234182929 : Nat.Prime 7234182929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (5233, 1), (12343, 1)]) (.cons p2 (.cons p7 (.cons p5233 (.cons p12343 .nil)))) (by decide +kernel)
private theorem row21262 : Covered 21262 21263 :=
  one (certified_pair (j:=21262) (d:=15) p7234182899 p7234182929 (by decide +kernel))
private theorem p904357889 : Nat.Prime 904357889 :=
  certified_prime (a:=6) (f:=[(2, 11), (7, 1), (199, 1), (317, 1)]) (.cons p2 (.cons p7 (.cons p199 (.cons p317 .nil)))) (by decide +kernel)
private theorem p7234863113 : Nat.Prime 7234863113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (904357889, 1)]) (.cons p2 (.cons p904357889 .nil)) (by decide +kernel)
private theorem p438211 : Nat.Prime 438211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p541 .nil)))) (by decide +kernel)
private theorem p7234863611 : Nat.Prime 7234863611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (127, 1), (438211, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p127 (.cons p438211 .nil))))) (by decide +kernel)
private theorem row21263 : Covered 21263 21264 :=
  one (certified_pair (j:=21263) (d:=249) p7234863113 p7234863611 (by decide +kernel))
private theorem p7235543521 : Nat.Prime 7235543521 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 5), (3, 2), (5, 1), (19, 1), (373, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p373 (.cons p709 .nil)))))) (by decide +kernel)
private theorem p15661351 : Nat.Prime 15661351 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 5), (5, 2), (1289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p7235544163 : Nat.Prime 7235544163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (15661351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p15661351 .nil))))) (by decide +kernel)
private theorem row21264 : Covered 21264 21265 :=
  one (certified_pair (j:=21264) (d:=321) p7235543521 p7235544163 (by decide +kernel))
private theorem p8011 : Nat.Prime 8011 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p7236224147 : Nat.Prime 7236224147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (79, 1), (5717, 1), (8011, 1)]) (.cons p2 (.cons p79 (.cons p5717 (.cons p8011 .nil)))) (by decide +kernel)
private theorem p58057 : Nat.Prime 58057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (41, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p59 .nil)))) (by decide +kernel)
private theorem p90452807 : Nat.Prime 90452807 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (41, 1), (58057, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p58057 .nil)))) (by decide +kernel)
private theorem p7236224561 : Nat.Prime 7236224561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (90452807, 1)]) (.cons p2 (.cons p5 (.cons p90452807 .nil))) (by decide +kernel)
private theorem row21265 : Covered 21265 21266 :=
  one (certified_pair (j:=21265) (d:=207) p7236224147 p7236224561 (by decide +kernel))
private theorem p1061441 : Nat.Prime 1061441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (31, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p107 .nil)))) (by decide +kernel)
private theorem p7236904739 : Nat.Prime 7236904739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (487, 1), (1061441, 1)]) (.cons p2 (.cons p7 (.cons p487 (.cons p1061441 .nil)))) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p20261 : Nat.Prime 20261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p1013 .nil))) (by decide +kernel)
private theorem p226153283 : Nat.Prime 226153283 :=
  certified_prime (a:=2) (f:=[(2, 1), (5581, 1), (20261, 1)]) (.cons p2 (.cons p5581 (.cons p20261 .nil))) (by decide +kernel)
private theorem p7236905057 : Nat.Prime 7236905057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (226153283, 1)]) (.cons p2 (.cons p226153283 .nil)) (by decide +kernel)
private theorem row21266 : Covered 21266 21267 :=
  one (certified_pair (j:=21266) (d:=159) p7236904739 p7236905057 (by decide +kernel))
private theorem p288649 : Nat.Prime 288649 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (19, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p211 .nil)))) (by decide +kernel)
private theorem p7237585027 : Nat.Prime 7237585027 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (199, 1), (288649, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p199 (.cons p288649 .nil))))) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p7237585921 : Nat.Prime 7237585921 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 10), (3, 1), (5, 1), (191, 1), (2467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p2467 .nil))))) (by decide +kernel)
private theorem row21267 : Covered 21267 21268 :=
  one (certified_pair (j:=21267) (d:=447) p7237585027 p7237585921 (by decide +kernel))
private theorem p5837311 : Nat.Prime 5837311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (79, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p821 .nil))))) (by decide +kernel)
private theorem p7238265641 : Nat.Prime 7238265641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (5837311, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p5837311 .nil)))) (by decide +kernel)
private theorem p7867681 : Nat.Prime 7867681 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (37, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p443 .nil))))) (by decide +kernel)
private theorem p3619133261 : Nat.Prime 3619133261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (7867681, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p7867681 .nil)))) (by decide +kernel)
private theorem p7238266523 : Nat.Prime 7238266523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3619133261, 1)]) (.cons p2 (.cons p3619133261 .nil)) (by decide +kernel)
private theorem row21268 : Covered 21268 21269 :=
  one (certified_pair (j:=21268) (d:=441) p7238265641 p7238266523 (by decide +kernel))
private theorem p48911801 : Nat.Prime 48911801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 3), (23, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p97823603 : Nat.Prime 97823603 :=
  certified_prime (a:=2) (f:=[(2, 1), (48911801, 1)]) (.cons p2 (.cons p48911801 .nil)) (by decide +kernel)
private theorem p7238946623 : Nat.Prime 7238946623 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (97823603, 1)]) (.cons p2 (.cons p37 (.cons p97823603 .nil))) (by decide +kernel)
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p5147 : Nat.Prime 5147 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p31 (.cons p83 .nil))) (by decide +kernel)
private theorem p51706763 : Nat.Prime 51706763 :=
  certified_prime (a:=2) (f:=[(2, 1), (5023, 1), (5147, 1)]) (.cons p2 (.cons p5023 (.cons p5147 .nil))) (by decide +kernel)
private theorem p7238946821 : Nat.Prime 7238946821 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (51706763, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p51706763 .nil)))) (by decide +kernel)
private theorem row21269 : Covered 21269 21270 :=
  one (certified_pair (j:=21269) (d:=99) p7238946623 p7238946821 (by decide +kernel))
private theorem p47381 : Nat.Prime 47381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p103 .nil)))) (by decide +kernel)
private theorem p7239627277 : Nat.Prime 7239627277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (107, 1), (47381, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p107 (.cons p47381 .nil)))))) (by decide +kernel)
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p42689 : Nat.Prime 42689 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (29, 1)]) (.cons p2 (.cons p23 (.cons p29 .nil))) (by decide +kernel)
private theorem p7239627511 : Nat.Prime 7239627511 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (5653, 1), (42689, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5653 (.cons p42689 .nil))))) (by decide +kernel)
private theorem row21270 : Covered 21270 21271 :=
  one (certified_pair (j:=21270) (d:=117) p7239627277 p7239627511 (by decide +kernel))
private theorem p9151 : Nat.Prime 9151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3620153903 : Nat.Prime 3620153903 :=
  certified_prime (a:=5) (f:=[(2, 1), (223, 1), (887, 1), (9151, 1)]) (.cons p2 (.cons p223 (.cons p887 (.cons p9151 .nil)))) (by decide +kernel)
private theorem p7240307807 : Nat.Prime 7240307807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3620153903, 1)]) (.cons p2 (.cons p3620153903 .nil)) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p44131 : Nat.Prime 44131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p1810077097 : Nat.Prime 1810077097 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1709, 1), (44131, 1)]) (.cons p2 (.cons p3 (.cons p1709 (.cons p44131 .nil)))) (by decide +kernel)
private theorem p7240308389 : Nat.Prime 7240308389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1810077097, 1)]) (.cons p2 (.cons p1810077097 .nil)) (by decide +kernel)
private theorem row21271 : Covered 21271 21272 :=
  one (certified_pair (j:=21271) (d:=291) p7240307807 p7240308389 (by decide +kernel))
private theorem p11909519 : Nat.Prime 11909519 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (47, 1), (61, 1), (67, 1)]) (.cons p2 (.cons p31 (.cons p47 (.cons p61 (.cons p67 .nil))))) (by decide +kernel)
private theorem p23819039 : Nat.Prime 23819039 :=
  certified_prime (a:=23) (f:=[(2, 1), (11909519, 1)]) (.cons p2 (.cons p11909519 .nil)) (by decide +kernel)
private theorem p47638079 : Nat.Prime 47638079 :=
  certified_prime (a:=11) (f:=[(2, 1), (23819039, 1)]) (.cons p2 (.cons p23819039 .nil)) (by decide +kernel)
private theorem p7240988009 : Nat.Prime 7240988009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (47638079, 1)]) (.cons p2 (.cons p19 (.cons p47638079 .nil))) (by decide +kernel)
private theorem p6689 : Nat.Prime 6689 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p77323 : Nat.Prime 77323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p7240989659 : Nat.Prime 7240989659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (6689, 1), (77323, 1)]) (.cons p2 (.cons p7 (.cons p6689 (.cons p77323 .nil)))) (by decide +kernel)
private theorem row21272 : Covered 21272 21273 :=
  one (certified_pair (j:=21272) (d:=825) p7240988009 p7240989659 (by decide +kernel))
private theorem p7241669047 : Nat.Prime 7241669047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (61, 1), (271, 1), (24337, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p271 (.cons p24337 .nil))))) (by decide +kernel)
private theorem p2972771 : Nat.Prime 2972771 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (53, 1), (71, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p71 (.cons p79 .nil))))) (by decide +kernel)
private theorem p7241670157 : Nat.Prime 7241670157 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 1), (7, 1), (29, 1), (2972771, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p2972771 .nil))))) (by decide +kernel)
private theorem row21273 : Covered 21273 21274 :=
  one (certified_pair (j:=21273) (d:=555) p7241669047 p7241670157 (by decide +kernel))
private theorem p126323 : Nat.Prime 126323 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (1289, 1)]) (.cons p2 (.cons p7 (.cons p1289 .nil))) (by decide +kernel)
private theorem p7242350237 : Nat.Prime 7242350237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (1303, 1), (126323, 1)]) (.cons p2 (.cons p11 (.cons p1303 (.cons p126323 .nil)))) (by decide +kernel)
private theorem p43963 : Nat.Prime 43963 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (17, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p431 .nil)))) (by decide +kernel)
private theorem p175853 : Nat.Prime 175853 :=
  certified_prime (a:=2) (f:=[(2, 2), (43963, 1)]) (.cons p2 (.cons p43963 .nil)) (by decide +kernel)
private theorem p351707 : Nat.Prime 351707 :=
  certified_prime (a:=2) (f:=[(2, 1), (175853, 1)]) (.cons p2 (.cons p175853 .nil)) (by decide +kernel)
private theorem p329197753 : Nat.Prime 329197753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (351707, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p351707 .nil)))) (by decide +kernel)
private theorem p7242350567 : Nat.Prime 7242350567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (329197753, 1)]) (.cons p2 (.cons p11 (.cons p329197753 .nil))) (by decide +kernel)
private theorem row21274 : Covered 21274 21275 :=
  one (certified_pair (j:=21274) (d:=165) p7242350237 p7242350567 (by decide +kernel))
private theorem p24137 : Nat.Prime 24137 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (431, 1)]) (.cons p2 (.cons p7 (.cons p431 .nil))) (by decide +kernel)
private theorem p7243030961 : Nat.Prime 7243030961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 2), (31, 1), (24137, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p24137 .nil))))) (by decide +kernel)
private theorem p13487 : Nat.Prime 13487 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (613, 1)]) (.cons p2 (.cons p11 (.cons p613 .nil))) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p44753 : Nat.Prime 44753 :=
  certified_prime (a:=3) (f:=[(2, 4), (2797, 1)]) (.cons p2 (.cons p2797 .nil)) (by decide +kernel)
private theorem p268519 : Nat.Prime 268519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (44753, 1)]) (.cons p2 (.cons p3 (.cons p44753 .nil))) (by decide +kernel)
private theorem p7243031507 : Nat.Prime 7243031507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13487, 1), (268519, 1)]) (.cons p2 (.cons p13487 (.cons p268519 .nil))) (by decide +kernel)
private theorem row21275 : Covered 21275 21276 :=
  one (certified_pair (j:=21275) (d:=273) p7243030961 p7243031507 (by decide +kernel))
private theorem p7243711903 : Nat.Prime 7243711903 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (7, 1), (59, 1), (151, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p151 (.cons p239 .nil)))))) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p245983 : Nat.Prime 245983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (3727, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3727 .nil)))) (by decide +kernel)
private theorem p1475899 : Nat.Prime 1475899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (245983, 1)]) (.cons p2 (.cons p3 (.cons p245983 .nil))) (by decide +kernel)
private theorem p7243712293 : Nat.Prime 7243712293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (409, 1), (1475899, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p1475899 .nil)))) (by decide +kernel)
private theorem row21276 : Covered 21276 21277 :=
  one (certified_pair (j:=21276) (d:=195) p7243711903 p7243712293 (by decide +kernel))
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p72443929 : Nat.Prime 72443929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (37, 1), (3547, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p3547 .nil))))) (by decide +kernel)
private theorem p7244392901 : Nat.Prime 7244392901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (72443929, 1)]) (.cons p2 (.cons p5 (.cons p72443929 .nil))) (by decide +kernel)
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p7244393087 : Nat.Prime 7244393087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (53, 1), (1997, 1), (4889, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p1997 (.cons p4889 .nil))))) (by decide +kernel)
private theorem row21277 : Covered 21277 21278 :=
  one (certified_pair (j:=21277) (d:=93) p7244392901 p7244393087 (by decide +kernel))
private theorem p5101 : Nat.Prime 5101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p336667 : Nat.Prime 336667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (5101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5101 .nil)))) (by decide +kernel)
private theorem p7245073841 : Nat.Prime 7245073841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (269, 1), (336667, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p336667 .nil)))) (by decide +kernel)
private theorem p3046709 : Nat.Prime 3046709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (233, 1), (467, 1)]) (.cons p2 (.cons p7 (.cons p233 (.cons p467 .nil)))) (by decide +kernel)
private theorem p7245074003 : Nat.Prime 7245074003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (41, 1), (3046709, 1)]) (.cons p2 (.cons p29 (.cons p41 (.cons p3046709 .nil)))) (by decide +kernel)
private theorem row21278 : Covered 21278 21279 :=
  one (certified_pair (j:=21278) (d:=81) p7245073841 p7245074003 (by decide +kernel))
private theorem p7245754591 : Nat.Prime 7245754591 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (317, 1), (739, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p317 (.cons p739 (.cons p1031 .nil)))))) (by decide +kernel)
private theorem p34183 : Nat.Prime 34183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (211, 1)]) (.cons p2 (.cons p3 (.cons p211 .nil))) (by decide +kernel)
private theorem p136733 : Nat.Prime 136733 :=
  certified_prime (a:=2) (f:=[(2, 2), (34183, 1)]) (.cons p2 (.cons p34183 .nil)) (by decide +kernel)
private theorem p201270977 : Nat.Prime 201270977 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (136733, 1)]) (.cons p2 (.cons p23 (.cons p136733 .nil))) (by decide +kernel)
private theorem p7245755173 : Nat.Prime 7245755173 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 2), (201270977, 1)]) (.cons p2 (.cons p3 (.cons p201270977 .nil))) (by decide +kernel)
private theorem row21279 : Covered 21279 21280 :=
  one (certified_pair (j:=21279) (d:=291) p7245754591 p7245755173 (by decide +kernel))
private theorem p254869 : Nat.Prime 254869 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (67, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p317 .nil)))) (by decide +kernel)
private theorem p7246435409 : Nat.Prime 7246435409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (1777, 1), (254869, 1)]) (.cons p2 (.cons p1777 (.cons p254869 .nil))) (by decide +kernel)
private theorem p154127 : Nat.Prime 154127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (101, 1), (109, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p109 .nil)))) (by decide +kernel)
private theorem p5548573 : Nat.Prime 5548573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (154127, 1)]) (.cons p2 (.cons p3 (.cons p154127 .nil))) (by decide +kernel)
private theorem p7246436339 : Nat.Prime 7246436339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (653, 1), (5548573, 1)]) (.cons p2 (.cons p653 (.cons p5548573 .nil))) (by decide +kernel)
private theorem row21280 : Covered 21280 21281 :=
  one (certified_pair (j:=21280) (d:=465) p7246435409 p7246436339 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7247116433 : Nat.Prime 7247116433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (233, 1), (1039, 1), (1871, 1)]) (.cons p2 (.cons p233 (.cons p1039 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p33811 : Nat.Prime 33811 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p107171 : Nat.Prime 107171 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (1531, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1531 .nil)))) (by decide +kernel)
private theorem p7247117363 : Nat.Prime 7247117363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (33811, 1), (107171, 1)]) (.cons p2 (.cons p33811 (.cons p107171 .nil))) (by decide +kernel)
private theorem row21281 : Covered 21281 21282 :=
  one (certified_pair (j:=21281) (d:=465) p7247116433 p7247117363 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7129 : Nat.Prime 7129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p7247797657 : Nat.Prime 7247797657 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (3851, 1), (7129, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3851 (.cons p7129 .nil))))) (by decide +kernel)
private theorem p17929 : Nat.Prime 17929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p7247798251 : Nat.Prime 7247798251 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 3), (7, 2), (11, 1), (17929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p17929 .nil)))))) (by decide +kernel)
private theorem row21282 : Covered 21282 21283 :=
  one (certified_pair (j:=21282) (d:=297) p7247797657 p7247798251 (by decide +kernel))
private theorem p7877 : Nat.Prime 7877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p179 .nil))) (by decide +kernel)
private theorem p15895787 : Nat.Prime 15895787 :=
  certified_prime (a:=2) (f:=[(2, 1), (1009, 1), (7877, 1)]) (.cons p2 (.cons p1009 (.cons p7877 .nil))) (by decide +kernel)
private theorem p1812119719 : Nat.Prime 1812119719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (15895787, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p15895787 .nil)))) (by decide +kernel)
private theorem p7248478877 : Nat.Prime 7248478877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1812119719, 1)]) (.cons p2 (.cons p1812119719 .nil)) (by decide +kernel)
private theorem p2497753 : Nat.Prime 2497753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (113, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p307 .nil)))) (by decide +kernel)
private theorem p7248479207 : Nat.Prime 7248479207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1451, 1), (2497753, 1)]) (.cons p2 (.cons p1451 (.cons p2497753 .nil))) (by decide +kernel)
private theorem row21283 : Covered 21283 21284 :=
  one (certified_pair (j:=21283) (d:=165) p7248478877 p7248479207 (by decide +kernel))
private theorem p6977 : Nat.Prime 6977 :=
  certified_prime (a:=3) (f:=[(2, 6), (109, 1)]) (.cons p2 (.cons p109 .nil)) (by decide +kernel)
private theorem p6614197 : Nat.Prime 6614197 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (79, 1), (6977, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p6977 .nil)))) (by decide +kernel)
private theorem p7249159913 : Nat.Prime 7249159913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (137, 1), (6614197, 1)]) (.cons p2 (.cons p137 (.cons p6614197 .nil))) (by decide +kernel)
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p7249160411 : Nat.Prime 7249160411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (181, 1), (1091, 1), (3671, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p1091 (.cons p3671 .nil))))) (by decide +kernel)
private theorem row21284 : Covered 21284 21285 :=
  one (certified_pair (j:=21284) (d:=249) p7249159913 p7249160411 (by decide +kernel))
private theorem p8123 : Nat.Prime 8123 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p31 (.cons p131 .nil))) (by decide +kernel)
private theorem p113723 : Nat.Prime 113723 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (8123, 1)]) (.cons p2 (.cons p7 (.cons p8123 .nil))) (by decide +kernel)
private theorem p7249841251 : Nat.Prime 7249841251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 4), (17, 1), (113723, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p113723 .nil))))) (by decide +kernel)
private theorem p955939 : Nat.Prime 955939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p7249841377 : Nat.Prime 7249841377 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (79, 1), (955939, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p955939 .nil)))) (by decide +kernel)
private theorem row21285 : Covered 21285 21286 :=
  one (certified_pair (j:=21285) (d:=63) p7249841251 p7249841377 (by decide +kernel))
private theorem p116959 : Nat.Prime 116959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p193 .nil)))) (by decide +kernel)
private theorem p1812630583 : Nat.Prime 1812630583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (41, 1), (116959, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p116959 .nil))))) (by decide +kernel)
private theorem p7250522333 : Nat.Prime 7250522333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1812630583, 1)]) (.cons p2 (.cons p1812630583 .nil)) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p1877401 : Nat.Prime 1877401 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p149 .nil))))) (by decide +kernel)
private theorem p7250522663 : Nat.Prime 7250522663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1931, 1), (1877401, 1)]) (.cons p2 (.cons p1931 (.cons p1877401 .nil))) (by decide +kernel)
private theorem row21286 : Covered 21286 21287 :=
  one (certified_pair (j:=21286) (d:=165) p7250522333 p7250522663 (by decide +kernel))
private theorem p14561 : Nat.Prime 14561 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p125020747 : Nat.Prime 125020747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (53, 1), (14561, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p14561 .nil)))) (by decide +kernel)
private theorem p7251203327 : Nat.Prime 7251203327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (125020747, 1)]) (.cons p2 (.cons p29 (.cons p125020747 .nil))) (by decide +kernel)
private theorem p102563 : Nat.Prime 102563 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2699, 1)]) (.cons p2 (.cons p19 (.cons p2699 .nil))) (by decide +kernel)
private theorem p7251204101 : Nat.Prime 7251204101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (101, 1), (102563, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p102563 .nil))))) (by decide +kernel)
private theorem row21287 : Covered 21287 21288 :=
  one (certified_pair (j:=21287) (d:=387) p7251203327 p7251204101 (by decide +kernel))
private theorem p25457 : Nat.Prime 25457 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (43, 1)]) (.cons p2 (.cons p37 (.cons p43 .nil))) (by decide +kernel)
private theorem p7251884677 : Nat.Prime 7251884677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (41, 1), (193, 1), (25457, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p193 (.cons p25457 .nil))))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4397 : Nat.Prime 4397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p7554047 : Nat.Prime 7554047 :=
  certified_prime (a:=5) (f:=[(2, 1), (859, 1), (4397, 1)]) (.cons p2 (.cons p859 (.cons p4397 .nil))) (by decide +kernel)
private theorem p60432377 : Nat.Prime 60432377 :=
  certified_prime (a:=3) (f:=[(2, 3), (7554047, 1)]) (.cons p2 (.cons p7554047 .nil)) (by decide +kernel)
private theorem p1208647541 : Nat.Prime 1208647541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (60432377, 1)]) (.cons p2 (.cons p5 (.cons p60432377 .nil))) (by decide +kernel)
private theorem p7251885247 : Nat.Prime 7251885247 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1208647541, 1)]) (.cons p2 (.cons p3 (.cons p1208647541 .nil))) (by decide +kernel)
private theorem row21288 : Covered 21288 21289 :=
  one (certified_pair (j:=21288) (d:=285) p7251884677 p7251885247 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p35747 : Nat.Prime 35747 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (293, 1)]) (.cons p2 (.cons p61 (.cons p293 .nil))) (by decide +kernel)
private theorem p7252565843 : Nat.Prime 7252565843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (61, 1), (1663, 1), (35747, 1)]) (.cons p2 (.cons p61 (.cons p1663 (.cons p35747 .nil)))) (by decide +kernel)
private theorem p155501 : Nat.Prime 155501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p7252566641 : Nat.Prime 7252566641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (53, 1), (155501, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p155501 .nil))))) (by decide +kernel)
private theorem row21289 : Covered 21289 21290 :=
  one (certified_pair (j:=21289) (d:=399) p7252565843 p7252566641 (by decide +kernel))
private theorem p7253247479 : Nat.Prime 7253247479 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (23, 1), (29, 1), (53, 1), (173, 1), (593, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p53 (.cons p173 (.cons p593 .nil)))))) (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p79139 : Nat.Prime 79139 :=
  certified_prime (a:=2) (f:=[(2, 1), (39569, 1)]) (.cons p2 (.cons p39569 .nil)) (by decide +kernel)
private theorem p7253247629 : Nat.Prime 7253247629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (2083, 1), (79139, 1)]) (.cons p2 (.cons p11 (.cons p2083 (.cons p79139 .nil)))) (by decide +kernel)
private theorem row21290 : Covered 21290 21291 :=
  one (certified_pair (j:=21290) (d:=75) p7253247479 p7253247629 (by decide +kernel))
private theorem p7253928457 : Nat.Prime 7253928457 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (29, 1), (1301, 1), (8011, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1301 (.cons p8011 .nil))))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p7253929339 : Nat.Prime 7253929339 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (139, 1), (1409, 1), (6173, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p1409 (.cons p6173 .nil))))) (by decide +kernel)
private theorem row21291 : Covered 21291 21292 :=
  one (certified_pair (j:=21291) (d:=441) p7253928457 p7253929339 (by decide +kernel))
private theorem p8573 : Nat.Prime 8573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2143, 1)]) (.cons p2 (.cons p2143 .nil)) (by decide +kernel)
private theorem p259093207 : Nat.Prime 259093207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (73, 1), (8573, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 (.cons p8573 .nil))))) (by decide +kernel)
private theorem p7254609797 : Nat.Prime 7254609797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (259093207, 1)]) (.cons p2 (.cons p7 (.cons p259093207 .nil))) (by decide +kernel)
private theorem p81973 : Nat.Prime 81973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p29018443 : Nat.Prime 29018443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (81973, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p81973 .nil)))) (by decide +kernel)
private theorem p7254610751 : Nat.Prime 7254610751 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 3), (29018443, 1)]) (.cons p2 (.cons p5 (.cons p29018443 .nil))) (by decide +kernel)
private theorem row21292 : Covered 21292 21293 :=
  one (certified_pair (j:=21292) (d:=477) p7254609797 p7254610751 (by decide +kernel))
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p449411 : Nat.Prime 449411 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (3457, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3457 .nil)))) (by decide +kernel)
private theorem p906911399 : Nat.Prime 906911399 :=
  certified_prime (a:=7) (f:=[(2, 1), (1009, 1), (449411, 1)]) (.cons p2 (.cons p1009 (.cons p449411 .nil))) (by decide +kernel)
private theorem p7255291193 : Nat.Prime 7255291193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (906911399, 1)]) (.cons p2 (.cons p906911399 .nil)) (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p11863 : Nat.Prime 11863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (659, 1)]) (.cons p2 (.cons p3 (.cons p659 .nil))) (by decide +kernel)
private theorem p7255292171 : Nat.Prime 7255292171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (8737, 1), (11863, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p8737 (.cons p11863 .nil))))) (by decide +kernel)
private theorem row21293 : Covered 21293 21294 :=
  one (certified_pair (j:=21293) (d:=489) p7255291193 p7255292171 (by decide +kernel))
private theorem p2600707 : Nat.Prime 2600707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (127, 1), (3413, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p3413 .nil)))) (by decide +kernel)
private theorem p7255972531 : Nat.Prime 7255972531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (31, 1), (2600707, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p2600707 .nil))))) (by decide +kernel)
private theorem p11628163 : Nat.Prime 11628163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (31, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p7255973713 : Nat.Prime 7255973713 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (11628163, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p11628163 .nil)))) (by decide +kernel)
private theorem row21294 : Covered 21294 21295 :=
  one (certified_pair (j:=21294) (d:=591) p7255972531 p7255973713 (by decide +kernel))
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p1199447 : Nat.Prime 1199447 :=
  certified_prime (a:=5) (f:=[(2, 1), (271, 1), (2213, 1)]) (.cons p2 (.cons p271 (.cons p2213 .nil))) (by decide +kernel)
private theorem p7256654351 : Nat.Prime 7256654351 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (11, 2), (1199447, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1199447 .nil)))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p7256654837 : Nat.Prime 7256654837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 2), (1493, 1), (2297, 1)]) (.cons p2 (.cons p23 (.cons p1493 (.cons p2297 .nil)))) (by decide +kernel)
private theorem row21295 : Covered 21295 21296 :=
  one (certified_pair (j:=21295) (d:=243) p7256654351 p7256654837 (by decide +kernel))
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p19087 : Nat.Prime 19087 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p3181 .nil))) (by decide +kernel)
private theorem p7257335489 : Nat.Prime 7257335489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (13, 1), (457, 1), (19087, 1)]) (.cons p2 (.cons p13 (.cons p457 (.cons p19087 .nil)))) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p7257336707 : Nat.Prime 7257336707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (631, 1), (2153, 1), (2671, 1)]) (.cons p2 (.cons p631 (.cons p2153 (.cons p2671 .nil)))) (by decide +kernel)
private theorem row21296 : Covered 21296 21297 :=
  one (certified_pair (j:=21296) (d:=609) p7257335489 p7257336707 (by decide +kernel))
private theorem p11971 : Nat.Prime 11971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p7258017301 : Nat.Prime 7258017301 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (5, 2), (43, 1), (47, 1), (11971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p47 (.cons p11971 .nil)))))) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p1209669661 : Nat.Prime 1209669661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (661, 1), (3389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p661 (.cons p3389 .nil))))) (by decide +kernel)
private theorem p7258017967 : Nat.Prime 7258017967 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (1209669661, 1)]) (.cons p2 (.cons p3 (.cons p1209669661 .nil))) (by decide +kernel)
private theorem row21297 : Covered 21297 21298 :=
  one (certified_pair (j:=21297) (d:=333) p7258017301 p7258017967 (by decide +kernel))
private theorem p7258698971 : Nat.Prime 7258698971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (1307, 1), (4373, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p1307 (.cons p4373 .nil))))) (by decide +kernel)
private theorem p44269 : Nat.Prime 44269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p226834357 : Nat.Prime 226834357 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (61, 1), (44269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p44269 .nil))))) (by decide +kernel)
private theorem p907337429 : Nat.Prime 907337429 :=
  certified_prime (a:=2) (f:=[(2, 2), (226834357, 1)]) (.cons p2 (.cons p226834357 .nil)) (by decide +kernel)
private theorem p7258699433 : Nat.Prime 7258699433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (907337429, 1)]) (.cons p2 (.cons p907337429 .nil)) (by decide +kernel)
private theorem row21298 : Covered 21298 21299 :=
  one (certified_pair (j:=21298) (d:=231) p7258698971 p7258699433 (by decide +kernel))
private theorem p692689 : Nat.Prime 692689 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (14431, 1)]) (.cons p2 (.cons p3 (.cons p14431 .nil))) (by decide +kernel)
private theorem p7259380721 : Nat.Prime 7259380721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (131, 1), (692689, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p692689 .nil)))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p42349 : Nat.Prime 42349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3529, 1)]) (.cons p2 (.cons p3 (.cons p3529 .nil))) (by decide +kernel)
private theorem p7259380883 : Nat.Prime 7259380883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (347, 1), (42349, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p347 (.cons p42349 .nil))))) (by decide +kernel)
private theorem row21299 : Covered 21299 21300 :=
  one (certified_pair (j:=21299) (d:=81) p7259380721 p7259380883 (by decide +kernel))
private theorem p92051 : Nat.Prime 92051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p7260062371 : Nat.Prime 7260062371 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (239, 1), (92051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p239 (.cons p92051 .nil)))))) (by decide +kernel)
private theorem p75625651 : Nat.Prime 75625651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 2), (71, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p263 .nil))))) (by decide +kernel)
private theorem p7260062497 : Nat.Prime 7260062497 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (75625651, 1)]) (.cons p2 (.cons p3 (.cons p75625651 .nil))) (by decide +kernel)
private theorem row21300 : Covered 21300 21301 :=
  one (certified_pair (j:=21300) (d:=63) p7260062371 p7260062497 (by decide +kernel))
private theorem p835721 : Nat.Prime 835721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (1229, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p302531003 : Nat.Prime 302531003 :=
  certified_prime (a:=2) (f:=[(2, 1), (181, 1), (835721, 1)]) (.cons p2 (.cons p181 (.cons p835721 .nil))) (by decide +kernel)
private theorem p1815186019 : Nat.Prime 1815186019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (302531003, 1)]) (.cons p2 (.cons p3 (.cons p302531003 .nil))) (by decide +kernel)
private theorem p7260744077 : Nat.Prime 7260744077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1815186019, 1)]) (.cons p2 (.cons p1815186019 .nil)) (by decide +kernel)
private theorem p86269 : Nat.Prime 86269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p79 .nil))))) (by decide +kernel)
private theorem p3630372059 : Nat.Prime 3630372059 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (397, 1), (86269, 1)]) (.cons p2 (.cons p53 (.cons p397 (.cons p86269 .nil)))) (by decide +kernel)
private theorem p7260744119 : Nat.Prime 7260744119 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3630372059, 1)]) (.cons p2 (.cons p3630372059 .nil)) (by decide +kernel)
private theorem row21301 : Covered 21301 21302 :=
  one (certified_pair (j:=21301) (d:=21) p7260744077 p7260744119 (by decide +kernel))
private theorem p7873 : Nat.Prime 7873 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p259336621 : Nat.Prime 259336621 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 3), (5, 1), (61, 1), (7873, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p7873 .nil))))) (by decide +kernel)
private theorem p7261425389 : Nat.Prime 7261425389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (259336621, 1)]) (.cons p2 (.cons p7 (.cons p259336621 .nil))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p7261426199 : Nat.Prime 7261426199 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (13, 1), (167, 1), (641, 1), (2609, 1)]) (.cons p2 (.cons p13 (.cons p167 (.cons p641 (.cons p2609 .nil))))) (by decide +kernel)
private theorem row21302 : Covered 21302 21303 :=
  one (certified_pair (j:=21302) (d:=405) p7261425389 p7261426199 (by decide +kernel))
private theorem p7262107183 : Nat.Prime 7262107183 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (31, 1), (739, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p739 (.cons p1601 .nil)))))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p7262107861 : Nat.Prime 7262107861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (23, 1), (443, 1), (1697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p443 (.cons p1697 .nil))))))) (by decide +kernel)
private theorem row21303 : Covered 21303 21304 :=
  one (certified_pair (j:=21303) (d:=339) p7262107183 p7262107861 (by decide +kernel))
private theorem p109313 : Nat.Prime 109313 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p218627 : Nat.Prime 218627 :=
  certified_prime (a:=2) (f:=[(2, 1), (109313, 1)]) (.cons p2 (.cons p109313 .nil)) (by decide +kernel)
private theorem p24048971 : Nat.Prime 24048971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (218627, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p218627 .nil)))) (by decide +kernel)
private theorem p7262789243 : Nat.Prime 7262789243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (151, 1), (24048971, 1)]) (.cons p2 (.cons p151 (.cons p24048971 .nil))) (by decide +kernel)
private theorem p41341 : Nat.Prime 41341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2976553 : Nat.Prime 2976553 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (41341, 1)]) (.cons p2 (.cons p3 (.cons p41341 .nil))) (by decide +kernel)
private theorem p7262789321 : Nat.Prime 7262789321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (61, 1), (2976553, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p2976553 .nil)))) (by decide +kernel)
private theorem row21304 : Covered 21304 21305 :=
  one (certified_pair (j:=21304) (d:=39) p7262789243 p7262789321 (by decide +kernel))
private theorem p37357 : Nat.Prime 37357 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p7263470939 : Nat.Prime 7263470939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (67, 1), (1451, 1), (37357, 1)]) (.cons p2 (.cons p67 (.cons p1451 (.cons p37357 .nil)))) (by decide +kernel)
private theorem p19927 : Nat.Prime 19927 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p7263471209 : Nat.Prime 7263471209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (283, 1), (19927, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p283 (.cons p19927 .nil))))) (by decide +kernel)
private theorem row21305 : Covered 21305 21306 :=
  one (certified_pair (j:=21305) (d:=135) p7263470939 p7263471209 (by decide +kernel))
private theorem p42409 : Nat.Prime 42409 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7264152793 : Nat.Prime 7264152793 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (13, 1), (61, 1), (42409, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p42409 .nil))))) (by decide +kernel)
private theorem p20773 : Nat.Prime 20773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p6688907 : Nat.Prime 6688907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (20773, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p20773 .nil)))) (by decide +kernel)
private theorem p7264153003 : Nat.Prime 7264153003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (181, 1), (6688907, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p6688907 .nil)))) (by decide +kernel)
private theorem row21306 : Covered 21306 21307 :=
  one (certified_pair (j:=21306) (d:=105) p7264152793 p7264153003 (by decide +kernel))
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p22133 : Nat.Prime 22133 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (503, 1)]) (.cons p2 (.cons p11 (.cons p503 .nil))) (by decide +kernel)
private theorem p44267 : Nat.Prime 44267 :=
  certified_prime (a:=2) (f:=[(2, 1), (22133, 1)]) (.cons p2 (.cons p22133 .nil)) (by decide +kernel)
private theorem p7264834439 : Nat.Prime 7264834439 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (31, 1), (2647, 1), (44267, 1)]) (.cons p2 (.cons p31 (.cons p2647 (.cons p44267 .nil)))) (by decide +kernel)
private theorem p17957 : Nat.Prime 17957 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 2)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p969679 : Nat.Prime 969679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17957, 1)]) (.cons p2 (.cons p3 (.cons p17957 .nil))) (by decide +kernel)
private theorem p7264835069 : Nat.Prime 7264835069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1873, 1), (969679, 1)]) (.cons p2 (.cons p1873 (.cons p969679 .nil))) (by decide +kernel)
private theorem row21307 : Covered 21307 21308 :=
  one (certified_pair (j:=21307) (d:=315) p7264834439 p7264835069 (by decide +kernel))
private theorem p47807 : Nat.Prime 47807 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p53 .nil)))) (by decide +kernel)
private theorem p7265516633 : Nat.Prime 7265516633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 2), (157, 1), (47807, 1)]) (.cons p2 (.cons p11 (.cons p157 (.cons p47807 .nil)))) (by decide +kernel)
private theorem p8377 : Nat.Prime 8377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p50263 : Nat.Prime 50263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8377, 1)]) (.cons p2 (.cons p3 (.cons p8377 .nil))) (by decide +kernel)
private theorem p7265516651 : Nat.Prime 7265516651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (7, 2), (59, 1), (50263, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p50263 .nil))))) (by decide +kernel)
private theorem row21308 : Covered 21308 21309 :=
  one (certified_pair (j:=21308) (d:=9) p7265516633 p7265516651 (by decide +kernel))
private theorem p302758249 : Nat.Prime 302758249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (613, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p613 (.cons p1583 .nil))))) (by decide +kernel)
private theorem p7266197977 : Nat.Prime 7266197977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (302758249, 1)]) (.cons p2 (.cons p3 (.cons p302758249 .nil))) (by decide +kernel)
private theorem p19937 : Nat.Prime 19937 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p89 .nil))) (by decide +kernel)
private theorem p7266199147 : Nat.Prime 7266199147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (23, 1), (139, 1), (19937, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p139 (.cons p19937 .nil)))))) (by decide +kernel)
private theorem row21309 : Covered 21309 21310 :=
  one (certified_pair (j:=21309) (d:=585) p7266197977 p7266199147 (by decide +kernel))
private theorem p30529 : Nat.Prime 30529 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p125291017 : Nat.Prime 125291017 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (19, 1), (30529, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p30529 .nil)))) (by decide +kernel)
private theorem p7266878987 : Nat.Prime 7266878987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (125291017, 1)]) (.cons p2 (.cons p29 (.cons p125291017 .nil))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p185569 : Nat.Prime 185569 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (1933, 1)]) (.cons p2 (.cons p3 (.cons p1933 .nil))) (by decide +kernel)
private theorem p7266882041 : Nat.Prime 7266882041 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (89, 1), (185569, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 (.cons p185569 .nil))))) (by decide +kernel)
private theorem row21310 : Covered 21310 21311 :=
  one (certified_pair (j:=21310) (d:=1527) p7266878987 p7266882041 (by decide +kernel))
private theorem p7673 : Nat.Prime 7673 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p137 .nil))) (by decide +kernel)
private theorem p2071711 : Nat.Prime 2071711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7673 .nil)))) (by decide +kernel)
private theorem p7267562189 : Nat.Prime 7267562189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (877, 1), (2071711, 1)]) (.cons p2 (.cons p877 (.cons p2071711 .nil))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p17900401 : Nat.Prime 17900401 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2), (7, 1), (2131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2131 .nil))))) (by decide +kernel)
private theorem p7267562807 : Nat.Prime 7267562807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (17900401, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p17900401 .nil)))) (by decide +kernel)
private theorem row21311 : Covered 21311 21312 :=
  one (certified_pair (j:=21311) (d:=309) p7267562189 p7267562807 (by decide +kernel))
private theorem p15923 : Nat.Prime 15923 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (419, 1)]) (.cons p2 (.cons p19 (.cons p419 .nil))) (by decide +kernel)
private theorem p7268244427 : Nat.Prime 7268244427 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 3), (79, 1), (107, 1), (15923, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p107 (.cons p15923 .nil))))) (by decide +kernel)
private theorem p712573 : Nat.Prime 712573 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p499 .nil))))) (by decide +kernel)
private theorem p7268244601 : Nat.Prime 7268244601 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (17, 1), (712573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p712573 .nil))))) (by decide +kernel)
private theorem row21312 : Covered 21312 21313 :=
  one (certified_pair (j:=21312) (d:=87) p7268244427 p7268244601 (by decide +kernel))
private theorem p1817231593 : Nat.Prime 1817231593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (17, 1), (19, 1), (101, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 (.cons p101 (.cons p211 .nil))))))) (by decide +kernel)
private theorem p7268926373 : Nat.Prime 7268926373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1817231593, 1)]) (.cons p2 (.cons p1817231593 .nil)) (by decide +kernel)
private theorem p409517 : Nat.Prime 409517 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (2767, 1)]) (.cons p2 (.cons p37 (.cons p2767 .nil))) (by decide +kernel)
private theorem p7268926751 : Nat.Prime 7268926751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 3), (71, 1), (409517, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p409517 .nil)))) (by decide +kernel)
private theorem row21313 : Covered 21313 21314 :=
  one (certified_pair (j:=21313) (d:=189) p7268926373 p7268926751 (by decide +kernel))
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p40903 : Nat.Prime 40903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p401 .nil)))) (by decide +kernel)
private theorem p3634804193 : Nat.Prime 3634804193 :=
  certified_prime (a:=3) (f:=[(2, 5), (2777, 1), (40903, 1)]) (.cons p2 (.cons p2777 (.cons p40903 .nil))) (by decide +kernel)
private theorem p7269608387 : Nat.Prime 7269608387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3634804193, 1)]) (.cons p2 (.cons p3634804193 .nil)) (by decide +kernel)
private theorem p7269608897 : Nat.Prime 7269608897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (11, 1), (23, 1), (43, 1), (53, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p43 (.cons p53 (.cons p197 .nil)))))) (by decide +kernel)
private theorem row21314 : Covered 21314 21315 :=
  one (certified_pair (j:=21314) (d:=255) p7269608387 p7269608897 (by decide +kernel))
private theorem p6883 : Nat.Prime 6883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p41299 : Nat.Prime 41299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6883, 1)]) (.cons p2 (.cons p3 (.cons p6883 .nil))) (by decide +kernel)
private theorem p495589 : Nat.Prime 495589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41299, 1)]) (.cons p2 (.cons p3 (.cons p41299 .nil))) (by decide +kernel)
private theorem p7270290631 : Nat.Prime 7270290631 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (163, 1), (495589, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p495589 .nil))))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p63467 : Nat.Prime 63467 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (2441, 1)]) (.cons p2 (.cons p13 (.cons p2441 .nil))) (by decide +kernel)
private theorem p380803 : Nat.Prime 380803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (63467, 1)]) (.cons p2 (.cons p3 (.cons p63467 .nil))) (by decide +kernel)
private theorem p7270290877 : Nat.Prime 7270290877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (43, 1), (380803, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 (.cons p380803 .nil))))) (by decide +kernel)
private theorem row21315 : Covered 21315 21316 :=
  one (certified_pair (j:=21315) (d:=123) p7270290631 p7270290877 (by decide +kernel))
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p68594083 : Nat.Prime 68594083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (263, 1), (2557, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p263 (.cons p2557 .nil))))) (by decide +kernel)
private theorem p7270972799 : Nat.Prime 7270972799 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (53, 1), (68594083, 1)]) (.cons p2 (.cons p53 (.cons p68594083 .nil))) (by decide +kernel)
private theorem p170953 : Nat.Prime 170953 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p419 .nil)))) (by decide +kernel)
private theorem p7270972997 : Nat.Prime 7270972997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 3), (31, 1), (170953, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p170953 .nil)))) (by decide +kernel)
private theorem row21316 : Covered 21316 21317 :=
  one (certified_pair (j:=21316) (d:=99) p7270972799 p7270972997 (by decide +kernel))
private theorem p8527 : Nat.Prime 8527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p727165507 : Nat.Prime 727165507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (233, 1), (8527, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p233 (.cons p8527 .nil))))) (by decide +kernel)
private theorem p7271655071 : Nat.Prime 7271655071 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (727165507, 1)]) (.cons p2 (.cons p5 (.cons p727165507 .nil))) (by decide +kernel)
private theorem p6091 : Nat.Prime 6091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p7271655077 : Nat.Prime 7271655077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (6091, 2)]) (.cons p2 (.cons p7 (.cons p6091 .nil))) (by decide +kernel)
private theorem row21317 : Covered 21317 21318 :=
  one (certified_pair (j:=21317) (d:=3) p7271655071 p7271655077 (by decide +kernel))
private theorem p1346729 : Nat.Prime 1346729 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (2371, 1)]) (.cons p2 (.cons p71 (.cons p2371 .nil))) (by decide +kernel)
private theorem p24241123 : Nat.Prime 24241123 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1346729, 1)]) (.cons p2 (.cons p3 (.cons p1346729 .nil))) (by decide +kernel)
private theorem p7272336901 : Nat.Prime 7272336901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (24241123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24241123 .nil)))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p66791 : Nat.Prime 66791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6679, 1)]) (.cons p2 (.cons p5 (.cons p6679 .nil))) (by decide +kernel)
private theorem p7272337663 : Nat.Prime 7272337663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (23, 1), (263, 1), (66791, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p263 (.cons p66791 .nil))))) (by decide +kernel)
private theorem row21318 : Covered 21318 21319 :=
  one (certified_pair (j:=21318) (d:=381) p7272336901 p7272337663 (by decide +kernel))
private theorem p10663 : Nat.Prime 10663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p454563691 : Nat.Prime 454563691 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (29, 1), (10663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p10663 .nil)))))) (by decide +kernel)
private theorem p7273019057 : Nat.Prime 7273019057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (454563691, 1)]) (.cons p2 (.cons p454563691 .nil)) (by decide +kernel)
private theorem p5647 : Nat.Prime 5647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p941 .nil))) (by decide +kernel)
private theorem p33362477 : Nat.Prime 33362477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (211, 1), (5647, 1)]) (.cons p2 (.cons p7 (.cons p211 (.cons p5647 .nil)))) (by decide +kernel)
private theorem p7273019987 : Nat.Prime 7273019987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (109, 1), (33362477, 1)]) (.cons p2 (.cons p109 (.cons p33362477 .nil))) (by decide +kernel)
private theorem row21319 : Covered 21319 21320 :=
  one (certified_pair (j:=21319) (d:=465) p7273019057 p7273019987 (by decide +kernel))
private theorem p2064047 : Nat.Prime 2064047 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1), (1873, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p1873 .nil)))) (by decide +kernel)
private theorem p7273701629 : Nat.Prime 7273701629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (881, 1), (2064047, 1)]) (.cons p2 (.cons p881 (.cons p2064047 .nil))) (by decide +kernel)
private theorem p46769 : Nat.Prime 46769 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (79, 1)]) (.cons p2 (.cons p37 (.cons p79 .nil))) (by decide +kernel)
private theorem p3636850979 : Nat.Prime 3636850979 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (659, 1), (46769, 1)]) (.cons p2 (.cons p59 (.cons p659 (.cons p46769 .nil)))) (by decide +kernel)
private theorem p7273701959 : Nat.Prime 7273701959 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (3636850979, 1)]) (.cons p2 (.cons p3636850979 .nil)) (by decide +kernel)
private theorem row21320 : Covered 21320 21321 :=
  one (certified_pair (j:=21320) (d:=165) p7273701629 p7273701959 (by decide +kernel))
private theorem p202471 : Nat.Prime 202471 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p397 .nil))))) (by decide +kernel)
private theorem p1214827 : Nat.Prime 1214827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (202471, 1)]) (.cons p2 (.cons p3 (.cons p202471 .nil))) (by decide +kernel)
private theorem p7274384077 : Nat.Prime 7274384077 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (499, 1), (1214827, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p1214827 .nil)))) (by decide +kernel)
private theorem p3545021 : Nat.Prime 3545021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 2), (491, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p491 .nil)))) (by decide +kernel)
private theorem p7090043 : Nat.Prime 7090043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3545021, 1)]) (.cons p2 (.cons p3545021 .nil)) (by decide +kernel)
private theorem p7274384119 : Nat.Prime 7274384119 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (19, 1), (7090043, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p7090043 .nil)))) (by decide +kernel)
private theorem row21321 : Covered 21321 21322 :=
  one (certified_pair (j:=21321) (d:=21) p7274384077 p7274384119 (by decide +kernel))
private theorem p38677 : Nat.Prime 38677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p293 .nil)))) (by decide +kernel)
private theorem p94049 : Nat.Prime 94049 :=
  certified_prime (a:=3) (f:=[(2, 5), (2939, 1)]) (.cons p2 (.cons p2939 .nil)) (by decide +kernel)
private theorem p7275066347 : Nat.Prime 7275066347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (38677, 1), (94049, 1)]) (.cons p2 (.cons p38677 (.cons p94049 .nil))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p7275066521 : Nat.Prime 7275066521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (2207, 1), (3583, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p2207 (.cons p3583 .nil))))) (by decide +kernel)
private theorem row21322 : Covered 21322 21323 :=
  one (certified_pair (j:=21322) (d:=87) p7275066347 p7275066521 (by decide +kernel))
private theorem p1732321 : Nat.Prime 1732321 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 3), (5, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p401 .nil)))) (by decide +kernel)
private theorem p17323211 : Nat.Prime 17323211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1732321, 1)]) (.cons p2 (.cons p5 (.cons p1732321 .nil))) (by decide +kernel)
private theorem p103939267 : Nat.Prime 103939267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17323211, 1)]) (.cons p2 (.cons p3 (.cons p17323211 .nil))) (by decide +kernel)
private theorem p7275748691 : Nat.Prime 7275748691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103939267, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103939267 .nil)))) (by decide +kernel)
private theorem p454734307 : Nat.Prime 454734307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (47, 1), (173, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p173 (.cons p239 .nil)))))) (by decide +kernel)
private theorem p7275748913 : Nat.Prime 7275748913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (454734307, 1)]) (.cons p2 (.cons p454734307 .nil)) (by decide +kernel)
private theorem row21323 : Covered 21323 21324 :=
  one (certified_pair (j:=21323) (d:=111) p7275748691 p7275748913 (by decide +kernel))
private theorem p4559167 : Nat.Prime 4559167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (53, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p59 .nil)))) (by decide +kernel)
private theorem p7276430533 : Nat.Prime 7276430533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (4559167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p4559167 .nil))))) (by decide +kernel)
private theorem p108377 : Nat.Prime 108377 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p80849243 : Nat.Prime 80849243 :=
  certified_prime (a:=2) (f:=[(2, 1), (373, 1), (108377, 1)]) (.cons p2 (.cons p373 (.cons p108377 .nil))) (by decide +kernel)
private theorem p7276431871 : Nat.Prime 7276431871 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (80849243, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p80849243 .nil)))) (by decide +kernel)
private theorem row21324 : Covered 21324 21325 :=
  one (certified_pair (j:=21324) (d:=669) p7276430533 p7276431871 (by decide +kernel))
private theorem p6863 : Nat.Prime 6863 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p47 (.cons p73 .nil))) (by decide +kernel)
private theorem p53017 : Nat.Prime 53017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (47, 2)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p7277113421 : Nat.Prime 7277113421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (6863, 1), (53017, 1)]) (.cons p2 (.cons p5 (.cons p6863 (.cons p53017 .nil)))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p3638556923 : Nat.Prime 3638556923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (167, 1), (10883, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p167 (.cons p10883 .nil)))))) (by decide +kernel)
private theorem p7277113847 : Nat.Prime 7277113847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3638556923, 1)]) (.cons p2 (.cons p3638556923 .nil)) (by decide +kernel)
private theorem row21325 : Covered 21325 21326 :=
  one (certified_pair (j:=21325) (d:=213) p7277113421 p7277113847 (by decide +kernel))
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7277796023 : Nat.Prime 7277796023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (4339, 1), (5209, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p4339 (.cons p5209 .nil))))) (by decide +kernel)
private theorem p50417 : Nat.Prime 50417 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (137, 1)]) (.cons p2 (.cons p23 (.cons p137 .nil))) (by decide +kernel)
private theorem p5243369 : Nat.Prime 5243369 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (50417, 1)]) (.cons p2 (.cons p13 (.cons p50417 .nil))) (by decide +kernel)
private theorem p7277796173 : Nat.Prime 7277796173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (347, 1), (5243369, 1)]) (.cons p2 (.cons p347 (.cons p5243369 .nil))) (by decide +kernel)
private theorem row21326 : Covered 21326 21327 :=
  one (certified_pair (j:=21326) (d:=75) p7277796023 p7277796173 (by decide +kernel))
private theorem p8053 : Nat.Prime 8053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8861 : Nat.Prime 8861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p443 .nil))) (by decide +kernel)
private theorem p7278478567 : Nat.Prime 7278478567 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (8053, 1), (8861, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p8053 (.cons p8861 .nil))))) (by decide +kernel)
private theorem p2475673 : Nat.Prime 2475673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (3557, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p3557 .nil)))) (by decide +kernel)
private theorem p7278478621 : Nat.Prime 7278478621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (2475673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2475673 .nil))))) (by decide +kernel)
private theorem row21327 : Covered 21327 21328 :=
  one (certified_pair (j:=21327) (d:=27) p7278478567 p7278478621 (by decide +kernel))
private theorem p221453 : Nat.Prime 221453 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p719 .nil)))) (by decide +kernel)
private theorem p7279160111 : Nat.Prime 7279160111 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (19, 1), (173, 1), (221453, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p173 (.cons p221453 .nil))))) (by decide +kernel)
private theorem p16267 : Nat.Prime 16267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p2711 .nil))) (by decide +kernel)
private theorem p1464031 : Nat.Prime 1464031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (16267, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16267 .nil)))) (by decide +kernel)
private theorem p7279162133 : Nat.Prime 7279162133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (113, 1), (1464031, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p1464031 .nil)))) (by decide +kernel)
private theorem row21328 : Covered 21328 21329 :=
  one (certified_pair (j:=21328) (d:=1011) p7279160111 p7279162133 (by decide +kernel))
private theorem p26568769 : Nat.Prime 26568769 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (71, 1), (1949, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1949 .nil)))) (by decide +kernel)
private theorem p7279842707 : Nat.Prime 7279842707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (137, 1), (26568769, 1)]) (.cons p2 (.cons p137 (.cons p26568769 .nil))) (by decide +kernel)
private theorem p64998613 : Nat.Prime 64998613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (7, 1), (41, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p233 .nil))))) (by decide +kernel)
private theorem p7279844657 : Nat.Prime 7279844657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (64998613, 1)]) (.cons p2 (.cons p7 (.cons p64998613 .nil))) (by decide +kernel)
private theorem row21329 : Covered 21329 21330 :=
  one (certified_pair (j:=21329) (d:=975) p7279842707 p7279844657 (by decide +kernel))
private theorem p41681 : Nat.Prime 41681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (521, 1)]) (.cons p2 (.cons p5 (.cons p521 .nil))) (by decide +kernel)
private theorem p333449 : Nat.Prime 333449 :=
  certified_prime (a:=3) (f:=[(2, 3), (41681, 1)]) (.cons p2 (.cons p41681 .nil)) (by decide +kernel)
private theorem p7280525467 : Nat.Prime 7280525467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (1213, 1), (333449, 1)]) (.cons p2 (.cons p3 (.cons p1213 (.cons p333449 .nil)))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p60671059 : Nat.Prime 60671059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (727, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p727 (.cons p1987 .nil))))) (by decide +kernel)
private theorem p7280527081 : Nat.Prime 7280527081 :=
  certified_prime_with_fuel (fuel:=33) (a:=61) (f:=[(2, 3), (3, 1), (5, 1), (60671059, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p60671059 .nil)))) (by decide +kernel)
private theorem row21330 : Covered 21330 21331 :=
  one (certified_pair (j:=21330) (d:=807) p7280525467 p7280527081 (by decide +kernel))
private theorem p4418209 : Nat.Prime 4418209 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (23, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p7281208433 : Nat.Prime 7281208433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (103, 1), (4418209, 1)]) (.cons p2 (.cons p103 (.cons p4418209 .nil))) (by decide +kernel)
private theorem p85837 : Nat.Prime 85837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p311 .nil)))) (by decide +kernel)
private theorem p7281209363 : Nat.Prime 7281209363 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (73, 1), (83, 1), (85837, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p83 (.cons p85837 .nil))))) (by decide +kernel)
private theorem row21331 : Covered 21331 21332 :=
  one (certified_pair (j:=21331) (d:=465) p7281208433 p7281209363 (by decide +kernel))
private theorem p15298091 : Nat.Prime 15298091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (311, 1), (4919, 1)]) (.cons p2 (.cons p5 (.cons p311 (.cons p4919 .nil)))) (by decide +kernel)
private theorem p7281891317 : Nat.Prime 7281891317 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (7, 1), (17, 1), (15298091, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p15298091 .nil)))) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p2326483 : Nat.Prime 2326483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (4787, 1)]) (.cons p2 (.cons p3 (.cons p4787 .nil))) (by decide +kernel)
private theorem p7281891791 : Nat.Prime 7281891791 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (313, 1), (2326483, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p2326483 .nil)))) (by decide +kernel)
private theorem row21332 : Covered 21332 21333 :=
  one (certified_pair (j:=21332) (d:=237) p7281891317 p7281891791 (by decide +kernel))
private theorem p102931 : Nat.Prime 102931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p73 .nil))))) (by decide +kernel)
private theorem p7282574113 : Nat.Prime 7282574113 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (67, 1), (102931, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p102931 .nil))))) (by decide +kernel)
private theorem p189947 : Nat.Prime 189947 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (1301, 1)]) (.cons p2 (.cons p73 (.cons p1301 .nil))) (by decide +kernel)
private theorem p1139683 : Nat.Prime 1139683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (189947, 1)]) (.cons p2 (.cons p3 (.cons p189947 .nil))) (by decide +kernel)
private theorem p7282574371 : Nat.Prime 7282574371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (71, 1), (1139683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p1139683 .nil))))) (by decide +kernel)
private theorem row21333 : Covered 21333 21334 :=
  one (certified_pair (j:=21333) (d:=129) p7282574113 p7282574371 (by decide +kernel))
private theorem p14863789 : Nat.Prime 14863789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (37, 1), (11159, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p11159 .nil)))) (by decide +kernel)
private theorem p7283256611 : Nat.Prime 7283256611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (14863789, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p14863789 .nil)))) (by decide +kernel)
private theorem p227601791 : Nat.Prime 227601791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (163, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p163 (.cons p467 .nil)))))) (by decide +kernel)
private theorem p7283257313 : Nat.Prime 7283257313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (227601791, 1)]) (.cons p2 (.cons p227601791 .nil)) (by decide +kernel)
private theorem row21334 : Covered 21334 21335 :=
  one (certified_pair (j:=21334) (d:=351) p7283256611 p7283257313 (by decide +kernel))
private theorem p805033 : Nat.Prime 805033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (3727, 1)]) (.cons p2 (.cons p3 (.cons p3727 .nil))) (by decide +kernel)
private theorem p9660397 : Nat.Prime 9660397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (805033, 1)]) (.cons p2 (.cons p3 (.cons p805033 .nil))) (by decide +kernel)
private theorem p7283939339 : Nat.Prime 7283939339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (9660397, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p9660397 .nil)))) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p30763 : Nat.Prime 30763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1709, 1)]) (.cons p2 (.cons p3 (.cons p1709 .nil))) (by decide +kernel)
private theorem p7283940089 : Nat.Prime 7283940089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (1741, 1), (30763, 1)]) (.cons p2 (.cons p17 (.cons p1741 (.cons p30763 .nil)))) (by decide +kernel)
private theorem row21335 : Covered 21335 21336 :=
  one (certified_pair (j:=21335) (d:=375) p7283939339 p7283940089 (by decide +kernel))
private theorem p384697 : Nat.Prime 384697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 .nil)))) (by decide +kernel)
private theorem p7284622393 : Nat.Prime 7284622393 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (263, 1), (384697, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p384697 .nil)))) (by decide +kernel)
private theorem p8093 : Nat.Prime 8093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p7284622603 : Nat.Prime 7284622603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (3659, 1), (8093, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3659 (.cons p8093 .nil))))) (by decide +kernel)
private theorem row21336 : Covered 21336 21337 :=
  one (certified_pair (j:=21336) (d:=105) p7284622393 p7284622603 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7285305281 : Nat.Prime 7285305281 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 6), (5, 1), (11, 1), (19, 1), (97, 1), (1123, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p97 (.cons p1123 .nil)))))) (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p331150243 : Nat.Prime 331150243 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (17, 1), (977, 1), (3323, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p977 (.cons p3323 .nil))))) (by decide +kernel)
private theorem p7285305347 : Nat.Prime 7285305347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (331150243, 1)]) (.cons p2 (.cons p11 (.cons p331150243 .nil))) (by decide +kernel)
private theorem row21337 : Covered 21337 21338 :=
  one (certified_pair (j:=21337) (d:=33) p7285305281 p7285305347 (by decide +kernel))
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8963 : Nat.Prime 8963 :=
  certified_prime (a:=2) (f:=[(2, 1), (4481, 1)]) (.cons p2 (.cons p4481 .nil)) (by decide +kernel)
private theorem p9536633 : Nat.Prime 9536633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (8963, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p8963 .nil)))) (by decide +kernel)
private theorem p7285987613 : Nat.Prime 7285987613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (191, 1), (9536633, 1)]) (.cons p2 (.cons p191 (.cons p9536633 .nil))) (by decide +kernel)
private theorem p7285988711 : Nat.Prime 7285988711 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (29, 1), (1321, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p19 (.cons p29 (.cons p1321 .nil)))))))) (by decide +kernel)
private theorem row21338 : Covered 21338 21339 :=
  one (certified_pair (j:=21338) (d:=549) p7285987613 p7285988711 (by decide +kernel))
private theorem p28915361 : Nat.Prime 28915361 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (127, 1), (1423, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p7286670973 : Nat.Prime 7286670973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (28915361, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p28915361 .nil)))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p4283 : Nat.Prime 4283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2141, 1)]) (.cons p2 (.cons p2141 .nil)) (by decide +kernel)
private theorem p2269991 : Nat.Prime 2269991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (53, 1), (4283, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p4283 .nil)))) (by decide +kernel)
private theorem p7286671111 : Nat.Prime 7286671111 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (107, 1), (2269991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p2269991 .nil))))) (by decide +kernel)
private theorem row21339 : Covered 21339 21340 :=
  one (certified_pair (j:=21339) (d:=69) p7286670973 p7286671111 (by decide +kernel))
private theorem p36761 : Nat.Prime 36761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (919, 1)]) (.cons p2 (.cons p5 (.cons p919 .nil))) (by decide +kernel)
private theorem p49559 : Nat.Prime 49559 :=
  certified_prime (a:=11) (f:=[(2, 1), (71, 1), (349, 1)]) (.cons p2 (.cons p71 (.cons p349 .nil))) (by decide +kernel)
private theorem p7287353597 : Nat.Prime 7287353597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (36761, 1), (49559, 1)]) (.cons p2 (.cons p36761 (.cons p49559 .nil))) (by decide +kernel)
private theorem p158077 : Nat.Prime 158077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (4391, 1)]) (.cons p2 (.cons p3 (.cons p4391 .nil))) (by decide +kernel)
private theorem p1580771 : Nat.Prime 1580771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (158077, 1)]) (.cons p2 (.cons p5 (.cons p158077 .nil))) (by decide +kernel)
private theorem p7287354311 : Nat.Prime 7287354311 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (461, 1), (1580771, 1)]) (.cons p2 (.cons p5 (.cons p461 (.cons p1580771 .nil)))) (by decide +kernel)
private theorem row21340 : Covered 21340 21341 :=
  one (certified_pair (j:=21340) (d:=357) p7287353597 p7287354311 (by decide +kernel))
private theorem p3752851 : Nat.Prime 3752851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (127, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p197 .nil))))) (by decide +kernel)
private theorem p7288036643 : Nat.Prime 7288036643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (971, 1), (3752851, 1)]) (.cons p2 (.cons p971 (.cons p3752851 .nil))) (by decide +kernel)
private theorem p16657 : Nat.Prime 16657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p7288037153 : Nat.Prime 7288037153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 2), (113, 1), (16657, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p16657 .nil)))) (by decide +kernel)
private theorem row21341 : Covered 21341 21342 :=
  one (certified_pair (j:=21341) (d:=255) p7288036643 p7288037153 (by decide +kernel))
private theorem p3374407 : Nat.Prime 3374407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (79, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p113 .nil))))) (by decide +kernel)
private theorem p13497629 : Nat.Prime 13497629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3374407, 1)]) (.cons p2 (.cons p3374407 .nil)) (by decide +kernel)
private theorem p1214786611 : Nat.Prime 1214786611 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (13497629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13497629 .nil)))) (by decide +kernel)
private theorem p7288719667 : Nat.Prime 7288719667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1214786611, 1)]) (.cons p2 (.cons p3 (.cons p1214786611 .nil))) (by decide +kernel)
private theorem p35729 : Nat.Prime 35729 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1786451 : Nat.Prime 1786451 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (35729, 1)]) (.cons p2 (.cons p5 (.cons p35729 .nil))) (by decide +kernel)
private theorem p7288720081 : Nat.Prime 7288720081 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (1786451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1786451 .nil))))) (by decide +kernel)
private theorem row21342 : Covered 21342 21343 :=
  one (certified_pair (j:=21342) (d:=207) p7288719667 p7288720081 (by decide +kernel))
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p162601 : Nat.Prime 162601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 .nil)))) (by decide +kernel)
private theorem p7289402831 : Nat.Prime 7289402831 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (4483, 1), (162601, 1)]) (.cons p2 (.cons p5 (.cons p4483 (.cons p162601 .nil)))) (by decide +kernel)
private theorem p15823 : Nat.Prime 15823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p16453 : Nat.Prime 16453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p7289402933 : Nat.Prime 7289402933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (15823, 1), (16453, 1)]) (.cons p2 (.cons p7 (.cons p15823 (.cons p16453 .nil)))) (by decide +kernel)
private theorem row21343 : Covered 21343 21344 :=
  one (certified_pair (j:=21343) (d:=51) p7289402831 p7289402933 (by decide +kernel))
private theorem p12190777 : Nat.Prime 12190777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (41, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p953 .nil))))) (by decide +kernel)
private theorem p7290084647 : Nat.Prime 7290084647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (12190777, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p12190777 .nil)))) (by decide +kernel)
private theorem p31151 : Nat.Prime 31151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p1308343 : Nat.Prime 1308343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31151 .nil)))) (by decide +kernel)
private theorem p7290087197 : Nat.Prime 7290087197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (199, 1), (1308343, 1)]) (.cons p2 (.cons p7 (.cons p199 (.cons p1308343 .nil)))) (by decide +kernel)
private theorem row21344 : Covered 21344 21345 :=
  one (certified_pair (j:=21344) (d:=1275) p7290084647 p7290087197 (by decide +kernel))
private theorem p27653 : Nat.Prime 27653 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (223, 1)]) (.cons p2 (.cons p31 (.cons p223 .nil))) (by decide +kernel)
private theorem p7290768757 : Nat.Prime 7290768757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (127, 1), (173, 1), (27653, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p173 (.cons p27653 .nil))))) (by decide +kernel)
private theorem p36343 : Nat.Prime 36343 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 3), (673, 1)]) (.cons p2 (.cons p3 (.cons p673 .nil))) (by decide +kernel)
private theorem p7290769231 : Nat.Prime 7290769231 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (743, 1), (36343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p743 (.cons p36343 .nil))))) (by decide +kernel)
private theorem row21345 : Covered 21345 21346 :=
  one (certified_pair (j:=21345) (d:=237) p7290768757 p7290769231 (by decide +kernel))
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p65102249 : Nat.Prime 65102249 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (157, 1), (3049, 1)]) (.cons p2 (.cons p17 (.cons p157 (.cons p3049 .nil)))) (by decide +kernel)
private theorem p911431487 : Nat.Prime 911431487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (65102249, 1)]) (.cons p2 (.cons p7 (.cons p65102249 .nil))) (by decide +kernel)
private theorem p7291451897 : Nat.Prime 7291451897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (911431487, 1)]) (.cons p2 (.cons p911431487 .nil)) (by decide +kernel)
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p2620939 : Nat.Prime 2620939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1), (4241, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p4241 .nil)))) (by decide +kernel)
private theorem p7291452299 : Nat.Prime 7291452299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (107, 1), (2620939, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p2620939 .nil)))) (by decide +kernel)
private theorem row21346 : Covered 21346 21347 :=
  one (certified_pair (j:=21346) (d:=201) p7291451897 p7291452299 (by decide +kernel))
private theorem p13477 : Nat.Prime 13477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p1123 .nil))) (by decide +kernel)
private theorem p729213517 : Nat.Prime 729213517 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 4), (167, 1), (13477, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p13477 .nil)))) (by decide +kernel)
private theorem p7292135171 : Nat.Prime 7292135171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (729213517, 1)]) (.cons p2 (.cons p5 (.cons p729213517 .nil))) (by decide +kernel)
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p56969807 : Nat.Prime 56969807 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (137, 1), (3923, 1)]) (.cons p2 (.cons p53 (.cons p137 (.cons p3923 .nil)))) (by decide +kernel)
private theorem p7292135297 : Nat.Prime 7292135297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (56969807, 1)]) (.cons p2 (.cons p56969807 .nil)) (by decide +kernel)
private theorem row21347 : Covered 21347 21348 :=
  one (certified_pair (j:=21347) (d:=63) p7292135171 p7292135297 (by decide +kernel))
private theorem p7292818021 : Nat.Prime 7292818021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (53, 1), (983, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p983 (.cons p2333 .nil)))))) (by decide +kernel)
private theorem p114451 : Nat.Prime 114451 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p109 .nil))))) (by decide +kernel)
private theorem p6867061 : Nat.Prime 6867061 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (114451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p114451 .nil)))) (by decide +kernel)
private theorem p7292818783 : Nat.Prime 7292818783 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (59, 1), (6867061, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p6867061 .nil)))) (by decide +kernel)
private theorem row21348 : Covered 21348 21349 :=
  one (certified_pair (j:=21348) (d:=381) p7292818021 p7292818783 (by decide +kernel))
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p26048219 : Nat.Prime 26048219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (389, 1), (4783, 1)]) (.cons p2 (.cons p7 (.cons p389 (.cons p4783 .nil)))) (by decide +kernel)
private theorem p3646750661 : Nat.Prime 3646750661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (26048219, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p26048219 .nil)))) (by decide +kernel)
private theorem p7293501323 : Nat.Prime 7293501323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3646750661, 1)]) (.cons p2 (.cons p3646750661 .nil)) (by decide +kernel)
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p10007 : Nat.Prime 10007 :=
  certified_prime (a:=5) (f:=[(2, 1), (5003, 1)]) (.cons p2 (.cons p5003 .nil)) (by decide +kernel)
private theorem p7293501881 : Nat.Prime 7293501881 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (19, 1), (137, 1), (10007, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p137 (.cons p10007 .nil)))))) (by decide +kernel)
private theorem row21349 : Covered 21349 21350 :=
  one (certified_pair (j:=21349) (d:=279) p7293501323 p7293501881 (by decide +kernel))
private theorem p99563 : Nat.Prime 99563 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (743, 1)]) (.cons p2 (.cons p67 (.cons p743 .nil))) (by decide +kernel)
private theorem p7294184507 : Nat.Prime 7294184507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (5233, 1), (99563, 1)]) (.cons p2 (.cons p7 (.cons p5233 (.cons p99563 .nil)))) (by decide +kernel)
private theorem p131759 : Nat.Prime 131759 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (53, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p113 .nil)))) (by decide +kernel)
private theorem p1054073 : Nat.Prime 1054073 :=
  certified_prime (a:=3) (f:=[(2, 3), (131759, 1)]) (.cons p2 (.cons p131759 .nil)) (by decide +kernel)
private theorem p7294185161 : Nat.Prime 7294185161 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (173, 1), (1054073, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p1054073 .nil)))) (by decide +kernel)
private theorem row21350 : Covered 21350 21351 :=
  one (certified_pair (j:=21350) (d:=327) p7294184507 p7294185161 (by decide +kernel))
private theorem p57895777 : Nat.Prime 57895777 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 3), (113, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p593 .nil)))) (by decide +kernel)
private theorem p7294867903 : Nat.Prime 7294867903 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (57895777, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p57895777 .nil)))) (by decide +kernel)
private theorem p190387 : Nat.Prime 190387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1511 .nil)))) (by decide +kernel)
private theorem p7294868293 : Nat.Prime 7294868293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (103, 1), (190387, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p103 (.cons p190387 .nil))))) (by decide +kernel)
private theorem row21351 : Covered 21351 21352 :=
  one (certified_pair (j:=21351) (d:=195) p7294867903 p7294868293 (by decide +kernel))
private theorem p17206489 : Nat.Prime 17206489 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (13, 1), (31, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p593 .nil))))) (by decide +kernel)
private theorem p7295551337 : Nat.Prime 7295551337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (53, 1), (17206489, 1)]) (.cons p2 (.cons p53 (.cons p17206489 .nil))) (by decide +kernel)
private theorem p184231 : Nat.Prime 184231 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p89 .nil))))) (by decide +kernel)
private theorem p2210773 : Nat.Prime 2210773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (184231, 1)]) (.cons p2 (.cons p3 (.cons p184231 .nil))) (by decide +kernel)
private theorem p13264639 : Nat.Prime 13264639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2210773, 1)]) (.cons p2 (.cons p3 (.cons p2210773 .nil))) (by decide +kernel)
private theorem p7295551451 : Nat.Prime 7295551451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (13264639, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13264639 .nil)))) (by decide +kernel)
private theorem row21352 : Covered 21352 21353 :=
  one (certified_pair (j:=21352) (d:=57) p7295551337 p7295551451 (by decide +kernel))
private theorem p32411 : Nat.Prime 32411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p463 .nil)))) (by decide +kernel)
private theorem p7296234677 : Nat.Prime 7296234677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (167, 1), (337, 1), (32411, 1)]) (.cons p2 (.cons p167 (.cons p337 (.cons p32411 .nil)))) (by decide +kernel)
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p59805203 : Nat.Prime 59805203 :=
  certified_prime (a:=2) (f:=[(2, 1), (4919, 1), (6079, 1)]) (.cons p2 (.cons p4919 (.cons p6079 .nil))) (by decide +kernel)
private theorem p7296234767 : Nat.Prime 7296234767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (61, 1), (59805203, 1)]) (.cons p2 (.cons p61 (.cons p59805203 .nil))) (by decide +kernel)
private theorem row21353 : Covered 21353 21354 :=
  one (certified_pair (j:=21353) (d:=45) p7296234677 p7296234767 (by decide +kernel))
private theorem p7296917401 : Nat.Prime 7296917401 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 4), (5, 2), (149, 1), (3023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p3023 .nil))))) (by decide +kernel)
private theorem p173736161 : Nat.Prime 173736161 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1), (101, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p101 (.cons p827 .nil))))) (by decide +kernel)
private theorem p7296918763 : Nat.Prime 7296918763 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (173736161, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173736161 .nil)))) (by decide +kernel)
private theorem row21354 : Covered 21354 21355 :=
  one (certified_pair (j:=21354) (d:=681) p7296917401 p7296918763 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7297601249 : Nat.Prime 7297601249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (691, 1), (47147, 1)]) (.cons p2 (.cons p7 (.cons p691 (.cons p47147 .nil)))) (by decide +kernel)
private theorem p32290273 : Nat.Prime 32290273 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 3), (7, 1), (19, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p281 .nil))))) (by decide +kernel)
private theorem p7297601699 : Nat.Prime 7297601699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (113, 1), (32290273, 1)]) (.cons p2 (.cons p113 (.cons p32290273 .nil))) (by decide +kernel)
private theorem row21355 : Covered 21355 21356 :=
  one (certified_pair (j:=21355) (d:=225) p7297601249 p7297601699 (by decide +kernel))
private theorem p453197 : Nat.Prime 453197 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (827, 1)]) (.cons p2 (.cons p137 (.cons p827 .nil))) (by decide +kernel)
private theorem p29911003 : Nat.Prime 29911003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (453197, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p453197 .nil)))) (by decide +kernel)
private theorem p7298284733 : Nat.Prime 7298284733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (29911003, 1)]) (.cons p2 (.cons p61 (.cons p29911003 .nil))) (by decide +kernel)
private theorem p5923 : Nat.Prime 5923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p36241 : Nat.Prime 36241 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p7298285063 : Nat.Prime 7298285063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (5923, 1), (36241, 1)]) (.cons p2 (.cons p17 (.cons p5923 (.cons p36241 .nil)))) (by decide +kernel)
private theorem row21356 : Covered 21356 21357 :=
  one (certified_pair (j:=21356) (d:=165) p7298284733 p7298285063 (by decide +kernel))
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p26539 : Nat.Prime 26539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4423, 1)]) (.cons p2 (.cons p3 (.cons p4423 .nil))) (by decide +kernel)
private theorem p1216494683 : Nat.Prime 1216494683 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (41, 1), (43, 1), (26539, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p43 (.cons p26539 .nil))))) (by decide +kernel)
private theorem p7298968099 : Nat.Prime 7298968099 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1216494683, 1)]) (.cons p2 (.cons p3 (.cons p1216494683 .nil))) (by decide +kernel)
private theorem p14033 : Nat.Prime 14033 :=
  certified_prime (a:=3) (f:=[(2, 4), (877, 1)]) (.cons p2 (.cons p877 .nil)) (by decide +kernel)
private theorem p589387 : Nat.Prime 589387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (14033, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p14033 .nil)))) (by decide +kernel)
private theorem p7298968609 : Nat.Prime 7298968609 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 5), (3, 2), (43, 1), (589387, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p589387 .nil)))) (by decide +kernel)
private theorem row21357 : Covered 21357 21358 :=
  one (certified_pair (j:=21357) (d:=255) p7298968099 p7298968609 (by decide +kernel))
private theorem p182857 : Nat.Prime 182857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p401 .nil)))) (by decide +kernel)
private theorem p364982573 : Nat.Prime 364982573 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1), (182857, 1)]) (.cons p2 (.cons p499 (.cons p182857 .nil))) (by decide +kernel)
private theorem p7299651461 : Nat.Prime 7299651461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (364982573, 1)]) (.cons p2 (.cons p5 (.cons p364982573 .nil))) (by decide +kernel)
private theorem p84879677 : Nat.Prime 84879677 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (107, 1), (691, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p107 (.cons p691 .nil))))) (by decide +kernel)
private theorem p7299652223 : Nat.Prime 7299652223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (84879677, 1)]) (.cons p2 (.cons p43 (.cons p84879677 .nil))) (by decide +kernel)
private theorem row21358 : Covered 21358 21359 :=
  one (certified_pair (j:=21358) (d:=381) p7299651461 p7299652223 (by decide +kernel))
private theorem p178877 : Nat.Prime 178877 :=
  certified_prime (a:=2) (f:=[(2, 2), (197, 1), (227, 1)]) (.cons p2 (.cons p197 (.cons p227 .nil))) (by decide +kernel)
private theorem p1073263 : Nat.Prime 1073263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (178877, 1)]) (.cons p2 (.cons p3 (.cons p178877 .nil))) (by decide +kernel)
private theorem p7300334927 : Nat.Prime 7300334927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (179, 1), (1073263, 1)]) (.cons p2 (.cons p19 (.cons p179 (.cons p1073263 .nil)))) (by decide +kernel)
private theorem p191791 : Nat.Prime 191791 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (2131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2131 .nil)))) (by decide +kernel)
private theorem p2301493 : Nat.Prime 2301493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191791, 1)]) (.cons p2 (.cons p3 (.cons p191791 .nil))) (by decide +kernel)
private theorem p7300335797 : Nat.Prime 7300335797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (61, 1), (2301493, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p2301493 .nil)))) (by decide +kernel)
private theorem row21359 : Covered 21359 21360 :=
  one (certified_pair (j:=21359) (d:=435) p7300334927 p7300335797 (by decide +kernel))
private theorem p6869 : Nat.Prime 6869 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p17 (.cons p101 .nil))) (by decide +kernel)
private theorem p7301018887 : Nat.Prime 7301018887 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (6869, 1), (25307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6869 (.cons p25307 .nil))))) (by decide +kernel)
private theorem p31153 : Nat.Prime 31153 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3925279 : Nat.Prime 3925279 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (7, 1), (31153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31153 .nil)))) (by decide +kernel)
private theorem p7301018941 : Nat.Prime 7301018941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (3925279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p3925279 .nil))))) (by decide +kernel)
private theorem row21360 : Covered 21360 21361 :=
  one (certified_pair (j:=21360) (d:=27) p7301018887 p7301018941 (by decide +kernel))
private theorem p37571 : Nat.Prime 37571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (17, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2554829 : Nat.Prime 2554829 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (37571, 1)]) (.cons p2 (.cons p17 (.cons p37571 .nil))) (by decide +kernel)
private theorem p7301701283 : Nat.Prime 7301701283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1429, 1), (2554829, 1)]) (.cons p2 (.cons p1429 (.cons p2554829 .nil))) (by decide +kernel)
private theorem p2352353 : Nat.Prime 2352353 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (53, 1), (73, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p73 .nil)))) (by decide +kernel)
private theorem p7301703713 : Nat.Prime 7301703713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (97, 1), (2352353, 1)]) (.cons p2 (.cons p97 (.cons p2352353 .nil))) (by decide +kernel)
private theorem row21361 : Covered 21361 21362 :=
  one (certified_pair (j:=21361) (d:=1215) p7301701283 p7301703713 (by decide +kernel))
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p32599937 : Nat.Prime 32599937 :=
  certified_prime (a:=3) (f:=[(2, 7), (257, 1), (991, 1)]) (.cons p2 (.cons p257 (.cons p991 .nil))) (by decide +kernel)
private theorem p7302385889 : Nat.Prime 7302385889 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (7, 1), (32599937, 1)]) (.cons p2 (.cons p7 (.cons p32599937 .nil))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4130309 : Nat.Prime 4130309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (1621, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1621 .nil)))) (by decide +kernel)
private theorem p280861013 : Nat.Prime 280861013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (4130309, 1)]) (.cons p2 (.cons p17 (.cons p4130309 .nil))) (by decide +kernel)
private theorem p7302386339 : Nat.Prime 7302386339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (280861013, 1)]) (.cons p2 (.cons p13 (.cons p280861013 .nil))) (by decide +kernel)
private theorem row21362 : Covered 21362 21363 :=
  one (certified_pair (j:=21362) (d:=225) p7302385889 p7302386339 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p88651 : Nat.Prime 88651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p7303069381 : Nat.Prime 7303069381 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (1373, 1), (88651, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1373 (.cons p88651 .nil))))) (by decide +kernel)
private theorem p9895759 : Nat.Prime 9895759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (83, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 (.cons p641 .nil))))) (by decide +kernel)
private theorem p7303070143 : Nat.Prime 7303070143 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (9895759, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p9895759 .nil)))) (by decide +kernel)
private theorem row21363 : Covered 21363 21364 :=
  one (certified_pair (j:=21363) (d:=381) p7303069381 p7303070143 (by decide +kernel))
private theorem p30948107 : Nat.Prime 30948107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (31, 1), (61, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p61 (.cons p167 .nil))))) (by decide +kernel)
private theorem p7303753253 : Nat.Prime 7303753253 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (30948107, 1)]) (.cons p2 (.cons p59 (.cons p30948107 .nil))) (by decide +kernel)
private theorem p13187 : Nat.Prime 13187 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p19 (.cons p347 .nil))) (by decide +kernel)
private theorem p4035223 : Nat.Prime 4035223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (13187, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p13187 .nil)))) (by decide +kernel)
private theorem p7303753631 : Nat.Prime 7303753631 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (181, 1), (4035223, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p4035223 .nil)))) (by decide +kernel)
private theorem row21364 : Covered 21364 21365 :=
  one (certified_pair (j:=21364) (d:=189) p7303753253 p7303753631 (by decide +kernel))
private theorem p2466049 : Nat.Prime 2466049 :=
  certified_prime (a:=14) (f:=[(2, 8), (3, 1), (13, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7304437139 : Nat.Prime 7304437139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1481, 1), (2466049, 1)]) (.cons p2 (.cons p1481 (.cons p2466049 .nil))) (by decide +kernel)
private theorem p6709 : Nat.Prime 6709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p9721 : Nat.Prime 9721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7304437169 : Nat.Prime 7304437169 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (7, 1), (6709, 1), (9721, 1)]) (.cons p2 (.cons p7 (.cons p6709 (.cons p9721 .nil)))) (by decide +kernel)
private theorem row21365 : Covered 21365 21366 :=
  one (certified_pair (j:=21365) (d:=15) p7304437139 p7304437169 (by decide +kernel))
private theorem p10146001 : Nat.Prime 10146001 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 3), (19, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p89 .nil))))) (by decide +kernel)
private theorem p60876007 : Nat.Prime 60876007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10146001, 1)]) (.cons p2 (.cons p3 (.cons p10146001 .nil))) (by decide +kernel)
private theorem p608760071 : Nat.Prime 608760071 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (60876007, 1)]) (.cons p2 (.cons p5 (.cons p60876007 .nil))) (by decide +kernel)
private theorem p7305120853 : Nat.Prime 7305120853 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (608760071, 1)]) (.cons p2 (.cons p3 (.cons p608760071 .nil))) (by decide +kernel)
private theorem p57727 : Nat.Prime 57727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1069, 1)]) (.cons p2 (.cons p3 (.cons p1069 .nil))) (by decide +kernel)
private theorem p7305120943 : Nat.Prime 7305120943 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (131, 1), (57727, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p131 (.cons p57727 .nil)))))) (by decide +kernel)
private theorem row21366 : Covered 21366 21367 :=
  one (certified_pair (j:=21366) (d:=45) p7305120853 p7305120943 (by decide +kernel))
private theorem p12611 : Nat.Prime 12611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p7305804521 : Nat.Prime 7305804521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (2069, 1), (12611, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2069 (.cons p12611 .nil))))) (by decide +kernel)
private theorem p77479 : Nat.Prime 77479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p349 .nil)))) (by decide +kernel)
private theorem p7305804827 : Nat.Prime 7305804827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47147, 1), (77479, 1)]) (.cons p2 (.cons p47147 (.cons p77479 .nil))) (by decide +kernel)
private theorem row21367 : Covered 21367 21368 :=
  one (certified_pair (j:=21367) (d:=153) p7305804521 p7305804827 (by decide +kernel))
private theorem p73721 : Nat.Prime 73721 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p97 .nil)))) (by decide +kernel)
private theorem p7306488311 : Nat.Prime 7306488311 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (53, 1), (73721, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p53 (.cons p73721 .nil)))))) (by decide +kernel)
private theorem p14969 : Nat.Prime 14969 :=
  certified_prime (a:=3) (f:=[(2, 3), (1871, 1)]) (.cons p2 (.cons p1871 .nil)) (by decide +kernel)
private theorem p122027 : Nat.Prime 122027 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p97 .nil)))) (by decide +kernel)
private theorem p7306488653 : Nat.Prime 7306488653 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (14969, 1), (122027, 1)]) (.cons p2 (.cons p14969 (.cons p122027 .nil))) (by decide +kernel)
private theorem row21368 : Covered 21368 21369 :=
  one (certified_pair (j:=21368) (d:=171) p7306488311 p7306488653 (by decide +kernel))
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p7307171857 : Nat.Prime 7307171857 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 2), (4261, 1), (11909, 1)]) (.cons p2 (.cons p3 (.cons p4261 (.cons p11909 .nil)))) (by decide +kernel)
private theorem p11527 : Nat.Prime 11527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 .nil)))) (by decide +kernel)
private theorem p105653 : Nat.Prime 105653 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (433, 1)]) (.cons p2 (.cons p61 (.cons p433 .nil))) (by decide +kernel)
private theorem p7307172787 : Nat.Prime 7307172787 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11527, 1), (105653, 1)]) (.cons p2 (.cons p3 (.cons p11527 (.cons p105653 .nil)))) (by decide +kernel)
private theorem row21369 : Covered 21369 21370 :=
  one (certified_pair (j:=21369) (d:=465) p7307171857 p7307172787 (by decide +kernel))
private theorem p30705277 : Nat.Prime 30705277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (23, 2), (691, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p691 .nil))))) (by decide +kernel)
private theorem p7307855927 : Nat.Prime 7307855927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (30705277, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p30705277 .nil)))) (by decide +kernel)
private theorem p24077 : Nat.Prime 24077 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (463, 1)]) (.cons p2 (.cons p13 (.cons p463 .nil))) (by decide +kernel)
private theorem p1348313 : Nat.Prime 1348313 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (24077, 1)]) (.cons p2 (.cons p7 (.cons p24077 .nil))) (by decide +kernel)
private theorem p7307856461 : Nat.Prime 7307856461 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (271, 1), (1348313, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p1348313 .nil)))) (by decide +kernel)
private theorem row21370 : Covered 21370 21371 :=
  one (certified_pair (j:=21370) (d:=267) p7307855927 p7307856461 (by decide +kernel))
private theorem p528991 : Nat.Prime 528991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p7308539657 : Nat.Prime 7308539657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (157, 1), (528991, 1)]) (.cons p2 (.cons p11 (.cons p157 (.cons p528991 .nil)))) (by decide +kernel)
private theorem p21622901 : Nat.Prime 21622901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (16633, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p16633 .nil)))) (by decide +kernel)
private theorem p7308540539 : Nat.Prime 7308540539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 2), (21622901, 1)]) (.cons p2 (.cons p13 (.cons p21622901 .nil))) (by decide +kernel)
private theorem row21371 : Covered 21371 21372 :=
  one (certified_pair (j:=21371) (d:=441) p7308539657 p7308540539 (by decide +kernel))
private theorem p881479 : Nat.Prime 881479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (3767, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3767 .nil)))) (by decide +kernel)
private theorem p7309223869 : Nat.Prime 7309223869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (691, 1), (881479, 1)]) (.cons p2 (.cons p3 (.cons p691 (.cons p881479 .nil)))) (by decide +kernel)
private theorem p11593 : Nat.Prime 11593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p35027 : Nat.Prime 35027 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (211, 1)]) (.cons p2 (.cons p83 (.cons p211 .nil))) (by decide +kernel)
private theorem p7309224199 : Nat.Prime 7309224199 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11593, 1), (35027, 1)]) (.cons p2 (.cons p3 (.cons p11593 (.cons p35027 .nil)))) (by decide +kernel)
private theorem row21372 : Covered 21372 21373 :=
  one (certified_pair (j:=21372) (d:=165) p7309223869 p7309224199 (by decide +kernel))
private theorem p7309906913 : Nat.Prime 7309906913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (11, 1), (757, 1), (3919, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p757 (.cons p3919 .nil))))) (by decide +kernel)
private theorem p24889 : Nat.Prime 24889 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (17, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 .nil)))) (by decide +kernel)
private theorem p746671 : Nat.Prime 746671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (24889, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24889 .nil)))) (by decide +kernel)
private theorem p7309909091 : Nat.Prime 7309909091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (89, 1), (746671, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 (.cons p746671 .nil))))) (by decide +kernel)
private theorem row21373 : Covered 21373 21374 :=
  one (certified_pair (j:=21373) (d:=1089) p7309906913 p7309909091 (by decide +kernel))
private theorem p595519 : Nat.Prime 595519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1289 .nil))))) (by decide +kernel)
private theorem p10719343 : Nat.Prime 10719343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (595519, 1)]) (.cons p2 (.cons p3 (.cons p595519 .nil))) (by decide +kernel)
private theorem p7310591927 : Nat.Prime 7310591927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (31, 1), (10719343, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p10719343 .nil)))) (by decide +kernel)
private theorem p63577 : Nat.Prime 63577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p7310592077 : Nat.Prime 7310592077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (89, 1), (63577, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p89 (.cons p63577 .nil))))) (by decide +kernel)
private theorem row21374 : Covered 21374 21375 :=
  one (certified_pair (j:=21374) (d:=75) p7310591927 p7310592077 (by decide +kernel))
private theorem p7311276001 : Nat.Prime 7311276001 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 5), (3, 3), (5, 3), (7, 1), (19, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p509 .nil)))))) (by decide +kernel)
private theorem p114203 : Nat.Prime 114203 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p179 .nil)))) (by decide +kernel)
private theorem p1218546011 : Nat.Prime 1218546011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (97, 1), (114203, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 (.cons p114203 .nil))))) (by decide +kernel)
private theorem p7311276067 : Nat.Prime 7311276067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1218546011, 1)]) (.cons p2 (.cons p3 (.cons p1218546011 .nil))) (by decide +kernel)
private theorem row21375 : Covered 21375 21376 :=
  one (certified_pair (j:=21375) (d:=33) p7311276001 p7311276067 (by decide +kernel))
private theorem p256021 : Nat.Prime 256021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p251 .nil))))) (by decide +kernel)
private theorem p261141421 : Nat.Prime 261141421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (256021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p256021 .nil))))) (by decide +kernel)
private theorem p7311959789 : Nat.Prime 7311959789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (261141421, 1)]) (.cons p2 (.cons p7 (.cons p261141421 .nil))) (by decide +kernel)
private theorem p14341 : Nat.Prime 14341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 .nil)))) (by decide +kernel)
private theorem p9350333 : Nat.Prime 9350333 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1), (14341, 1)]) (.cons p2 (.cons p163 (.cons p14341 .nil))) (by decide +kernel)
private theorem p7311960407 : Nat.Prime 7311960407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (9350333, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p9350333 .nil)))) (by decide +kernel)
private theorem row21376 : Covered 21376 21377 :=
  one (certified_pair (j:=21376) (d:=309) p7311959789 p7311960407 (by decide +kernel))
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p153911 : Nat.Prime 153911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (15391, 1)]) (.cons p2 (.cons p5 (.cons p15391 .nil))) (by decide +kernel)
private theorem p307823 : Nat.Prime 307823 :=
  certified_prime (a:=5) (f:=[(2, 1), (153911, 1)]) (.cons p2 (.cons p153911 .nil)) (by decide +kernel)
private theorem p7312643189 : Nat.Prime 7312643189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5939, 1), (307823, 1)]) (.cons p2 (.cons p5939 (.cons p307823 .nil))) (by decide +kernel)
private theorem p36943 : Nat.Prime 36943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p131 .nil)))) (by decide +kernel)
private theorem p1828161299 : Nat.Prime 1828161299 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (227, 1), (36943, 1)]) (.cons p2 (.cons p109 (.cons p227 (.cons p36943 .nil)))) (by decide +kernel)
private theorem p3656322599 : Nat.Prime 3656322599 :=
  certified_prime (a:=13) (f:=[(2, 1), (1828161299, 1)]) (.cons p2 (.cons p1828161299 .nil)) (by decide +kernel)
private theorem p7312645199 : Nat.Prime 7312645199 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3656322599, 1)]) (.cons p2 (.cons p3656322599 .nil)) (by decide +kernel)
private theorem row21377 : Covered 21377 21378 :=
  one (certified_pair (j:=21377) (d:=1005) p7312643189 p7312645199 (by decide +kernel))
private theorem p89809 : Nat.Prime 89809 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p1871 .nil))) (by decide +kernel)
private theorem p5208923 : Nat.Prime 5208923 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (89809, 1)]) (.cons p2 (.cons p29 (.cons p89809 .nil))) (by decide +kernel)
private theorem p135431999 : Nat.Prime 135431999 :=
  certified_prime (a:=17) (f:=[(2, 1), (13, 1), (5208923, 1)]) (.cons p2 (.cons p13 (.cons p5208923 .nil))) (by decide +kernel)
private theorem p7313327947 : Nat.Prime 7313327947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (135431999, 1)]) (.cons p2 (.cons p3 (.cons p135431999 .nil))) (by decide +kernel)
private theorem p5860039 : Nat.Prime 5860039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (7129, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p7129 .nil)))) (by decide +kernel)
private theorem p304722029 : Nat.Prime 304722029 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (5860039, 1)]) (.cons p2 (.cons p13 (.cons p5860039 .nil))) (by decide +kernel)
private theorem p7313328697 : Nat.Prime 7313328697 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (304722029, 1)]) (.cons p2 (.cons p3 (.cons p304722029 .nil))) (by decide +kernel)
private theorem row21378 : Covered 21378 21379 :=
  one (certified_pair (j:=21378) (d:=375) p7313327947 p7313328697 (by decide +kernel))
private theorem p7314011951 : Nat.Prime 7314011951 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 2), (7, 3), (421, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p421 (.cons p1013 .nil))))) (by decide +kernel)
private theorem p1570879 : Nat.Prime 1570879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (197, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p443 .nil)))) (by decide +kernel)
private theorem p18850549 : Nat.Prime 18850549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1570879, 1)]) (.cons p2 (.cons p3 (.cons p1570879 .nil))) (by decide +kernel)
private theorem p7314013013 : Nat.Prime 7314013013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (97, 1), (18850549, 1)]) (.cons p2 (.cons p97 (.cons p18850549 .nil))) (by decide +kernel)
private theorem row21379 : Covered 21379 21380 :=
  one (certified_pair (j:=21379) (d:=531) p7314011951 p7314013013 (by decide +kernel))
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p7314696281 : Nat.Prime 7314696281 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (97, 1), (709, 1), (2659, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p709 (.cons p2659 .nil))))) (by decide +kernel)
private theorem p84401 : Nat.Prime 84401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p7314697067 : Nat.Prime 7314697067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (2549, 1), (84401, 1)]) (.cons p2 (.cons p17 (.cons p2549 (.cons p84401 .nil)))) (by decide +kernel)
private theorem row21380 : Covered 21380 21381 :=
  one (certified_pair (j:=21380) (d:=393) p7314696281 p7314697067 (by decide +kernel))
private theorem p14251 : Nat.Prime 14251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p174175723 : Nat.Prime 174175723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (97, 1), (14251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p14251 .nil))))) (by decide +kernel)
private theorem p7315380367 : Nat.Prime 7315380367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (174175723, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p174175723 .nil)))) (by decide +kernel)
private theorem p68473 : Nat.Prime 68473 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p7315381429 : Nat.Prime 7315381429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (307, 1), (68473, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p307 (.cons p68473 .nil))))) (by decide +kernel)
private theorem row21381 : Covered 21381 21382 :=
  one (certified_pair (j:=21381) (d:=531) p7315380367 p7315381429 (by decide +kernel))
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p20099077 : Nat.Prime 20099077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (251, 1), (6673, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p6673 .nil)))) (by decide +kernel)
private theorem p7316064029 : Nat.Prime 7316064029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (20099077, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p20099077 .nil)))) (by decide +kernel)
private theorem p404113 : Nat.Prime 404113 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (8419, 1)]) (.cons p2 (.cons p3 (.cons p8419 .nil))) (by decide +kernel)
private theorem p1616453 : Nat.Prime 1616453 :=
  certified_prime (a:=2) (f:=[(2, 2), (404113, 1)]) (.cons p2 (.cons p404113 .nil)) (by decide +kernel)
private theorem p7316066279 : Nat.Prime 7316066279 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (31, 1), (73, 1), (1616453, 1)]) (.cons p2 (.cons p31 (.cons p73 (.cons p1616453 .nil)))) (by decide +kernel)
private theorem row21382 : Covered 21382 21383 :=
  one (certified_pair (j:=21382) (d:=1125) p7316064029 p7316066279 (by decide +kernel))
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p7951 : Nat.Prime 7951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p7316748731 : Nat.Prime 7316748731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (4001, 1), (7951, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p4001 (.cons p7951 .nil))))) (by decide +kernel)
private theorem p10393111 : Nat.Prime 10393111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (5, 1), (7, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p914593769 : Nat.Prime 914593769 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (10393111, 1)]) (.cons p2 (.cons p11 (.cons p10393111 .nil))) (by decide +kernel)
private theorem p7316750153 : Nat.Prime 7316750153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (914593769, 1)]) (.cons p2 (.cons p914593769 .nil)) (by decide +kernel)
private theorem row21383 : Covered 21383 21384 :=
  one (certified_pair (j:=21383) (d:=711) p7316748731 p7316750153 (by decide +kernel))
private theorem p16706467 : Nat.Prime 16706467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (193, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p193 (.cons p229 .nil))))) (by decide +kernel)
private theorem p7317432547 : Nat.Prime 7317432547 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (16706467, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p16706467 .nil)))) (by decide +kernel)
private theorem p15193 : Nat.Prime 15193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (211, 1)]) (.cons p2 (.cons p3 (.cons p211 .nil))) (by decide +kernel)
private theorem p7317434977 : Nat.Prime 7317434977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (29, 1), (173, 1), (15193, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p173 (.cons p15193 .nil))))) (by decide +kernel)
private theorem row21384 : Covered 21384 21385 :=
  one (certified_pair (j:=21384) (d:=1215) p7317432547 p7317434977 (by decide +kernel))
private theorem p731811811 : Nat.Prime 731811811 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (53, 1), (59, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p53 (.cons p59 (.cons p269 .nil))))))) (by decide +kernel)
private theorem p7318118111 : Nat.Prime 7318118111 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (731811811, 1)]) (.cons p2 (.cons p5 (.cons p731811811 .nil))) (by decide +kernel)
private theorem p42773 : Nat.Prime 42773 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 2), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p7318118117 : Nat.Prime 7318118117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (42773, 2)]) (.cons p2 (.cons p42773 .nil)) (by decide +kernel)
private theorem row21385 : Covered 21385 21386 :=
  one (certified_pair (j:=21385) (d:=3) p7318118111 p7318118117 (by decide +kernel))
private theorem p13914073 : Nat.Prime 13914073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1), (1741, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1741 .nil)))) (by decide +kernel)
private theorem p7318802399 : Nat.Prime 7318802399 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (263, 1), (13914073, 1)]) (.cons p2 (.cons p263 (.cons p13914073 .nil))) (by decide +kernel)
private theorem p37013 : Nat.Prime 37013 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (487, 1)]) (.cons p2 (.cons p19 (.cons p487 .nil))) (by decide +kernel)
private theorem p261385807 : Nat.Prime 261385807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (107, 1), (37013, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 (.cons p37013 .nil))))) (by decide +kernel)
private theorem p7318802597 : Nat.Prime 7318802597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (261385807, 1)]) (.cons p2 (.cons p7 (.cons p261385807 .nil))) (by decide +kernel)
private theorem row21386 : Covered 21386 21387 :=
  one (certified_pair (j:=21386) (d:=99) p7318802399 p7318802597 (by decide +kernel))
private theorem p7319486329 : Nat.Prime 7319486329 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (7, 2), (11, 1), (23, 1), (73, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p73 (.cons p337 .nil))))))) (by decide +kernel)
private theorem p42923 : Nat.Prime 42923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1951, 1)]) (.cons p2 (.cons p11 (.cons p1951 .nil))) (by decide +kernel)
private theorem p7319487499 : Nat.Prime 7319487499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (97, 1), (293, 1), (42923, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p293 (.cons p42923 .nil))))) (by decide +kernel)
private theorem row21387 : Covered 21387 21388 :=
  one (certified_pair (j:=21387) (d:=585) p7319486329 p7319487499 (by decide +kernel))
private theorem p17053 : Nat.Prime 17053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3660085391 : Nat.Prime 3660085391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (13, 2), (127, 1), (17053, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p127 (.cons p17053 .nil))))) (by decide +kernel)
private theorem p7320170783 : Nat.Prime 7320170783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3660085391, 1)]) (.cons p2 (.cons p3660085391 .nil)) (by decide +kernel)
private theorem p132949 : Nat.Prime 132949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1231, 1)]) (.cons p2 (.cons p3 (.cons p1231 .nil))) (by decide +kernel)
private theorem p7320171941 : Nat.Prime 7320171941 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (5, 1), (2753, 1), (132949, 1)]) (.cons p2 (.cons p5 (.cons p2753 (.cons p132949 .nil)))) (by decide +kernel)
private theorem row21388 : Covered 21388 21389 :=
  one (certified_pair (j:=21388) (d:=579) p7320170783 p7320171941 (by decide +kernel))
private theorem p11438837 : Nat.Prime 11438837 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (41, 1), (3671, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p3671 .nil)))) (by decide +kernel)
private theorem p91510697 : Nat.Prime 91510697 :=
  certified_prime (a:=3) (f:=[(2, 3), (11438837, 1)]) (.cons p2 (.cons p11438837 .nil)) (by decide +kernel)
private theorem p7320855761 : Nat.Prime 7320855761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (91510697, 1)]) (.cons p2 (.cons p5 (.cons p91510697 .nil))) (by decide +kernel)
private theorem p36571 : Nat.Prime 36571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p7320855923 : Nat.Prime 7320855923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (101, 1), (991, 1), (36571, 1)]) (.cons p2 (.cons p101 (.cons p991 (.cons p36571 .nil)))) (by decide +kernel)
private theorem row21389 : Covered 21389 21390 :=
  one (certified_pair (j:=21389) (d:=81) p7320855761 p7320855923 (by decide +kernel))
private theorem p9244369 : Nat.Prime 9244369 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 4), (7, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p7321540249 : Nat.Prime 7321540249 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 3), (3, 2), (11, 1), (9244369, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9244369 .nil)))) (by decide +kernel)
private theorem p191533 : Nat.Prime 191533 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1451 .nil)))) (by decide +kernel)
private theorem p7321540459 : Nat.Prime 7321540459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (277, 1), (191533, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p277 (.cons p191533 .nil))))) (by decide +kernel)
private theorem row21390 : Covered 21390 21391 :=
  one (certified_pair (j:=21390) (d:=105) p7321540249 p7321540459 (by decide +kernel))
private theorem p5313661 : Nat.Prime 5313661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (83, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p83 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p7322224859 : Nat.Prime 7322224859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (53, 1), (5313661, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p5313661 .nil)))) (by decide +kernel)
private theorem p70406009 : Nat.Prime 70406009 :=
  certified_prime (a:=3) (f:=[(2, 3), (739, 1), (11909, 1)]) (.cons p2 (.cons p739 (.cons p11909 .nil))) (by decide +kernel)
private theorem p7322224937 : Nat.Prime 7322224937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (70406009, 1)]) (.cons p2 (.cons p13 (.cons p70406009 .nil))) (by decide +kernel)
private theorem row21391 : Covered 21391 21392 :=
  one (certified_pair (j:=21391) (d:=39) p7322224859 p7322224937 (by decide +kernel))
private theorem p20455051 : Nat.Prime 20455051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 2), (11, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p7322908259 : Nat.Prime 7322908259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (179, 1), (20455051, 1)]) (.cons p2 (.cons p179 (.cons p20455051 .nil))) (by decide +kernel)
private theorem p152459 : Nat.Prime 152459 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (2459, 1)]) (.cons p2 (.cons p31 (.cons p2459 .nil))) (by decide +kernel)
private theorem p7322910689 : Nat.Prime 7322910689 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (19, 1), (79, 1), (152459, 1)]) (.cons p2 (.cons p19 (.cons p79 (.cons p152459 .nil)))) (by decide +kernel)
private theorem row21392 : Covered 21392 21393 :=
  one (certified_pair (j:=21392) (d:=1215) p7322908259 p7322910689 (by decide +kernel))
private theorem p34763 : Nat.Prime 34763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p191 .nil)))) (by decide +kernel)
private theorem p2294359 : Nat.Prime 2294359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (34763, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p34763 .nil)))) (by decide +kernel)
private theorem p64242053 : Nat.Prime 64242053 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2294359, 1)]) (.cons p2 (.cons p7 (.cons p2294359 .nil))) (by decide +kernel)
private theorem p7323594043 : Nat.Prime 7323594043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (64242053, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p64242053 .nil)))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p41687 : Nat.Prime 41687 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1097, 1)]) (.cons p2 (.cons p19 (.cons p1097 .nil))) (by decide +kernel)
private theorem p333497 : Nat.Prime 333497 :=
  certified_prime (a:=3) (f:=[(2, 3), (41687, 1)]) (.cons p2 (.cons p41687 .nil)) (by decide +kernel)
private theorem p7323594121 : Nat.Prime 7323594121 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (61, 1), (333497, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p333497 .nil))))) (by decide +kernel)
private theorem row21393 : Covered 21393 21394 :=
  one (certified_pair (j:=21393) (d:=39) p7323594043 p7323594121 (by decide +kernel))
private theorem p62070157 : Nat.Prime 62070157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1), (101, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p101 (.cons p397 .nil))))) (by decide +kernel)
private theorem p7324278527 : Nat.Prime 7324278527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (62070157, 1)]) (.cons p2 (.cons p59 (.cons p62070157 .nil))) (by decide +kernel)
private theorem p59233 : Nat.Prime 59233 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p617 .nil))) (by decide +kernel)
private theorem p7324278917 : Nat.Prime 7324278917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (1627, 1), (59233, 1)]) (.cons p2 (.cons p19 (.cons p1627 (.cons p59233 .nil)))) (by decide +kernel)
private theorem row21394 : Covered 21394 21395 :=
  one (certified_pair (j:=21394) (d:=195) p7324278527 p7324278917 (by decide +kernel))
private theorem p7324962989 : Nat.Prime 7324962989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (131, 1), (997, 1), (2003, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p997 (.cons p2003 .nil))))) (by decide +kernel)
private theorem p2472979 : Nat.Prime 2472979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (641, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p641 (.cons p643 .nil)))) (by decide +kernel)
private theorem p7324963799 : Nat.Prime 7324963799 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (1481, 1), (2472979, 1)]) (.cons p2 (.cons p1481 (.cons p2472979 .nil))) (by decide +kernel)
private theorem row21395 : Covered 21395 21396 :=
  one (certified_pair (j:=21395) (d:=405) p7324962989 p7324963799 (by decide +kernel))
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p7325647687 : Nat.Prime 7325647687 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (37, 2), (6067, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p6067 .nil))))) (by decide +kernel)
private theorem p268693 : Nat.Prime 268693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (22391, 1)]) (.cons p2 (.cons p3 (.cons p22391 .nil))) (by decide +kernel)
private theorem p4299089 : Nat.Prime 4299089 :=
  certified_prime (a:=3) (f:=[(2, 4), (268693, 1)]) (.cons p2 (.cons p268693 .nil)) (by decide +kernel)
private theorem p8598179 : Nat.Prime 8598179 :=
  certified_prime (a:=2) (f:=[(2, 1), (4299089, 1)]) (.cons p2 (.cons p4299089 .nil)) (by decide +kernel)
private theorem p7325648509 : Nat.Prime 7325648509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (8598179, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p8598179 .nil)))) (by decide +kernel)
private theorem row21396 : Covered 21396 21397 :=
  one (certified_pair (j:=21396) (d:=411) p7325647687 p7325648509 (by decide +kernel))
private theorem p72229 : Nat.Prime 72229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p463 .nil)))) (by decide +kernel)
private theorem p8956397 : Nat.Prime 8956397 :=
  certified_prime (a:=3) (f:=[(2, 2), (31, 1), (72229, 1)]) (.cons p2 (.cons p31 (.cons p72229 .nil))) (by decide +kernel)
private theorem p7326332747 : Nat.Prime 7326332747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (409, 1), (8956397, 1)]) (.cons p2 (.cons p409 (.cons p8956397 .nil))) (by decide +kernel)
private theorem p7326332921 : Nat.Prime 7326332921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (31, 1), (367, 1), (947, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 (.cons p367 (.cons p947 .nil)))))) (by decide +kernel)
private theorem row21397 : Covered 21397 21398 :=
  one (certified_pair (j:=21397) (d:=87) p7326332747 p7326332921 (by decide +kernel))
private theorem p64453 : Nat.Prime 64453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p131 .nil)))) (by decide +kernel)
private theorem p7327017041 : Nat.Prime 7327017041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (7, 2), (29, 1), (64453, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p64453 .nil))))) (by decide +kernel)
private theorem p3663509081 : Nat.Prime 3663509081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (41, 1), (67, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p41 (.cons p67 (.cons p433 .nil))))))) (by decide +kernel)
private theorem p7327018163 : Nat.Prime 7327018163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3663509081, 1)]) (.cons p2 (.cons p3663509081 .nil)) (by decide +kernel)
private theorem row21398 : Covered 21398 21399 :=
  one (certified_pair (j:=21398) (d:=561) p7327017041 p7327018163 (by decide +kernel))
private theorem p8141891 : Nat.Prime 8141891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (593, 1), (1373, 1)]) (.cons p2 (.cons p5 (.cons p593 (.cons p1373 .nil)))) (by decide +kernel)
private theorem p16283783 : Nat.Prime 16283783 :=
  certified_prime (a:=5) (f:=[(2, 1), (8141891, 1)]) (.cons p2 (.cons p8141891 .nil)) (by decide +kernel)
private theorem p7327702351 : Nat.Prime 7327702351 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (16283783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16283783 .nil)))) (by decide +kernel)
private theorem p16333 : Nat.Prime 16333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p7327702453 : Nat.Prime 7327702453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 3), (109, 1), (16333, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p16333 .nil))))) (by decide +kernel)
private theorem row21399 : Covered 21399 21400 :=
  one (certified_pair (j:=21399) (d:=51) p7327702351 p7327702453 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p458024191 : Nat.Prime 458024191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (823, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p823 (.cons p1427 .nil)))))) (by decide +kernel)
private theorem p7328387057 : Nat.Prime 7328387057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (458024191, 1)]) (.cons p2 (.cons p458024191 .nil)) (by decide +kernel)
private theorem p732838741 : Nat.Prime 732838741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (733, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p733 (.cons p877 .nil)))))) (by decide +kernel)
private theorem p7328387411 : Nat.Prime 7328387411 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (732838741, 1)]) (.cons p2 (.cons p5 (.cons p732838741 .nil))) (by decide +kernel)
private theorem row21400 : Covered 21400 21401 :=
  one (certified_pair (j:=21400) (d:=177) p7328387057 p7328387411 (by decide +kernel))
private theorem p41381 : Nat.Prime 41381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (2069, 1)]) (.cons p2 (.cons p5 (.cons p2069 .nil))) (by decide +kernel)
private theorem p281887373 : Nat.Prime 281887373 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (131, 1), (41381, 1)]) (.cons p2 (.cons p13 (.cons p131 (.cons p41381 .nil)))) (by decide +kernel)
private theorem p7329071699 : Nat.Prime 7329071699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (281887373, 1)]) (.cons p2 (.cons p13 (.cons p281887373 .nil))) (by decide +kernel)
private theorem p458067031 : Nat.Prime 458067031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (499, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p499 (.cons p827 .nil)))))) (by decide +kernel)
private theorem p7329072497 : Nat.Prime 7329072497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (458067031, 1)]) (.cons p2 (.cons p458067031 .nil)) (by decide +kernel)
private theorem row21401 : Covered 21401 21402 :=
  one (certified_pair (j:=21401) (d:=399) p7329071699 p7329072497 (by decide +kernel))
private theorem p3346921 : Nat.Prime 3346921 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 4), (5, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p7329756991 : Nat.Prime 7329756991 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 1), (3, 1), (5, 1), (73, 1), (3346921, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p3346921 .nil))))) (by decide +kernel)
private theorem p7329756997 : Nat.Prime 7329756997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (19, 2), (751, 2)]) (.cons p2 (.cons p3 (.cons p19 (.cons p751 .nil)))) (by decide +kernel)
private theorem row21402 : Covered 21402 21403 :=
  one (certified_pair (j:=21402) (d:=3) p7329756991 p7329756997 (by decide +kernel))
private theorem p91630519 : Nat.Prime 91630519 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (1019, 1), (2141, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1019 (.cons p2141 .nil))))) (by decide +kernel)
private theorem p366522077 : Nat.Prime 366522077 :=
  certified_prime (a:=2) (f:=[(2, 2), (91630519, 1)]) (.cons p2 (.cons p91630519 .nil)) (by decide +kernel)
private theorem p7330441541 : Nat.Prime 7330441541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (366522077, 1)]) (.cons p2 (.cons p5 (.cons p366522077 .nil))) (by decide +kernel)
private theorem p73304423 : Nat.Prime 73304423 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (599, 1), (1423, 1)]) (.cons p2 (.cons p43 (.cons p599 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p3665221151 : Nat.Prime 3665221151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (73304423, 1)]) (.cons p2 (.cons p5 (.cons p73304423 .nil))) (by decide +kernel)
private theorem p7330442303 : Nat.Prime 7330442303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3665221151, 1)]) (.cons p2 (.cons p3665221151 .nil)) (by decide +kernel)
private theorem row21403 : Covered 21403 21404 :=
  one (certified_pair (j:=21403) (d:=381) p7330441541 p7330442303 (by decide +kernel))
private theorem p138763 : Nat.Prime 138763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p593 .nil)))) (by decide +kernel)
private theorem p281966417 : Nat.Prime 281966417 :=
  certified_prime (a:=3) (f:=[(2, 4), (127, 1), (138763, 1)]) (.cons p2 (.cons p127 (.cons p138763 .nil))) (by decide +kernel)
private theorem p7331126843 : Nat.Prime 7331126843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (281966417, 1)]) (.cons p2 (.cons p13 (.cons p281966417 .nil))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p28597 : Nat.Prime 28597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p2383 .nil))) (by decide +kernel)
private theorem p7331126921 : Nat.Prime 7331126921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (17, 1), (29, 1), (28597, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p29 (.cons p28597 .nil)))))) (by decide +kernel)
private theorem row21404 : Covered 21404 21405 :=
  one (certified_pair (j:=21404) (d:=39) p7331126843 p7331126921 (by decide +kernel))
private theorem p7331811229 : Nat.Prime 7331811229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (7, 1), (1567, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1567 (.cons p2063 .nil))))) (by decide +kernel)
private theorem p1221968753 : Nat.Prime 1221968753 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1), (677, 1), (1163, 1)]) (.cons p2 (.cons p97 (.cons p677 (.cons p1163 .nil)))) (by decide +kernel)
private theorem p7331812519 : Nat.Prime 7331812519 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1221968753, 1)]) (.cons p2 (.cons p3 (.cons p1221968753 .nil))) (by decide +kernel)
private theorem row21405 : Covered 21405 21406 :=
  one (certified_pair (j:=21405) (d:=645) p7331811229 p7331812519 (by decide +kernel))
private theorem p24923 : Nat.Prime 24923 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (733, 1)]) (.cons p2 (.cons p17 (.cons p733 .nil))) (by decide +kernel)
private theorem p7332496139 : Nat.Prime 7332496139 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (11, 1), (43, 1), (311, 1), (24923, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p311 (.cons p24923 .nil))))) (by decide +kernel)
private theorem p159319 : Nat.Prime 159319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (53, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p167 .nil)))) (by decide +kernel)
private theorem p7332497657 : Nat.Prime 7332497657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (523, 1), (159319, 1)]) (.cons p2 (.cons p11 (.cons p523 (.cons p159319 .nil)))) (by decide +kernel)
private theorem row21406 : Covered 21406 21407 :=
  one (certified_pair (j:=21406) (d:=759) p7332496139 p7332497657 (by decide +kernel))
private theorem p14633 : Nat.Prime 14633 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p25057 : Nat.Prime 25057 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p7333181621 : Nat.Prime 7333181621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (14633, 1), (25057, 1)]) (.cons p2 (.cons p5 (.cons p14633 (.cons p25057 .nil)))) (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p20477 : Nat.Prime 20477 :=
  certified_prime (a:=2) (f:=[(2, 2), (5119, 1)]) (.cons p2 (.cons p5119 .nil)) (by decide +kernel)
private theorem p7333182287 : Nat.Prime 7333182287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (137, 1), (1307, 1), (20477, 1)]) (.cons p2 (.cons p137 (.cons p1307 (.cons p20477 .nil)))) (by decide +kernel)
private theorem row21407 : Covered 21407 21408 :=
  one (certified_pair (j:=21407) (d:=333) p7333181621 p7333182287 (by decide +kernel))
private theorem p7333866721 : Nat.Prime 7333866721 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 2), (5, 1), (43, 1), (83, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p83 (.cons p1427 .nil)))))) (by decide +kernel)
private theorem p23719 : Nat.Prime 23719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7333867363 : Nat.Prime 7333867363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (1777, 1), (23719, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1777 (.cons p23719 .nil))))) (by decide +kernel)
private theorem row21408 : Covered 21408 21409 :=
  one (certified_pair (j:=21408) (d:=321) p7333866721 p7333867363 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p3667276001 : Nat.Prime 3667276001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3), (523, 1), (1753, 1)]) (.cons p2 (.cons p5 (.cons p523 (.cons p1753 .nil)))) (by decide +kernel)
private theorem p7334552003 : Nat.Prime 7334552003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3667276001, 1)]) (.cons p2 (.cons p3667276001 .nil)) (by decide +kernel)
private theorem p23293 : Nat.Prime 23293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (647, 1)]) (.cons p2 (.cons p3 (.cons p647 .nil))) (by decide +kernel)
private theorem p139759 : Nat.Prime 139759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23293, 1)]) (.cons p2 (.cons p3 (.cons p23293 .nil))) (by decide +kernel)
private theorem p7334552321 : Nat.Prime 7334552321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (5, 1), (41, 1), (139759, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p139759 .nil)))) (by decide +kernel)
private theorem row21409 : Covered 21409 21410 :=
  one (certified_pair (j:=21409) (d:=159) p7334552003 p7334552321 (by decide +kernel))
private theorem p104789089 : Nat.Prime 104789089 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (17, 2), (1259, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p7335236231 : Nat.Prime 7335236231 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (104789089, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p104789089 .nil)))) (by decide +kernel)
private theorem p33959437 : Nat.Prime 33959437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (523, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p523 (.cons p773 .nil))))) (by decide +kernel)
private theorem p1833809599 : Nat.Prime 1833809599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (33959437, 1)]) (.cons p2 (.cons p3 (.cons p33959437 .nil))) (by decide +kernel)
private theorem p7335238397 : Nat.Prime 7335238397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1833809599, 1)]) (.cons p2 (.cons p1833809599 .nil)) (by decide +kernel)
private theorem row21410 : Covered 21410 21411 :=
  one (certified_pair (j:=21410) (d:=1083) p7335236231 p7335238397 (by decide +kernel))
private theorem p20759 : Nat.Prime 20759 :=
  certified_prime (a:=7) (f:=[(2, 1), (97, 1), (107, 1)]) (.cons p2 (.cons p97 (.cons p107 .nil))) (by decide +kernel)
private theorem p41519 : Nat.Prime 41519 :=
  certified_prime (a:=7) (f:=[(2, 1), (20759, 1)]) (.cons p2 (.cons p20759 .nil)) (by decide +kernel)
private theorem p747343 : Nat.Prime 747343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41519, 1)]) (.cons p2 (.cons p3 (.cons p41519 .nil))) (by decide +kernel)
private theorem p2989373 : Nat.Prime 2989373 :=
  certified_prime (a:=2) (f:=[(2, 2), (747343, 1)]) (.cons p2 (.cons p747343 .nil)) (by decide +kernel)
private theorem p7335921343 : Nat.Prime 7335921343 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (409, 1), (2989373, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p2989373 .nil)))) (by decide +kernel)
private theorem p33962609 : Nat.Prime 33962609 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (68473, 1)]) (.cons p2 (.cons p31 (.cons p68473 .nil))) (by decide +kernel)
private theorem p67925219 : Nat.Prime 67925219 :=
  certified_prime (a:=2) (f:=[(2, 1), (33962609, 1)]) (.cons p2 (.cons p33962609 .nil)) (by decide +kernel)
private theorem p7335923653 : Nat.Prime 7335923653 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 3), (67925219, 1)]) (.cons p2 (.cons p3 (.cons p67925219 .nil))) (by decide +kernel)
private theorem row21411 : Covered 21411 21412 :=
  one (certified_pair (j:=21411) (d:=1155) p7335921343 p7335923653 (by decide +kernel))
private theorem p34337 : Nat.Prime 34337 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (37, 1)]) (.cons p2 (.cons p29 (.cons p37 .nil))) (by decide +kernel)
private theorem p274697 : Nat.Prime 274697 :=
  certified_prime (a:=3) (f:=[(2, 3), (34337, 1)]) (.cons p2 (.cons p34337 .nil)) (by decide +kernel)
private theorem p7336607477 : Nat.Prime 7336607477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (607, 1), (274697, 1)]) (.cons p2 (.cons p11 (.cons p607 (.cons p274697 .nil)))) (by decide +kernel)
private theorem p62201 : Nat.Prime 62201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p7336607951 : Nat.Prime 7336607951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (337, 1), (62201, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p337 (.cons p62201 .nil))))) (by decide +kernel)
private theorem row21412 : Covered 21412 21413 :=
  one (certified_pair (j:=21412) (d:=237) p7336607477 p7336607951 (by decide +kernel))
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p30187 : Nat.Prime 30187 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p181123 : Nat.Prime 181123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (30187, 1)]) (.cons p2 (.cons p3 (.cons p30187 .nil))) (by decide +kernel)
private theorem p7337292731 : Nat.Prime 7337292731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (4051, 1), (181123, 1)]) (.cons p2 (.cons p5 (.cons p4051 (.cons p181123 .nil)))) (by decide +kernel)
private theorem p9209 : Nat.Prime 9209 :=
  certified_prime (a:=3) (f:=[(2, 3), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p1823383 : Nat.Prime 1823383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (9209, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9209 .nil)))) (by decide +kernel)
private theorem p7337293193 : Nat.Prime 7337293193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (503, 1), (1823383, 1)]) (.cons p2 (.cons p503 (.cons p1823383 .nil))) (by decide +kernel)
private theorem row21413 : Covered 21413 21414 :=
  one (certified_pair (j:=21413) (d:=231) p7337292731 p7337293193 (by decide +kernel))
private theorem p7337977651 : Nat.Prime 7337977651 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (19, 1), (523, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p523 (.cons p547 .nil)))))) (by decide +kernel)
private theorem p1935121 : Nat.Prime 1935121 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p733 .nil))))) (by decide +kernel)
private theorem p7337978833 : Nat.Prime 7337978833 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (79, 1), (1935121, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1935121 .nil)))) (by decide +kernel)
private theorem row21414 : Covered 21414 21415 :=
  one (certified_pair (j:=21414) (d:=591) p7337977651 p7337978833 (by decide +kernel))
private theorem p244589 : Nat.Prime 244589 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (1301, 1)]) (.cons p2 (.cons p47 (.cons p1301 .nil))) (by decide +kernel)
private theorem p489179 : Nat.Prime 489179 :=
  certified_prime (a:=2) (f:=[(2, 1), (244589, 1)]) (.cons p2 (.cons p244589 .nil)) (by decide +kernel)
private theorem p7338663359 : Nat.Prime 7338663359 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (13, 1), (577, 1), (489179, 1)]) (.cons p2 (.cons p13 (.cons p577 (.cons p489179 .nil)))) (by decide +kernel)
private theorem p141128149 : Nat.Prime 141128149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (727, 1), (2311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p727 (.cons p2311 .nil))))) (by decide +kernel)
private theorem p7338663749 : Nat.Prime 7338663749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (141128149, 1)]) (.cons p2 (.cons p13 (.cons p141128149 .nil))) (by decide +kernel)
private theorem row21415 : Covered 21415 21416 :=
  one (certified_pair (j:=21415) (d:=195) p7338663359 p7338663749 (by decide +kernel))
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p7339348853 : Nat.Prime 7339348853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (1907, 1), (3803, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p1907 (.cons p3803 .nil))))) (by decide +kernel)
private theorem p344797 : Nat.Prime 344797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (59, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p487 .nil)))) (by decide +kernel)
private theorem p7339348943 : Nat.Prime 7339348943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (367, 1), (344797, 1)]) (.cons p2 (.cons p29 (.cons p367 (.cons p344797 .nil)))) (by decide +kernel)
private theorem row21416 : Covered 21416 21417 :=
  one (certified_pair (j:=21416) (d:=45) p7339348853 p7339348943 (by decide +kernel))
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7340033761 : Nat.Prime 7340033761 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (2971, 1), (5147, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2971 (.cons p5147 .nil))))) (by decide +kernel)
private theorem p7517 : Nat.Prime 7517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1879, 1)]) (.cons p2 (.cons p1879 .nil)) (by decide +kernel)
private theorem p7340034787 : Nat.Prime 7340034787 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (347, 1), (7517, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p347 (.cons p7517 .nil)))))) (by decide +kernel)
private theorem row21417 : Covered 21417 21418 :=
  one (certified_pair (j:=21417) (d:=513) p7340033761 p7340034787 (by decide +kernel))
private theorem p1011397 : Nat.Prime 1011397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p947 .nil)))) (by decide +kernel)
private theorem p7340719427 : Nat.Prime 7340719427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (191, 1), (1011397, 1)]) (.cons p2 (.cons p19 (.cons p191 (.cons p1011397 .nil)))) (by decide +kernel)
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p10427159 : Nat.Prime 10427159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (109, 1), (6833, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p6833 .nil)))) (by decide +kernel)
private theorem p7340719937 : Nat.Prime 7340719937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (11, 1), (10427159, 1)]) (.cons p2 (.cons p11 (.cons p10427159 .nil))) (by decide +kernel)
private theorem row21418 : Covered 21418 21419 :=
  one (certified_pair (j:=21418) (d:=255) p7340719427 p7340719937 (by decide +kernel))
private theorem p489427 : Nat.Prime 489427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p271 .nil))))) (by decide +kernel)
private theorem p734140501 : Nat.Prime 734140501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (489427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p489427 .nil)))) (by decide +kernel)
private theorem p7341405011 : Nat.Prime 7341405011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (734140501, 1)]) (.cons p2 (.cons p5 (.cons p734140501 .nil))) (by decide +kernel)
private theorem p198031 : Nat.Prime 198031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p7341405233 : Nat.Prime 7341405233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (331, 1), (198031, 1)]) (.cons p2 (.cons p7 (.cons p331 (.cons p198031 .nil)))) (by decide +kernel)
private theorem row21419 : Covered 21419 21420 :=
  one (certified_pair (j:=21419) (d:=111) p7341405011 p7341405233 (by decide +kernel))
private theorem p11299 : Nat.Prime 11299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p40789391 : Nat.Prime 40789391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 2), (11299, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p11299 .nil)))) (by decide +kernel)
private theorem p7342090381 : Nat.Prime 7342090381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (40789391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p40789391 .nil)))) (by decide +kernel)
private theorem p7342090807 : Nat.Prime 7342090807 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (191, 1), (271, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p191 (.cons p271 (.cons p503 .nil)))))) (by decide +kernel)
private theorem row21420 : Covered 21420 21421 :=
  one (certified_pair (j:=21420) (d:=213) p7342090381 p7342090807 (by decide +kernel))
private theorem p591301 : Nat.Prime 591301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p7342775819 : Nat.Prime 7342775819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (887, 1), (591301, 1)]) (.cons p2 (.cons p7 (.cons p887 (.cons p591301 .nil)))) (by decide +kernel)
private theorem p70603619 : Nat.Prime 70603619 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (83, 1), (127, 1), (197, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p127 (.cons p197 .nil))))) (by decide +kernel)
private theorem p7342776377 : Nat.Prime 7342776377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (70603619, 1)]) (.cons p2 (.cons p13 (.cons p70603619 .nil))) (by decide +kernel)
private theorem row21421 : Covered 21421 21422 :=
  one (certified_pair (j:=21421) (d:=279) p7342775819 p7342776377 (by decide +kernel))
private theorem p5783 : Nat.Prime 5783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p317459 : Nat.Prime 317459 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (9337, 1)]) (.cons p2 (.cons p17 (.cons p9337 .nil))) (by decide +kernel)
private theorem p7343461589 : Nat.Prime 7343461589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5783, 1), (317459, 1)]) (.cons p2 (.cons p5783 (.cons p317459 .nil))) (by decide +kernel)
private theorem p113437 : Nat.Prime 113437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p137 .nil)))) (by decide +kernel)
private theorem p1814993 : Nat.Prime 1814993 :=
  certified_prime (a:=3) (f:=[(2, 4), (113437, 1)]) (.cons p2 (.cons p113437 .nil)) (by decide +kernel)
private theorem p7343461679 : Nat.Prime 7343461679 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (17, 2), (1814993, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1814993 .nil)))) (by decide +kernel)
private theorem row21422 : Covered 21422 21423 :=
  one (certified_pair (j:=21422) (d:=45) p7343461589 p7343461679 (by decide +kernel))
private theorem p3571 : Nat.Prime 3571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p306006133 : Nat.Prime 306006133 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (37, 1), (193, 1), (3571, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p193 (.cons p3571 .nil))))) (by decide +kernel)
private theorem p7344147193 : Nat.Prime 7344147193 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (306006133, 1)]) (.cons p2 (.cons p3 (.cons p306006133 .nil))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p169181 : Nat.Prime 169181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p769 .nil)))) (by decide +kernel)
private theorem p7344147211 : Nat.Prime 7344147211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1447, 1), (169181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1447 (.cons p169181 .nil))))) (by decide +kernel)
private theorem row21423 : Covered 21423 21424 :=
  one (certified_pair (j:=21423) (d:=9) p7344147193 p7344147211 (by decide +kernel))
private theorem p8713 : Nat.Prime 8713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p38317 : Nat.Prime 38317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p103 .nil)))) (by decide +kernel)
private theorem p7344832463 : Nat.Prime 7344832463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (8713, 1), (38317, 1)]) (.cons p2 (.cons p11 (.cons p8713 (.cons p38317 .nil)))) (by decide +kernel)
private theorem p454507 : Nat.Prime 454507 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (5827, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5827 .nil)))) (by decide +kernel)
private theorem p367241657 : Nat.Prime 367241657 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1), (454507, 1)]) (.cons p2 (.cons p101 (.cons p454507 .nil))) (by decide +kernel)
private theorem p7344833141 : Nat.Prime 7344833141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (367241657, 1)]) (.cons p2 (.cons p5 (.cons p367241657 .nil))) (by decide +kernel)
private theorem row21424 : Covered 21424 21425 :=
  one (certified_pair (j:=21424) (d:=339) p7344832463 p7344833141 (by decide +kernel))
private theorem p1080223 : Nat.Prime 1080223 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p1259 .nil))))) (by decide +kernel)
private theorem p4320893 : Nat.Prime 4320893 :=
  certified_prime (a:=2) (f:=[(2, 2), (1080223, 1)]) (.cons p2 (.cons p1080223 .nil)) (by decide +kernel)
private theorem p7345518101 : Nat.Prime 7345518101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (4320893, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p4320893 .nil)))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p3672759383 : Nat.Prime 3672759383 :=
  certified_prime (a:=5) (f:=[(2, 1), (379, 1), (1237, 1), (3917, 1)]) (.cons p2 (.cons p379 (.cons p1237 (.cons p3917 .nil)))) (by decide +kernel)
private theorem p7345518767 : Nat.Prime 7345518767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3672759383, 1)]) (.cons p2 (.cons p3672759383 .nil)) (by decide +kernel)
private theorem row21425 : Covered 21425 21426 :=
  one (certified_pair (j:=21425) (d:=333) p7345518101 p7345518767 (by decide +kernel))
private theorem p437743 : Nat.Prime 437743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (83, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p293 .nil)))) (by decide +kernel)
private theorem p7346203027 : Nat.Prime 7346203027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (2797, 1), (437743, 1)]) (.cons p2 (.cons p3 (.cons p2797 (.cons p437743 .nil)))) (by decide +kernel)
private theorem p31253 : Nat.Prime 31253 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (601, 1)]) (.cons p2 (.cons p13 (.cons p601 .nil))) (by decide +kernel)
private theorem p7346205169 : Nat.Prime 7346205169 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 4), (3, 1), (59, 1), (83, 1), (31253, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p83 (.cons p31253 .nil))))) (by decide +kernel)
private theorem row21426 : Covered 21426 21427 :=
  one (certified_pair (j:=21426) (d:=1071) p7346203027 p7346205169 (by decide +kernel))
private theorem p12457 : Nat.Prime 12457 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p7346889461 : Nat.Prime 7346889461 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (37, 1), (797, 1), (12457, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p797 (.cons p12457 .nil))))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p49641149 : Nat.Prime 49641149 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (409, 1), (1597, 1)]) (.cons p2 (.cons p19 (.cons p409 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p99282299 : Nat.Prime 99282299 :=
  certified_prime (a:=2) (f:=[(2, 1), (49641149, 1)]) (.cons p2 (.cons p49641149 .nil)) (by decide +kernel)
private theorem p7346890127 : Nat.Prime 7346890127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (99282299, 1)]) (.cons p2 (.cons p37 (.cons p99282299 .nil))) (by decide +kernel)
private theorem row21427 : Covered 21427 21428 :=
  one (certified_pair (j:=21427) (d:=333) p7346889461 p7346890127 (by decide +kernel))
private theorem p1066721 : Nat.Prime 1066721 :=
  certified_prime (a:=7) (f:=[(2, 5), (5, 1), (59, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p113 .nil)))) (by decide +kernel)
private theorem p12800653 : Nat.Prime 12800653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1066721, 1)]) (.cons p2 (.cons p3 (.cons p1066721 .nil))) (by decide +kernel)
private theorem p7347574823 : Nat.Prime 7347574823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (41, 1), (12800653, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p12800653 .nil)))) (by decide +kernel)
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p443159 : Nat.Prime 443159 :=
  certified_prime (a:=17) (f:=[(2, 1), (43, 1), (5153, 1)]) (.cons p2 (.cons p43 (.cons p5153 .nil))) (by decide +kernel)
private theorem p7347576221 : Nat.Prime 7347576221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (829, 1), (443159, 1)]) (.cons p2 (.cons p5 (.cons p829 (.cons p443159 .nil)))) (by decide +kernel)
private theorem row21428 : Covered 21428 21429 :=
  one (certified_pair (j:=21428) (d:=699) p7347574823 p7347576221 (by decide +kernel))
private theorem p14591 : Nat.Prime 14591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1459, 1)]) (.cons p2 (.cons p5 (.cons p1459 .nil))) (by decide +kernel)
private theorem p7348261057 : Nat.Prime 7348261057 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 6), (3, 1), (43, 1), (61, 1), (14591, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p61 (.cons p14591 .nil))))) (by decide +kernel)
private theorem p8741 : Nat.Prime 8741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p14011 : Nat.Prime 14011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p467 .nil)))) (by decide +kernel)
private theorem p140111 : Nat.Prime 140111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (14011, 1)]) (.cons p2 (.cons p5 (.cons p14011 .nil))) (by decide +kernel)
private theorem p7348261507 : Nat.Prime 7348261507 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (8741, 1), (140111, 1)]) (.cons p2 (.cons p3 (.cons p8741 (.cons p140111 .nil)))) (by decide +kernel)
private theorem row21429 : Covered 21429 21430 :=
  one (certified_pair (j:=21429) (d:=225) p7348261057 p7348261507 (by decide +kernel))
private theorem p40123 : Nat.Prime 40123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (743, 1)]) (.cons p2 (.cons p3 (.cons p743 .nil))) (by decide +kernel)
private theorem p401231 : Nat.Prime 401231 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (40123, 1)]) (.cons p2 (.cons p5 (.cons p40123 .nil))) (by decide +kernel)
private theorem p3674473499 : Nat.Prime 3674473499 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (241, 1), (401231, 1)]) (.cons p2 (.cons p19 (.cons p241 (.cons p401231 .nil)))) (by decide +kernel)
private theorem p7348946999 : Nat.Prime 7348946999 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3674473499, 1)]) (.cons p2 (.cons p3674473499 .nil)) (by decide +kernel)
private theorem p96696673 : Nat.Prime 96696673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (29, 1), (47, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 (.cons p739 .nil))))) (by decide +kernel)
private theorem p7348947149 : Nat.Prime 7348947149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (96696673, 1)]) (.cons p2 (.cons p19 (.cons p96696673 .nil))) (by decide +kernel)
private theorem row21430 : Covered 21430 21431 :=
  one (certified_pair (j:=21430) (d:=75) p7348946999 p7348947149 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7349632607 : Nat.Prime 7349632607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (601, 1), (2089, 1), (2927, 1)]) (.cons p2 (.cons p601 (.cons p2089 (.cons p2927 .nil)))) (by decide +kernel)
private theorem p142589 : Nat.Prime 142589 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (829, 1)]) (.cons p2 (.cons p43 (.cons p829 .nil))) (by decide +kernel)
private theorem p285179 : Nat.Prime 285179 :=
  certified_prime (a:=2) (f:=[(2, 1), (142589, 1)]) (.cons p2 (.cons p142589 .nil)) (by decide +kernel)
private theorem p7349633189 : Nat.Prime 7349633189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (379, 1), (285179, 1)]) (.cons p2 (.cons p17 (.cons p379 (.cons p285179 .nil)))) (by decide +kernel)
private theorem row21431 : Covered 21431 21432 :=
  one (certified_pair (j:=21431) (d:=291) p7349632607 p7349633189 (by decide +kernel))
private theorem p23689 : Nat.Prime 23689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p7350317677 : Nat.Prime 7350317677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (13, 2), (17, 1), (23689, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p23689 .nil))))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p27281 : Nat.Prime 27281 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7350319831 : Nat.Prime 7350319831 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1283, 1), (27281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1283 (.cons p27281 .nil)))))) (by decide +kernel)
private theorem row21432 : Covered 21432 21433 :=
  one (certified_pair (j:=21432) (d:=1077) p7350317677 p7350319831 (by decide +kernel))
private theorem p7351003997 : Nat.Prime 7351003997 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (167, 1), (271, 1), (5801, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p271 (.cons p5801 .nil))))) (by decide +kernel)
private theorem p93529 : Nat.Prime 93529 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p3675502643 : Nat.Prime 3675502643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (401, 1), (93529, 1)]) (.cons p2 (.cons p7 (.cons p401 (.cons p93529 .nil)))) (by decide +kernel)
private theorem p7351005287 : Nat.Prime 7351005287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3675502643, 1)]) (.cons p2 (.cons p3675502643 .nil)) (by decide +kernel)
private theorem row21433 : Covered 21433 21434 :=
  one (certified_pair (j:=21433) (d:=645) p7351003997 p7351005287 (by decide +kernel))
private theorem p17930951 : Nat.Prime 17930951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (61, 1), (5879, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p5879 .nil)))) (by decide +kernel)
private theorem p7351689911 : Nat.Prime 7351689911 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (41, 1), (17930951, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p17930951 .nil)))) (by decide +kernel)
private theorem p13259 : Nat.Prime 13259 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (947, 1)]) (.cons p2 (.cons p7 (.cons p947 .nil))) (by decide +kernel)
private theorem p8663 : Nat.Prime 8663 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (71, 1)]) (.cons p2 (.cons p61 (.cons p71 .nil))) (by decide +kernel)
private theorem p17327 : Nat.Prime 17327 :=
  certified_prime (a:=5) (f:=[(2, 1), (8663, 1)]) (.cons p2 (.cons p8663 .nil)) (by decide +kernel)
private theorem p138617 : Nat.Prime 138617 :=
  certified_prime (a:=3) (f:=[(2, 3), (17327, 1)]) (.cons p2 (.cons p17327 .nil)) (by decide +kernel)
private theorem p7351691213 : Nat.Prime 7351691213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13259, 1), (138617, 1)]) (.cons p2 (.cons p13259 (.cons p138617 .nil))) (by decide +kernel)
private theorem row21434 : Covered 21434 21435 :=
  one (certified_pair (j:=21434) (d:=651) p7351689911 p7351691213 (by decide +kernel))
private theorem p7352375629 : Nat.Prime 7352375629 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (47, 1), (61, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p47 (.cons p61 (.cons p967 .nil))))))) (by decide +kernel)
private theorem p37313 : Nat.Prime 37313 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p7352377399 : Nat.Prime 7352377399 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (41, 1), (89, 1), (37313, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p89 (.cons p37313 .nil))))) (by decide +kernel)
private theorem row21435 : Covered 21435 21436 :=
  one (certified_pair (j:=21435) (d:=885) p7352375629 p7352377399 (by decide +kernel))
private theorem p9127 : Nat.Prime 9127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p146033 : Nat.Prime 146033 :=
  certified_prime (a:=3) (f:=[(2, 4), (9127, 1)]) (.cons p2 (.cons p9127 .nil)) (by decide +kernel)
private theorem p876199 : Nat.Prime 876199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (146033, 1)]) (.cons p2 (.cons p3 (.cons p146033 .nil))) (by decide +kernel)
private theorem p7353062009 : Nat.Prime 7353062009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1049, 1), (876199, 1)]) (.cons p2 (.cons p1049 (.cons p876199 .nil))) (by decide +kernel)
private theorem p24851 : Nat.Prime 24851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p7353062987 : Nat.Prime 7353062987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (337, 1), (439, 1), (24851, 1)]) (.cons p2 (.cons p337 (.cons p439 (.cons p24851 .nil)))) (by decide +kernel)
private theorem row21436 : Covered 21436 21437 :=
  one (certified_pair (j:=21436) (d:=489) p7353062009 p7353062987 (by decide +kernel))
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p41782661 : Nat.Prime 41782661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (587, 1), (3559, 1)]) (.cons p2 (.cons p5 (.cons p587 (.cons p3559 .nil)))) (by decide +kernel)
private theorem p83565323 : Nat.Prime 83565323 :=
  certified_prime (a:=2) (f:=[(2, 1), (41782661, 1)]) (.cons p2 (.cons p41782661 .nil)) (by decide +kernel)
private theorem p167130647 : Nat.Prime 167130647 :=
  certified_prime (a:=5) (f:=[(2, 1), (83565323, 1)]) (.cons p2 (.cons p83565323 .nil)) (by decide +kernel)
private theorem p7353748469 : Nat.Prime 7353748469 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (167130647, 1)]) (.cons p2 (.cons p11 (.cons p167130647 .nil))) (by decide +kernel)
private theorem p148783 : Nat.Prime 148783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p181 .nil)))) (by decide +kernel)
private theorem p7353748559 : Nat.Prime 7353748559 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (13, 1), (1901, 1), (148783, 1)]) (.cons p2 (.cons p13 (.cons p1901 (.cons p148783 .nil)))) (by decide +kernel)
private theorem row21437 : Covered 21437 21438 :=
  one (certified_pair (j:=21437) (d:=45) p7353748469 p7353748559 (by decide +kernel))
private theorem p23311 : Nat.Prime 23311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p7354434013 : Nat.Prime 7354434013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (431, 1), (23311, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p431 (.cons p23311 .nil))))) (by decide +kernel)
private theorem p21491 : Nat.Prime 21491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p307 .nil)))) (by decide +kernel)
private theorem p7354435111 : Nat.Prime 7354435111 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (61, 1), (21491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p61 (.cons p21491 .nil))))))) (by decide +kernel)
private theorem row21438 : Covered 21438 21439 :=
  one (certified_pair (j:=21438) (d:=549) p7354434013 p7354435111 (by decide +kernel))
private theorem p7355120627 : Nat.Prime 7355120627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (3529, 1), (3631, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p3529 (.cons p3631 .nil))))) (by decide +kernel)
private theorem p2720089 : Nat.Prime 2720089 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (7, 2), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 .nil)))) (by decide +kernel)
private theorem p7355120657 : Nat.Prime 7355120657 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (13, 2), (2720089, 1)]) (.cons p2 (.cons p13 (.cons p2720089 .nil))) (by decide +kernel)
private theorem row21439 : Covered 21439 21440 :=
  one (certified_pair (j:=21439) (d:=15) p7355120627 p7355120657 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p19963 : Nat.Prime 19963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p141457819 : Nat.Prime 141457819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1181, 1), (19963, 1)]) (.cons p2 (.cons p3 (.cons p1181 (.cons p19963 .nil)))) (by decide +kernel)
private theorem p7355806589 : Nat.Prime 7355806589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (141457819, 1)]) (.cons p2 (.cons p13 (.cons p141457819 .nil))) (by decide +kernel)
private theorem p10739 : Nat.Prime 10739 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p342481 : Nat.Prime 342481 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1427 .nil)))) (by decide +kernel)
private theorem p7355806919 : Nat.Prime 7355806919 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (10739, 1), (342481, 1)]) (.cons p2 (.cons p10739 (.cons p342481 .nil))) (by decide +kernel)
private theorem row21440 : Covered 21440 21441 :=
  one (certified_pair (j:=21440) (d:=165) p7355806589 p7355806919 (by decide +kernel))
private theorem p20873 : Nat.Prime 20873 :=
  certified_prime (a:=3) (f:=[(2, 3), (2609, 1)]) (.cons p2 (.cons p2609 .nil)) (by decide +kernel)
private theorem p626191 : Nat.Prime 626191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (20873, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p20873 .nil)))) (by decide +kernel)
private theorem p7356491869 : Nat.Prime 7356491869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (89, 1), (626191, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p626191 .nil))))) (by decide +kernel)
private theorem p26561 : Nat.Prime 26561 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p83 .nil))) (by decide +kernel)
private theorem p7356493927 : Nat.Prime 7356493927 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (3, 3), (23, 1), (223, 1), (26561, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p223 (.cons p26561 .nil))))) (by decide +kernel)
private theorem row21441 : Covered 21441 21442 :=
  one (certified_pair (j:=21441) (d:=1029) p7356491869 p7356493927 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2134991 : Nat.Prime 2134991 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (1493, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p1493 .nil))))) (by decide +kernel)
private theorem p7357178987 : Nat.Prime 7357178987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1723, 1), (2134991, 1)]) (.cons p2 (.cons p1723 (.cons p2134991 .nil))) (by decide +kernel)
private theorem p160357 : Nat.Prime 160357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p83 .nil))))) (by decide +kernel)
private theorem p7357179161 : Nat.Prime 7357179161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (37, 1), (160357, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 (.cons p160357 .nil))))) (by decide +kernel)
private theorem row21442 : Covered 21442 21443 :=
  one (certified_pair (j:=21442) (d:=87) p7357178987 p7357179161 (by decide +kernel))
private theorem p5458357 : Nat.Prime 5458357 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (31, 1), (67, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p67 (.cons p73 .nil))))) (by decide +kernel)
private theorem p7357865237 : Nat.Prime 7357865237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (337, 1), (5458357, 1)]) (.cons p2 (.cons p337 (.cons p5458357 .nil))) (by decide +kernel)
private theorem p255251 : Nat.Prime 255251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p7357865327 : Nat.Prime 7357865327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (71, 1), (255251, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p71 (.cons p255251 .nil))))) (by decide +kernel)
private theorem row21443 : Covered 21443 21444 :=
  one (certified_pair (j:=21443) (d:=45) p7357865237 p7357865327 (by decide +kernel))
private theorem p7358551117 : Nat.Prime 7358551117 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (19, 1), (367, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 (.cons p367 (.cons p739 .nil))))))) (by decide +kernel)
private theorem p25111 : Nat.Prime 25111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p301333 : Nat.Prime 301333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (25111, 1)]) (.cons p2 (.cons p3 (.cons p25111 .nil))) (by decide +kernel)
private theorem p111493211 : Nat.Prime 111493211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (37, 1), (301333, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p301333 .nil)))) (by decide +kernel)
private theorem p7358551927 : Nat.Prime 7358551927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (111493211, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p111493211 .nil)))) (by decide +kernel)
private theorem row21444 : Covered 21444 21445 :=
  one (certified_pair (j:=21444) (d:=405) p7358551117 p7358551927 (by decide +kernel))
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p927557 : Nat.Prime 927557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p211 .nil)))) (by decide +kernel)
private theorem p7359237239 : Nat.Prime 7359237239 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3967, 1), (927557, 1)]) (.cons p2 (.cons p3967 (.cons p927557 .nil))) (by decide +kernel)
private theorem p7359238349 : Nat.Prime 7359238349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (103, 1), (229, 1), (1013, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p103 (.cons p229 (.cons p1013 .nil)))))) (by decide +kernel)
private theorem row21445 : Covered 21445 21446 :=
  one (certified_pair (j:=21445) (d:=555) p7359237239 p7359238349 (by decide +kernel))
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p7359923873 : Nat.Prime 7359923873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 3), (157, 1), (4271, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p4271 .nil)))) (by decide +kernel)
private theorem p50969 : Nat.Prime 50969 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (277, 1)]) (.cons p2 (.cons p23 (.cons p277 .nil))) (by decide +kernel)
private theorem p10193801 : Nat.Prime 10193801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (50969, 1)]) (.cons p2 (.cons p5 (.cons p50969 .nil))) (by decide +kernel)
private theorem p7359924323 : Nat.Prime 7359924323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 2), (10193801, 1)]) (.cons p2 (.cons p19 (.cons p10193801 .nil))) (by decide +kernel)
private theorem row21446 : Covered 21446 21447 :=
  one (certified_pair (j:=21446) (d:=225) p7359923873 p7359924323 (by decide +kernel))
private theorem p7360609537 : Nat.Prime 7360609537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 8), (3, 3), (7, 1), (149, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p1021 .nil))))) (by decide +kernel)
private theorem p7360611331 : Nat.Prime 7360611331 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (137, 1), (563, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p563 (.cons p3181 .nil)))))) (by decide +kernel)
private theorem row21447 : Covered 21447 21448 :=
  one (certified_pair (j:=21447) (d:=897) p7360609537 p7360611331 (by decide +kernel))
private theorem p7591 : Nat.Prime 7591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p8081 : Nat.Prime 8081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p48487 : Nat.Prime 48487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (8081, 1)]) (.cons p2 (.cons p3 (.cons p8081 .nil))) (by decide +kernel)
private theorem p3680648171 : Nat.Prime 3680648171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7591, 1), (48487, 1)]) (.cons p2 (.cons p5 (.cons p7591 (.cons p48487 .nil)))) (by decide +kernel)
private theorem p7361296343 : Nat.Prime 7361296343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3680648171, 1)]) (.cons p2 (.cons p3680648171 .nil)) (by decide +kernel)
private theorem p6451 : Nat.Prime 6451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p38707 : Nat.Prime 38707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6451, 1)]) (.cons p2 (.cons p3 (.cons p6451 .nil))) (by decide +kernel)
private theorem p7361297261 : Nat.Prime 7361297261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (257, 1), (38707, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p257 (.cons p38707 .nil))))) (by decide +kernel)
private theorem row21448 : Covered 21448 21449 :=
  one (certified_pair (j:=21448) (d:=459) p7361296343 p7361297261 (by decide +kernel))
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p23006197 : Nat.Prime 23006197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (149, 1), (4289, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p4289 .nil)))) (by decide +kernel)
private theorem p92024789 : Nat.Prime 92024789 :=
  certified_prime (a:=2) (f:=[(2, 2), (23006197, 1)]) (.cons p2 (.cons p23006197 .nil)) (by decide +kernel)
private theorem p7361983121 : Nat.Prime 7361983121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (92024789, 1)]) (.cons p2 (.cons p5 (.cons p92024789 .nil))) (by decide +kernel)
private theorem p373553 : Nat.Prime 373553 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (631, 1)]) (.cons p2 (.cons p37 (.cons p631 .nil))) (by decide +kernel)
private theorem p9712379 : Nat.Prime 9712379 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (373553, 1)]) (.cons p2 (.cons p13 (.cons p373553 .nil))) (by decide +kernel)
private theorem p7361983283 : Nat.Prime 7361983283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (379, 1), (9712379, 1)]) (.cons p2 (.cons p379 (.cons p9712379 .nil))) (by decide +kernel)
private theorem row21449 : Covered 21449 21450 :=
  one (certified_pair (j:=21449) (d:=81) p7361983121 p7361983283 (by decide +kernel))
private theorem p8831 : Nat.Prime 8831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p883 .nil))) (by decide +kernel)
private theorem p27791 : Nat.Prime 27791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p397 .nil)))) (by decide +kernel)
private theorem p7362669631 : Nat.Prime 7362669631 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (8831, 1), (27791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8831 (.cons p27791 .nil))))) (by decide +kernel)
private theorem p7362669637 : Nat.Prime 7362669637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 6), (7, 2), (227, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p227 .nil)))) (by decide +kernel)
private theorem row21450 : Covered 21450 21451 :=
  one (certified_pair (j:=21450) (d:=3) p7362669631 p7362669637 (by decide +kernel))
private theorem p23557 : Nat.Prime 23557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p151 .nil)))) (by decide +kernel)
private theorem p2261473 : Nat.Prime 2261473 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (23557, 1)]) (.cons p2 (.cons p3 (.cons p23557 .nil))) (by decide +kernel)
private theorem p7363356089 : Nat.Prime 7363356089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (37, 1), (2261473, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p2261473 .nil)))) (by decide +kernel)
private theorem p22751 : Nat.Prime 22751 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p182009 : Nat.Prime 182009 :=
  certified_prime (a:=3) (f:=[(2, 3), (22751, 1)]) (.cons p2 (.cons p22751 .nil)) (by decide +kernel)
private theorem p3681678053 : Nat.Prime 3681678053 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (389, 1), (182009, 1)]) (.cons p2 (.cons p13 (.cons p389 (.cons p182009 .nil)))) (by decide +kernel)
private theorem p7363356107 : Nat.Prime 7363356107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3681678053, 1)]) (.cons p2 (.cons p3681678053 .nil)) (by decide +kernel)
private theorem row21451 : Covered 21451 21452 :=
  one (certified_pair (j:=21451) (d:=9) p7363356089 p7363356107 (by decide +kernel))
private theorem p13183 : Nat.Prime 13183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 3)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p395491 : Nat.Prime 395491 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (13183, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13183 .nil)))) (by decide +kernel)
private theorem p75143291 : Nat.Prime 75143291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (395491, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p395491 .nil)))) (by decide +kernel)
private theorem p7364042519 : Nat.Prime 7364042519 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (7, 2), (75143291, 1)]) (.cons p2 (.cons p7 (.cons p75143291 .nil))) (by decide +kernel)
private theorem p1212787 : Nat.Prime 1212787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (37, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p607 .nil)))) (by decide +kernel)
private theorem p1841010667 : Nat.Prime 1841010667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (1212787, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p1212787 .nil))))) (by decide +kernel)
private theorem p7364042669 : Nat.Prime 7364042669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1841010667, 1)]) (.cons p2 (.cons p1841010667 .nil)) (by decide +kernel)
private theorem row21452 : Covered 21452 21453 :=
  one (certified_pair (j:=21452) (d:=75) p7364042519 p7364042669 (by decide +kernel))
private theorem p54493 : Nat.Prime 54493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p239 .nil)))) (by decide +kernel)
private theorem p7364728951 : Nat.Prime 7364728951 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (53, 1), (54493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 (.cons p54493 .nil)))))) (by decide +kernel)
private theorem p15859 : Nat.Prime 15859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (881, 1)]) (.cons p2 (.cons p3 (.cons p881 .nil))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p38699 : Nat.Prime 38699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1759, 1)]) (.cons p2 (.cons p11 (.cons p1759 .nil))) (by decide +kernel)
private theorem p7364729293 : Nat.Prime 7364729293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (15859, 1), (38699, 1)]) (.cons p2 (.cons p3 (.cons p15859 (.cons p38699 .nil)))) (by decide +kernel)
private theorem row21453 : Covered 21453 21454 :=
  one (certified_pair (j:=21453) (d:=171) p7364728951 p7364729293 (by decide +kernel))
private theorem p363329 : Nat.Prime 363329 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (811, 1)]) (.cons p2 (.cons p7 (.cons p811 .nil))) (by decide +kernel)
private theorem p726659 : Nat.Prime 726659 :=
  certified_prime (a:=2) (f:=[(2, 1), (363329, 1)]) (.cons p2 (.cons p363329 .nil)) (by decide +kernel)
private theorem p263050559 : Nat.Prime 263050559 :=
  certified_prime (a:=7) (f:=[(2, 1), (181, 1), (726659, 1)]) (.cons p2 (.cons p181 (.cons p726659 .nil))) (by decide +kernel)
private theorem p526101119 : Nat.Prime 526101119 :=
  certified_prime (a:=11) (f:=[(2, 1), (263050559, 1)]) (.cons p2 (.cons p263050559 .nil)) (by decide +kernel)
private theorem p7365415667 : Nat.Prime 7365415667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (526101119, 1)]) (.cons p2 (.cons p7 (.cons p526101119 .nil))) (by decide +kernel)
private theorem p126397 : Nat.Prime 126397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (3511, 1)]) (.cons p2 (.cons p3 (.cons p3511 .nil))) (by decide +kernel)
private theorem p758383 : Nat.Prime 758383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (126397, 1)]) (.cons p2 (.cons p3 (.cons p126397 .nil))) (by decide +kernel)
private theorem p7365415697 : Nat.Prime 7365415697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (607, 1), (758383, 1)]) (.cons p2 (.cons p607 (.cons p758383 .nil))) (by decide +kernel)
private theorem row21454 : Covered 21454 21455 :=
  one (certified_pair (j:=21454) (d:=15) p7365415667 p7365415697 (by decide +kernel))
private theorem p59887 : Nat.Prime 59887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p73661011 : Nat.Prime 73661011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (59887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p59887 .nil))))) (by decide +kernel)
private theorem p7366101101 : Nat.Prime 7366101101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (73661011, 1)]) (.cons p2 (.cons p5 (.cons p73661011 .nil))) (by decide +kernel)
private theorem p789169 : Nat.Prime 789169 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (41, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p401 .nil)))) (by decide +kernel)
private theorem p7366103447 : Nat.Prime 7366103447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (359, 1), (789169, 1)]) (.cons p2 (.cons p13 (.cons p359 (.cons p789169 .nil)))) (by decide +kernel)
private theorem row21455 : Covered 21455 21456 :=
  one (certified_pair (j:=21455) (d:=1173) p7366101101 p7366103447 (by decide +kernel))
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p7366788469 : Nat.Prime 7366788469 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (3527, 1), (4463, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3527 (.cons p4463 .nil))))) (by decide +kernel)
private theorem p115601 : Nat.Prime 115601 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (17, 2)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p7366789327 : Nat.Prime 7366789327 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (43, 1), (115601, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p43 (.cons p115601 .nil)))))) (by decide +kernel)
private theorem row21456 : Covered 21456 21457 :=
  one (certified_pair (j:=21456) (d:=429) p7366788469 p7366789327 (by decide +kernel))
private theorem p8761 : Nat.Prime 8761 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p7367475341 : Nat.Prime 7367475341 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (19, 1), (2213, 1), (8761, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2213 (.cons p8761 .nil))))) (by decide +kernel)
private theorem p7367475767 : Nat.Prime 7367475767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (181, 1), (1627, 1), (1787, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p1627 (.cons p1787 .nil))))) (by decide +kernel)
private theorem row21457 : Covered 21457 21458 :=
  one (certified_pair (j:=21457) (d:=213) p7367475341 p7367475767 (by decide +kernel))
private theorem p78787 : Nat.Prime 78787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (1459, 1)]) (.cons p2 (.cons p3 (.cons p1459 .nil))) (by decide +kernel)
private theorem p26314859 : Nat.Prime 26314859 :=
  certified_prime (a:=2) (f:=[(2, 1), (167, 1), (78787, 1)]) (.cons p2 (.cons p167 (.cons p78787 .nil))) (by decide +kernel)
private theorem p3684080261 : Nat.Prime 3684080261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (26314859, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p26314859 .nil)))) (by decide +kernel)
private theorem p7368160523 : Nat.Prime 7368160523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3684080261, 1)]) (.cons p2 (.cons p3684080261 .nil)) (by decide +kernel)
private theorem p262399 : Nat.Prime 262399 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (101, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p433 .nil)))) (by decide +kernel)
private theorem p184204099 : Nat.Prime 184204099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (262399, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p262399 .nil)))) (by decide +kernel)
private theorem p7368163961 : Nat.Prime 7368163961 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (184204099, 1)]) (.cons p2 (.cons p5 (.cons p184204099 .nil))) (by decide +kernel)
private theorem row21458 : Covered 21458 21459 :=
  one (certified_pair (j:=21458) (d:=1719) p7368160523 p7368163961 (by decide +kernel))
private theorem p12473 : Nat.Prime 12473 :=
  certified_prime (a:=3) (f:=[(2, 3), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p7368848833 : Nat.Prime 7368848833 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 6), (3, 1), (17, 1), (181, 1), (12473, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p181 (.cons p12473 .nil))))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p75323 : Nat.Prime 75323 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (2897, 1)]) (.cons p2 (.cons p13 (.cons p2897 .nil))) (by decide +kernel)
private theorem p7368849091 : Nat.Prime 7368849091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (1087, 1), (75323, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1087 (.cons p75323 .nil))))) (by decide +kernel)
private theorem row21459 : Covered 21459 21460 :=
  one (certified_pair (j:=21459) (d:=129) p7368848833 p7368849091 (by decide +kernel))
private theorem p7369535531 : Nat.Prime 7369535531 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (89, 1), (149, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p89 (.cons p149 (.cons p467 .nil))))))) (by decide +kernel)
private theorem p3220951 : Nat.Prime 3220951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (109, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p197 .nil))))) (by decide +kernel)
private theorem p921191987 : Nat.Prime 921191987 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (3220951, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p3220951 .nil)))) (by decide +kernel)
private theorem p7369535897 : Nat.Prime 7369535897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (921191987, 1)]) (.cons p2 (.cons p921191987 .nil)) (by decide +kernel)
private theorem row21460 : Covered 21460 21461 :=
  one (certified_pair (j:=21460) (d:=183) p7369535531 p7369535897 (by decide +kernel))
private theorem p6469 : Nat.Prime 6469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p51787 : Nat.Prime 51787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p7370222267 : Nat.Prime 7370222267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (6469, 1), (51787, 1)]) (.cons p2 (.cons p11 (.cons p6469 (.cons p51787 .nil)))) (by decide +kernel)
private theorem p350429 : Nat.Prime 350429 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (293, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p293 .nil)))) (by decide +kernel)
private theorem p7370222729 : Nat.Prime 7370222729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (239, 1), (350429, 1)]) (.cons p2 (.cons p11 (.cons p239 (.cons p350429 .nil)))) (by decide +kernel)
private theorem row21461 : Covered 21461 21462 :=
  one (certified_pair (j:=21461) (d:=231) p7370222267 p7370222729 (by decide +kernel))
private theorem p8629 : Nat.Prime 8629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p7370909059 : Nat.Prime 7370909059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (59, 1), (127, 1), (8629, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p59 (.cons p127 (.cons p8629 .nil)))))) (by decide +kernel)
private theorem p52879 : Nat.Prime 52879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p7370909569 : Nat.Prime 7370909569 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 7), (3, 2), (11, 2), (52879, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p52879 .nil)))) (by decide +kernel)
private theorem row21462 : Covered 21462 21463 :=
  one (certified_pair (j:=21462) (d:=255) p7370909059 p7370909569 (by decide +kernel))
private theorem p17623 : Nat.Prime 17623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p14939 : Nat.Prime 14939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p209147 : Nat.Prime 209147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (14939, 1)]) (.cons p2 (.cons p7 (.cons p14939 .nil))) (by decide +kernel)
private theorem p7371595163 : Nat.Prime 7371595163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17623, 1), (209147, 1)]) (.cons p2 (.cons p17623 (.cons p209147 .nil))) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p451691 : Nat.Prime 451691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (2657, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2657 .nil)))) (by decide +kernel)
private theorem p184289929 : Nat.Prime 184289929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (451691, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p451691 .nil)))) (by decide +kernel)
private theorem p7371597161 : Nat.Prime 7371597161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (184289929, 1)]) (.cons p2 (.cons p5 (.cons p184289929 .nil))) (by decide +kernel)
private theorem row21463 : Covered 21463 21464 :=
  one (certified_pair (j:=21463) (d:=999) p7371595163 p7371597161 (by decide +kernel))
private theorem p59453893 : Nat.Prime 59453893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (211, 1), (2609, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p2609 .nil)))) (by decide +kernel)
private theorem p7372282733 : Nat.Prime 7372282733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (59453893, 1)]) (.cons p2 (.cons p31 (.cons p59453893 .nil))) (by decide +kernel)
private theorem p17231 : Nat.Prime 17231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1723, 1)]) (.cons p2 (.cons p5 (.cons p1723 .nil))) (by decide +kernel)
private theorem p7372283351 : Nat.Prime 7372283351 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (43, 1), (199, 1), (17231, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p199 (.cons p17231 .nil))))) (by decide +kernel)
private theorem row21464 : Covered 21464 21465 :=
  one (certified_pair (j:=21464) (d:=309) p7372282733 p7372283351 (by decide +kernel))
private theorem p2409467 : Nat.Prime 2409467 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (163, 1), (389, 1)]) (.cons p2 (.cons p19 (.cons p163 (.cons p389 .nil)))) (by decide +kernel)
private theorem p14456803 : Nat.Prime 14456803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2409467, 1)]) (.cons p2 (.cons p3 (.cons p2409467 .nil))) (by decide +kernel)
private theorem p7372969531 : Nat.Prime 7372969531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (14456803, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p14456803 .nil))))) (by decide +kernel)
private theorem p1551551 : Nat.Prime 1551551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p307207099 : Nat.Prime 307207099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (1551551, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1551551 .nil)))) (by decide +kernel)
private theorem p7372970377 : Nat.Prime 7372970377 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (307207099, 1)]) (.cons p2 (.cons p3 (.cons p307207099 .nil))) (by decide +kernel)
private theorem row21465 : Covered 21465 21466 :=
  one (certified_pair (j:=21465) (d:=423) p7372969531 p7372970377 (by decide +kernel))
private theorem p3724069 : Nat.Prime 3724069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (103, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p103 (.cons p131 .nil))))) (by decide +kernel)
private theorem p335166211 : Nat.Prime 335166211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (3724069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3724069 .nil)))) (by decide +kernel)
private theorem p7373656643 : Nat.Prime 7373656643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (335166211, 1)]) (.cons p2 (.cons p11 (.cons p335166211 .nil))) (by decide +kernel)
private theorem p35083 : Nat.Prime 35083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1949, 1)]) (.cons p2 (.cons p3 (.cons p1949 .nil))) (by decide +kernel)
private theorem p140333 : Nat.Prime 140333 :=
  certified_prime (a:=2) (f:=[(2, 2), (35083, 1)]) (.cons p2 (.cons p35083 .nil)) (by decide +kernel)
private theorem p7373657153 : Nat.Prime 7373657153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (821, 1), (140333, 1)]) (.cons p2 (.cons p821 (.cons p140333 .nil))) (by decide +kernel)
private theorem row21466 : Covered 21466 21467 :=
  one (certified_pair (j:=21466) (d:=255) p7373656643 p7373657153 (by decide +kernel))
private theorem p7374343601 : Nat.Prime 7374343601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (13, 1), (271, 1), (5233, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p271 (.cons p5233 .nil))))) (by decide +kernel)
private theorem p4233263 : Nat.Prime 4233263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (193, 1), (997, 1)]) (.cons p2 (.cons p11 (.cons p193 (.cons p997 .nil)))) (by decide +kernel)
private theorem p7374344147 : Nat.Prime 7374344147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (67, 1), (4233263, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p4233263 .nil)))) (by decide +kernel)
private theorem row21467 : Covered 21467 21468 :=
  one (certified_pair (j:=21467) (d:=273) p7374343601 p7374344147 (by decide +kernel))
private theorem p8461 : Nat.Prime 8461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p7375030651 : Nat.Prime 7375030651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1), (149, 1), (8461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p149 (.cons p8461 .nil)))))) (by decide +kernel)
private theorem p153646481 : Nat.Prime 153646481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (157, 1), (941, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p157 (.cons p941 .nil))))) (by decide +kernel)
private theorem p307292963 : Nat.Prime 307292963 :=
  certified_prime (a:=2) (f:=[(2, 1), (153646481, 1)]) (.cons p2 (.cons p153646481 .nil)) (by decide +kernel)
private theorem p7375031113 : Nat.Prime 7375031113 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (307292963, 1)]) (.cons p2 (.cons p3 (.cons p307292963 .nil))) (by decide +kernel)
private theorem row21468 : Covered 21468 21469 :=
  one (certified_pair (j:=21468) (d:=231) p7375030651 p7375031113 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p7375717367 : Nat.Prime 7375717367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (107, 1), (131, 1), (307, 1), (857, 1)]) (.cons p2 (.cons p107 (.cons p131 (.cons p307 (.cons p857 .nil))))) (by decide +kernel)
private theorem p11452979 : Nat.Prime 11452979 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1), (5653, 1)]) (.cons p2 (.cons p1013 (.cons p5653 .nil))) (by decide +kernel)
private theorem p7375718477 : Nat.Prime 7375718477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (11452979, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p11452979 .nil)))) (by decide +kernel)
private theorem row21469 : Covered 21469 21470 :=
  one (certified_pair (j:=21469) (d:=555) p7375717367 p7375718477 (by decide +kernel))
private theorem p23051263 : Nat.Prime 23051263 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (13, 2), (127, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 (.cons p179 .nil))))) (by decide +kernel)
private theorem p92205053 : Nat.Prime 92205053 :=
  certified_prime (a:=2) (f:=[(2, 2), (23051263, 1)]) (.cons p2 (.cons p23051263 .nil)) (by decide +kernel)
private theorem p7376404241 : Nat.Prime 7376404241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (92205053, 1)]) (.cons p2 (.cons p5 (.cons p92205053 .nil))) (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p487793 : Nat.Prime 487793 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (709, 1)]) (.cons p2 (.cons p43 (.cons p709 .nil))) (by decide +kernel)
private theorem p7376405747 : Nat.Prime 7376405747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7561, 1), (487793, 1)]) (.cons p2 (.cons p7561 (.cons p487793 .nil))) (by decide +kernel)
private theorem row21470 : Covered 21470 21471 :=
  one (certified_pair (j:=21470) (d:=753) p7376404241 p7376405747 (by decide +kernel))
private theorem p9385613 : Nat.Prime 9385613 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (21929, 1)]) (.cons p2 (.cons p107 (.cons p21929 .nil))) (by decide +kernel)
private theorem p7377091819 : Nat.Prime 7377091819 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (131, 1), (9385613, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p9385613 .nil)))) (by decide +kernel)
private theorem p7377092377 : Nat.Prime 7377092377 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (59, 1), (919, 1), (5669, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p919 (.cons p5669 .nil))))) (by decide +kernel)
private theorem row21471 : Covered 21471 21472 :=
  one (certified_pair (j:=21471) (d:=279) p7377091819 p7377092377 (by decide +kernel))
private theorem p6960169 : Nat.Prime 6960169 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (23, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p467 .nil)))) (by decide +kernel)
private theorem p7377779141 : Nat.Prime 7377779141 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (5, 1), (53, 1), (6960169, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p6960169 .nil)))) (by decide +kernel)
private theorem p6569 : Nat.Prime 6569 :=
  certified_prime (a:=3) (f:=[(2, 3), (821, 1)]) (.cons p2 (.cons p821 .nil)) (by decide +kernel)
private theorem p1826183 : Nat.Prime 1826183 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (6569, 1)]) (.cons p2 (.cons p139 (.cons p6569 .nil))) (by decide +kernel)
private theorem p1844444831 : Nat.Prime 1844444831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (101, 1), (1826183, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p1826183 .nil)))) (by decide +kernel)
private theorem p3688889663 : Nat.Prime 3688889663 :=
  certified_prime (a:=5) (f:=[(2, 1), (1844444831, 1)]) (.cons p2 (.cons p1844444831 .nil)) (by decide +kernel)
private theorem p7377779327 : Nat.Prime 7377779327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3688889663, 1)]) (.cons p2 (.cons p3688889663 .nil)) (by decide +kernel)
private theorem row21472 : Covered 21472 21473 :=
  one (certified_pair (j:=21472) (d:=93) p7377779141 p7377779327 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p320107 : Nat.Prime 320107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p7378466351 : Nat.Prime 7378466351 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (461, 1), (320107, 1)]) (.cons p2 (.cons p5 (.cons p461 (.cons p320107 .nil)))) (by decide +kernel)
private theorem p25609 : Nat.Prime 25609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p5377891 : Nat.Prime 5377891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (25609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p25609 .nil))))) (by decide +kernel)
private theorem p7378466453 : Nat.Prime 7378466453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 3), (5377891, 1)]) (.cons p2 (.cons p7 (.cons p5377891 .nil))) (by decide +kernel)
private theorem row21473 : Covered 21473 21474 :=
  one (certified_pair (j:=21473) (d:=51) p7378466351 p7378466453 (by decide +kernel))
private theorem p16987 : Nat.Prime 16987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p149 .nil)))) (by decide +kernel)
private theorem p7379152801 : Nat.Prime 7379152801 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 1), (5, 2), (181, 1), (16987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p16987 .nil))))) (by decide +kernel)
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p103349 : Nat.Prime 103349 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (3691, 1)]) (.cons p2 (.cons p7 (.cons p3691 .nil))) (by decide +kernel)
private theorem p206699 : Nat.Prime 206699 :=
  certified_prime (a:=2) (f:=[(2, 1), (103349, 1)]) (.cons p2 (.cons p103349 .nil)) (by decide +kernel)
private theorem p72344651 : Nat.Prime 72344651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (206699, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p206699 .nil)))) (by decide +kernel)
private theorem p7379154403 : Nat.Prime 7379154403 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (72344651, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p72344651 .nil)))) (by decide +kernel)
private theorem row21474 : Covered 21474 21475 :=
  one (certified_pair (j:=21474) (d:=801) p7379152801 p7379154403 (by decide +kernel))
private theorem p3734737 : Nat.Prime 3734737 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (29, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2683 .nil)))) (by decide +kernel)
private theorem p14938949 : Nat.Prime 14938949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3734737, 1)]) (.cons p2 (.cons p3734737 .nil)) (by decide +kernel)
private theorem p7379840807 : Nat.Prime 7379840807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (14938949, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p14938949 .nil)))) (by decide +kernel)
private theorem p572969 : Nat.Prime 572969 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (383, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p383 .nil)))) (by decide +kernel)
private theorem p52713149 : Nat.Prime 52713149 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (572969, 1)]) (.cons p2 (.cons p23 (.cons p572969 .nil))) (by decide +kernel)
private theorem p7379840861 : Nat.Prime 7379840861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (52713149, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p52713149 .nil)))) (by decide +kernel)
private theorem row21475 : Covered 21475 21476 :=
  one (certified_pair (j:=21475) (d:=27) p7379840807 p7379840861 (by decide +kernel))
private theorem p2423023 : Nat.Prime 2423023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (1861, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p1861 .nil))))) (by decide +kernel)
private theorem p7380528059 : Nat.Prime 7380528059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1523, 1), (2423023, 1)]) (.cons p2 (.cons p1523 (.cons p2423023 .nil))) (by decide +kernel)
private theorem p9134317 : Nat.Prime 9134317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (83, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p7380528137 : Nat.Prime 7380528137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (101, 1), (9134317, 1)]) (.cons p2 (.cons p101 (.cons p9134317 .nil))) (by decide +kernel)
private theorem row21476 : Covered 21476 21477 :=
  one (certified_pair (j:=21476) (d:=39) p7380528059 p7380528137 (by decide +kernel))
private theorem p648841 : Nat.Prime 648841 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (5407, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5407 .nil)))) (by decide +kernel)
private theorem p7381215217 : Nat.Prime 7381215217 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 2), (79, 1), (648841, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p648841 .nil)))) (by decide +kernel)
private theorem p12949501 : Nat.Prime 12949501 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (5, 3), (89, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p97 .nil))))) (by decide +kernel)
private theorem p7381215571 : Nat.Prime 7381215571 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (12949501, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p12949501 .nil))))) (by decide +kernel)
private theorem row21477 : Covered 21477 21478 :=
  one (certified_pair (j:=21477) (d:=177) p7381215217 p7381215571 (by decide +kernel))
private theorem p135607 : Nat.Prime 135607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p233 .nil)))) (by decide +kernel)
private theorem p7381902653 : Nat.Prime 7381902653 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (439, 1), (135607, 1)]) (.cons p2 (.cons p31 (.cons p439 (.cons p135607 .nil)))) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p738190279 : Nat.Prime 738190279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (1801, 1), (3253, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1801 (.cons p3253 .nil))))) (by decide +kernel)
private theorem p7381902791 : Nat.Prime 7381902791 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (738190279, 1)]) (.cons p2 (.cons p5 (.cons p738190279 .nil))) (by decide +kernel)
private theorem row21478 : Covered 21478 21479 :=
  one (certified_pair (j:=21478) (d:=69) p7381902653 p7381902791 (by decide +kernel))
private theorem p22103563 : Nat.Prime 22103563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (251, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p251 (.cons p1129 .nil))))) (by decide +kernel)
private theorem p7382590043 : Nat.Prime 7382590043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (167, 1), (22103563, 1)]) (.cons p2 (.cons p167 (.cons p22103563 .nil))) (by decide +kernel)
private theorem p260317 : Nat.Prime 260317 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 2), (7, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p7382590121 : Nat.Prime 7382590121 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (709, 1), (260317, 1)]) (.cons p2 (.cons p5 (.cons p709 (.cons p260317 .nil)))) (by decide +kernel)
private theorem row21479 : Covered 21479 21480 :=
  one (certified_pair (j:=21479) (d:=39) p7382590043 p7382590121 (by decide +kernel))
private theorem p7383277309 : Nat.Prime 7383277309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (89, 1), (157, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p157 (.cons p4003 .nil)))))) (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p284651 : Nat.Prime 284651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (5693, 1)]) (.cons p2 (.cons p5 (.cons p5693 .nil))) (by decide +kernel)
private theorem p7383277639 : Nat.Prime 7383277639 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 2), (11, 1), (131, 1), (284651, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 (.cons p284651 .nil))))) (by decide +kernel)
private theorem row21480 : Covered 21480 21481 :=
  one (certified_pair (j:=21480) (d:=165) p7383277309 p7383277639 (by decide +kernel))
private theorem p5639 : Nat.Prime 5639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2819, 1)]) (.cons p2 (.cons p2819 .nil)) (by decide +kernel)
private theorem p248117 : Nat.Prime 248117 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (5639, 1)]) (.cons p2 (.cons p11 (.cons p5639 .nil))) (by decide +kernel)
private theorem p4962341 : Nat.Prime 4962341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (248117, 1)]) (.cons p2 (.cons p5 (.cons p248117 .nil))) (by decide +kernel)
private theorem p29774047 : Nat.Prime 29774047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4962341, 1)]) (.cons p2 (.cons p3 (.cons p4962341 .nil))) (by decide +kernel)
private theorem p3691981829 : Nat.Prime 3691981829 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (29774047, 1)]) (.cons p2 (.cons p31 (.cons p29774047 .nil))) (by decide +kernel)
private theorem p7383963659 : Nat.Prime 7383963659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3691981829, 1)]) (.cons p2 (.cons p3691981829 .nil)) (by decide +kernel)
private theorem p286289 : Nat.Prime 286289 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (617, 1)]) (.cons p2 (.cons p29 (.cons p617 .nil))) (by decide +kernel)
private theorem p29774057 : Nat.Prime 29774057 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (286289, 1)]) (.cons p2 (.cons p13 (.cons p286289 .nil))) (by decide +kernel)
private theorem p7383966137 : Nat.Prime 7383966137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (31, 1), (29774057, 1)]) (.cons p2 (.cons p31 (.cons p29774057 .nil))) (by decide +kernel)
private theorem row21481 : Covered 21481 21482 :=
  one (certified_pair (j:=21481) (d:=1239) p7383963659 p7383966137 (by decide +kernel))
private theorem p130517 : Nat.Prime 130517 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (487, 1)]) (.cons p2 (.cons p67 (.cons p487 .nil))) (by decide +kernel)
private theorem p160535911 : Nat.Prime 160535911 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (130517, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p130517 .nil))))) (by decide +kernel)
private theorem p7384651907 : Nat.Prime 7384651907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (160535911, 1)]) (.cons p2 (.cons p23 (.cons p160535911 .nil))) (by decide +kernel)
private theorem p7384652801 : Nat.Prime 7384652801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 10), (5, 2), (7, 3), (29, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem row21482 : Covered 21482 21483 :=
  one (certified_pair (j:=21482) (d:=447) p7384651907 p7384652801 (by decide +kernel))
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p13877 : Nat.Prime 13877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3469, 1)]) (.cons p2 (.cons p3469 .nil)) (by decide +kernel)
private theorem p49235597 : Nat.Prime 49235597 :=
  certified_prime (a:=2) (f:=[(2, 2), (887, 1), (13877, 1)]) (.cons p2 (.cons p887 (.cons p13877 .nil))) (by decide +kernel)
private theorem p7385339551 : Nat.Prime 7385339551 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (49235597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p49235597 .nil)))) (by decide +kernel)
private theorem p324089 : Nat.Prime 324089 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (2383, 1)]) (.cons p2 (.cons p17 (.cons p2383 .nil))) (by decide +kernel)
private theorem p7385340133 : Nat.Prime 7385340133 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 3), (211, 1), (324089, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p324089 .nil)))) (by decide +kernel)
private theorem row21483 : Covered 21483 21484 :=
  one (certified_pair (j:=21483) (d:=291) p7385339551 p7385340133 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p7386026957 : Nat.Prime 7386026957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (1831, 1), (1871, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1831 (.cons p1871 .nil))))) (by decide +kernel)
private theorem p12351217 : Nat.Prime 12351217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (29, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p467 .nil))))) (by decide +kernel)
private theorem p7386027767 : Nat.Prime 7386027767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (12351217, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p12351217 .nil)))) (by decide +kernel)
private theorem row21484 : Covered 21484 21485 :=
  one (certified_pair (j:=21484) (d:=405) p7386026957 p7386027767 (by decide +kernel))
private theorem p477857 : Nat.Prime 477857 :=
  certified_prime (a:=3) (f:=[(2, 5), (109, 1), (137, 1)]) (.cons p2 (.cons p109 (.cons p137 .nil))) (by decide +kernel)
private theorem p7386713507 : Nat.Prime 7386713507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (131, 1), (477857, 1)]) (.cons p2 (.cons p59 (.cons p131 (.cons p477857 .nil)))) (by decide +kernel)
private theorem p29387 : Nat.Prime 29387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2099, 1)]) (.cons p2 (.cons p7 (.cons p2099 .nil))) (by decide +kernel)
private theorem p7386716321 : Nat.Prime 7386716321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (1571, 1), (29387, 1)]) (.cons p2 (.cons p5 (.cons p1571 (.cons p29387 .nil)))) (by decide +kernel)
private theorem row21485 : Covered 21485 21486 :=
  one (certified_pair (j:=21485) (d:=1407) p7386713507 p7386716321 (by decide +kernel))
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p81517 : Nat.Prime 81517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6793, 1)]) (.cons p2 (.cons p3 (.cons p6793 .nil))) (by decide +kernel)
private theorem p1304273 : Nat.Prime 1304273 :=
  certified_prime (a:=3) (f:=[(2, 4), (81517, 1)]) (.cons p2 (.cons p81517 .nil)) (by decide +kernel)
private theorem p7387402273 : Nat.Prime 7387402273 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 5), (3, 1), (59, 1), (1304273, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1304273 .nil)))) (by decide +kernel)
private theorem p209393 : Nat.Prime 209393 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (569, 1)]) (.cons p2 (.cons p23 (.cons p569 .nil))) (by decide +kernel)
private theorem p418787 : Nat.Prime 418787 :=
  certified_prime (a:=2) (f:=[(2, 1), (209393, 1)]) (.cons p2 (.cons p209393 .nil)) (by decide +kernel)
private theorem p175890541 : Nat.Prime 175890541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (418787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p418787 .nil))))) (by decide +kernel)
private theorem p7387402723 : Nat.Prime 7387402723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (175890541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p175890541 .nil)))) (by decide +kernel)
private theorem row21486 : Covered 21486 21487 :=
  one (certified_pair (j:=21486) (d:=225) p7387402273 p7387402723 (by decide +kernel))
private theorem p16607 : Nat.Prime 16607 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (23, 1)]) (.cons p2 (.cons p19 (.cons p23 .nil))) (by decide +kernel)
private theorem p7388088947 : Nat.Prime 7388088947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (739, 1), (16607, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p739 (.cons p16607 .nil))))) (by decide +kernel)
private theorem p4015267 : Nat.Prime 4015267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p7388091281 : Nat.Prime 7388091281 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (4015267, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p4015267 .nil)))) (by decide +kernel)
private theorem row21487 : Covered 21487 21488 :=
  one (certified_pair (j:=21487) (d:=1167) p7388088947 p7388091281 (by decide +kernel))
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p41981689 : Nat.Prime 41981689 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 2), (7, 1), (31, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p2687 .nil))))) (by decide +kernel)
private theorem p923597159 : Nat.Prime 923597159 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (41981689, 1)]) (.cons p2 (.cons p11 (.cons p41981689 .nil))) (by decide +kernel)
private theorem p7388777273 : Nat.Prime 7388777273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (923597159, 1)]) (.cons p2 (.cons p923597159 .nil)) (by decide +kernel)
private theorem p7388778251 : Nat.Prime 7388778251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (1187, 1), (3557, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1187 (.cons p3557 .nil))))) (by decide +kernel)
private theorem row21488 : Covered 21488 21489 :=
  one (certified_pair (j:=21488) (d:=489) p7388777273 p7388778251 (by decide +kernel))
private theorem p828787 : Nat.Prime 828787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (2819, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2819 .nil)))) (by decide +kernel)
private theorem p7389464893 : Nat.Prime 7389464893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (743, 1), (828787, 1)]) (.cons p2 (.cons p3 (.cons p743 (.cons p828787 .nil)))) (by decide +kernel)
private theorem p8513 : Nat.Prime 8513 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p629963 : Nat.Prime 629963 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (8513, 1)]) (.cons p2 (.cons p37 (.cons p8513 .nil))) (by decide +kernel)
private theorem p7389465991 : Nat.Prime 7389465991 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (23, 1), (629963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 (.cons p629963 .nil)))))) (by decide +kernel)
private theorem row21489 : Covered 21489 21490 :=
  one (certified_pair (j:=21489) (d:=549) p7389464893 p7389465991 (by decide +kernel))
private theorem p7759 : Nat.Prime 7759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p7390152659 : Nat.Prime 7390152659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (7759, 1), (9719, 1)]) (.cons p2 (.cons p7 (.cons p7759 (.cons p9719 .nil)))) (by decide +kernel)
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p91753 : Nat.Prime 91753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (3823, 1)]) (.cons p2 (.cons p3 (.cons p3823 .nil))) (by decide +kernel)
private theorem p461884603 : Nat.Prime 461884603 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (839, 1), (91753, 1)]) (.cons p2 (.cons p3 (.cons p839 (.cons p91753 .nil)))) (by decide +kernel)
private theorem p7390153649 : Nat.Prime 7390153649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (461884603, 1)]) (.cons p2 (.cons p461884603 .nil)) (by decide +kernel)
private theorem row21490 : Covered 21490 21491 :=
  one (certified_pair (j:=21490) (d:=495) p7390152659 p7390153649 (by decide +kernel))
private theorem p87671 : Nat.Prime 87671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p797 .nil)))) (by decide +kernel)
private theorem p7390840643 : Nat.Prime 7390840643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (61, 1), (691, 1), (87671, 1)]) (.cons p2 (.cons p61 (.cons p691 (.cons p87671 .nil)))) (by decide +kernel)
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p9623491 : Nat.Prime 9623491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (59, 1), (5437, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p5437 .nil))))) (by decide +kernel)
private theorem p115481893 : Nat.Prime 115481893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (9623491, 1)]) (.cons p2 (.cons p3 (.cons p9623491 .nil))) (by decide +kernel)
private theorem p7390841153 : Nat.Prime 7390841153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (115481893, 1)]) (.cons p2 (.cons p115481893 .nil)) (by decide +kernel)
private theorem row21491 : Covered 21491 21492 :=
  one (certified_pair (j:=21491) (d:=255) p7390840643 p7390841153 (by decide +kernel))
private theorem p1855303 : Nat.Prime 1855303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p829 .nil)))) (by decide +kernel)
private theorem p7421213 : Nat.Prime 7421213 :=
  certified_prime (a:=2) (f:=[(2, 2), (1855303, 1)]) (.cons p2 (.cons p1855303 .nil)) (by decide +kernel)
private theorem p14842427 : Nat.Prime 14842427 :=
  certified_prime (a:=2) (f:=[(2, 1), (7421213, 1)]) (.cons p2 (.cons p7421213 .nil)) (by decide +kernel)
private theorem p7391528647 : Nat.Prime 7391528647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (14842427, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p14842427 .nil)))) (by decide +kernel)
private theorem p849601 : Nat.Prime 849601 :=
  certified_prime (a:=31) (f:=[(2, 6), (3, 2), (5, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p7391528701 : Nat.Prime 7391528701 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (29, 1), (849601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p849601 .nil))))) (by decide +kernel)
private theorem row21492 : Covered 21492 21493 :=
  one (certified_pair (j:=21492) (d:=27) p7391528647 p7391528701 (by decide +kernel))
private theorem p42979 : Nat.Prime 42979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p336009823 : Nat.Prime 336009823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1303, 1), (42979, 1)]) (.cons p2 (.cons p3 (.cons p1303 (.cons p42979 .nil)))) (by decide +kernel)
private theorem p7392216107 : Nat.Prime 7392216107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (336009823, 1)]) (.cons p2 (.cons p11 (.cons p336009823 .nil))) (by decide +kernel)
private theorem p2304307 : Nat.Prime 2304307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (313, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p409 .nil)))) (by decide +kernel)
private theorem p7392216857 : Nat.Prime 7392216857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (401, 1), (2304307, 1)]) (.cons p2 (.cons p401 (.cons p2304307 .nil))) (by decide +kernel)
private theorem row21493 : Covered 21493 21494 :=
  one (certified_pair (j:=21493) (d:=375) p7392216107 p7392216857 (by decide +kernel))
private theorem p21499 : Nat.Prime 21499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3583, 1)]) (.cons p2 (.cons p3 (.cons p3583 .nil))) (by decide +kernel)
private theorem p1848226033 : Nat.Prime 1848226033 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (199, 1), (21499, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p21499 .nil)))) (by decide +kernel)
private theorem p7392904133 : Nat.Prime 7392904133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1848226033, 1)]) (.cons p2 (.cons p1848226033 .nil)) (by decide +kernel)
private theorem p56443 : Nat.Prime 56443 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p409 .nil)))) (by decide +kernel)
private theorem p19980823 : Nat.Prime 19980823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (56443, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p56443 .nil)))) (by decide +kernel)
private theorem p7392904511 : Nat.Prime 7392904511 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (37, 1), (19980823, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p19980823 .nil)))) (by decide +kernel)
private theorem row21494 : Covered 21494 21495 :=
  one (certified_pair (j:=21494) (d:=189) p7392904133 p7392904511 (by decide +kernel))
private theorem p11717 : Nat.Prime 11717 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (101, 1)]) (.cons p2 (.cons p29 (.cons p101 .nil))) (by decide +kernel)
private theorem p7393591039 : Nat.Prime 7393591039 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (251, 1), (419, 1), (11717, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p419 (.cons p11717 .nil))))) (by decide +kernel)
private theorem p568913 : Nat.Prime 568913 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 2), (37, 1)]) (.cons p2 (.cons p31 (.cons p37 .nil))) (by decide +kernel)
private theorem p7393593349 : Nat.Prime 7393593349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (19, 2), (568913, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p568913 .nil)))) (by decide +kernel)
private theorem row21495 : Covered 21495 21496 :=
  one (certified_pair (j:=21495) (d:=1155) p7393591039 p7393593349 (by decide +kernel))
private theorem p100403 : Nat.Prime 100403 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (2953, 1)]) (.cons p2 (.cons p17 (.cons p2953 .nil))) (by decide +kernel)
private theorem p7394279339 : Nat.Prime 7394279339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (1601, 1), (100403, 1)]) (.cons p2 (.cons p23 (.cons p1601 (.cons p100403 .nil)))) (by decide +kernel)
private theorem p35977 : Nat.Prime 35977 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p1499 .nil))) (by decide +kernel)
private theorem p7394280857 : Nat.Prime 7394280857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (1117, 1), (35977, 1)]) (.cons p2 (.cons p23 (.cons p1117 (.cons p35977 .nil)))) (by decide +kernel)
private theorem row21496 : Covered 21496 21497 :=
  one (certified_pair (j:=21496) (d:=759) p7394279339 p7394280857 (by decide +kernel))
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p23081 : Nat.Prime 23081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (577, 1)]) (.cons p2 (.cons p5 (.cons p577 .nil))) (by decide +kernel)
private theorem p63749723 : Nat.Prime 63749723 :=
  certified_prime (a:=2) (f:=[(2, 1), (1381, 1), (23081, 1)]) (.cons p2 (.cons p1381 (.cons p23081 .nil))) (by decide +kernel)
private theorem p7394967869 : Nat.Prime 7394967869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (63749723, 1)]) (.cons p2 (.cons p29 (.cons p63749723 .nil))) (by decide +kernel)
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p28297 : Nat.Prime 28297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p7394968199 : Nat.Prime 7394968199 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (41, 1), (3187, 1), (28297, 1)]) (.cons p2 (.cons p41 (.cons p3187 (.cons p28297 .nil)))) (by decide +kernel)
private theorem row21497 : Covered 21497 21498 :=
  one (certified_pair (j:=21497) (d:=165) p7394967869 p7394968199 (by decide +kernel))
private theorem p6847829 : Nat.Prime 6847829 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (19, 1), (29, 1), (239, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p29 (.cons p239 .nil))))) (by decide +kernel)
private theorem p205434871 : Nat.Prime 205434871 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (6847829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6847829 .nil)))) (by decide +kernel)
private theorem p1232609227 : Nat.Prime 1232609227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (205434871, 1)]) (.cons p2 (.cons p3 (.cons p205434871 .nil))) (by decide +kernel)
private theorem p7395655363 : Nat.Prime 7395655363 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1232609227, 1)]) (.cons p2 (.cons p3 (.cons p1232609227 .nil))) (by decide +kernel)
private theorem p7703809 : Nat.Prime 7703809 :=
  certified_prime (a:=19) (f:=[(2, 8), (3, 1), (7, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p7395656641 : Nat.Prime 7395656641 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 6), (3, 1), (5, 1), (7703809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7703809 .nil)))) (by decide +kernel)
private theorem row21498 : Covered 21498 21499 :=
  one (certified_pair (j:=21498) (d:=639) p7395655363 p7395656641 (by decide +kernel))
private theorem p40639 : Nat.Prime 40639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p521 .nil)))) (by decide +kernel)
private theorem p162557 : Nat.Prime 162557 :=
  certified_prime (a:=2) (f:=[(2, 2), (40639, 1)]) (.cons p2 (.cons p40639 .nil)) (by decide +kernel)
private theorem p7396343501 : Nat.Prime 7396343501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (13, 1), (162557, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p162557 .nil))))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p1404547 : Nat.Prime 1404547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (1637, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p1637 .nil))))) (by decide +kernel)
private theorem p7396344503 : Nat.Prime 7396344503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2633, 1), (1404547, 1)]) (.cons p2 (.cons p2633 (.cons p1404547 .nil))) (by decide +kernel)
private theorem row21499 : Covered 21499 21500 :=
  one (certified_pair (j:=21499) (d:=501) p7396343501 p7396344503 (by decide +kernel))
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p193741 : Nat.Prime 193741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (3229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3229 .nil)))) (by decide +kernel)
private theorem p32161007 : Nat.Prime 32161007 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (193741, 1)]) (.cons p2 (.cons p83 (.cons p193741 .nil))) (by decide +kernel)
private theorem p7397031611 : Nat.Prime 7397031611 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (32161007, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p32161007 .nil)))) (by decide +kernel)
private theorem p181549 : Nat.Prime 181549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (41, 2)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p7397032457 : Nat.Prime 7397032457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (463, 1), (181549, 1)]) (.cons p2 (.cons p11 (.cons p463 (.cons p181549 .nil)))) (by decide +kernel)
private theorem row21500 : Covered 21500 21501 :=
  one (certified_pair (j:=21500) (d:=423) p7397031611 p7397032457 (by decide +kernel))
private theorem p7237 : Nat.Prime 7237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p14010833 : Nat.Prime 14010833 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 2), (7237, 1)]) (.cons p2 (.cons p11 (.cons p7237 .nil))) (by decide +kernel)
private theorem p28021667 : Nat.Prime 28021667 :=
  certified_prime (a:=2) (f:=[(2, 1), (14010833, 1)]) (.cons p2 (.cons p14010833 .nil)) (by decide +kernel)
private theorem p7397720089 : Nat.Prime 7397720089 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (28021667, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p28021667 .nil)))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p176136193 : Nat.Prime 176136193 :=
  certified_prime (a:=5) (f:=[(2, 13), (3, 2), (2389, 1)]) (.cons p2 (.cons p3 (.cons p2389 .nil))) (by decide +kernel)
private theorem p7397720107 : Nat.Prime 7397720107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (176136193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p176136193 .nil)))) (by decide +kernel)
private theorem row21501 : Covered 21501 21502 :=
  one (certified_pair (j:=21501) (d:=9) p7397720089 p7397720107 (by decide +kernel))
private theorem p7398407969 : Nat.Prime 7398407969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (2971, 1), (11117, 1)]) (.cons p2 (.cons p7 (.cons p2971 (.cons p11117 .nil)))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p34651 : Nat.Prime 34651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p1801853 : Nat.Prime 1801853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (34651, 1)]) (.cons p2 (.cons p13 (.cons p34651 .nil))) (by decide +kernel)
private theorem p7398408419 : Nat.Prime 7398408419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2053, 1), (1801853, 1)]) (.cons p2 (.cons p2053 (.cons p1801853 .nil))) (by decide +kernel)
private theorem row21502 : Covered 21502 21503 :=
  one (certified_pair (j:=21502) (d:=225) p7398407969 p7398408419 (by decide +kernel))
private theorem p33031679 : Nat.Prime 33031679 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (227, 1), (2347, 1)]) (.cons p2 (.cons p31 (.cons p227 (.cons p2347 .nil)))) (by decide +kernel)
private theorem p7399096097 : Nat.Prime 7399096097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (33031679, 1)]) (.cons p2 (.cons p7 (.cons p33031679 .nil))) (by decide +kernel)
private theorem p588257 : Nat.Prime 588257 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (593, 1)]) (.cons p2 (.cons p31 (.cons p593 .nil))) (by decide +kernel)
private theorem p7399096547 : Nat.Prime 7399096547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (331, 1), (588257, 1)]) (.cons p2 (.cons p19 (.cons p331 (.cons p588257 .nil)))) (by decide +kernel)
private theorem row21503 : Covered 21503 21504 :=
  one (certified_pair (j:=21503) (d:=225) p7399096097 p7399096547 (by decide +kernel))

theorem block20992 : Covered 20992 21504 :=
  (join (join (join (join (join (join (join (join (join row20992 row20993) (join row20994 row20995)) (join (join row20996 row20997) (join row20998 row20999))) (join (join (join row21000 row21001) (join row21002 row21003)) (join (join row21004 row21005) (join row21006 row21007)))) (join (join (join (join row21008 row21009) (join row21010 row21011)) (join (join row21012 row21013) (join row21014 row21015))) (join (join (join row21016 row21017) (join row21018 row21019)) (join (join row21020 row21021) (join row21022 row21023))))) (join (join (join (join (join row21024 row21025) (join row21026 row21027)) (join (join row21028 row21029) (join row21030 row21031))) (join (join (join row21032 row21033) (join row21034 row21035)) (join (join row21036 row21037) (join row21038 row21039)))) (join (join (join (join row21040 row21041) (join row21042 row21043)) (join (join row21044 row21045) (join row21046 row21047))) (join (join (join row21048 row21049) (join row21050 row21051)) (join (join row21052 row21053) (join row21054 row21055)))))) (join (join (join (join (join (join row21056 row21057) (join row21058 row21059)) (join (join row21060 row21061) (join row21062 row21063))) (join (join (join row21064 row21065) (join row21066 row21067)) (join (join row21068 row21069) (join row21070 row21071)))) (join (join (join (join row21072 row21073) (join row21074 row21075)) (join (join row21076 row21077) (join row21078 row21079))) (join (join (join row21080 row21081) (join row21082 row21083)) (join (join row21084 row21085) (join row21086 row21087))))) (join (join (join (join (join row21088 row21089) (join row21090 row21091)) (join (join row21092 row21093) (join row21094 row21095))) (join (join (join row21096 row21097) (join row21098 row21099)) (join (join row21100 row21101) (join row21102 row21103)))) (join (join (join (join row21104 row21105) (join row21106 row21107)) (join (join row21108 row21109) (join row21110 row21111))) (join (join (join row21112 row21113) (join row21114 row21115)) (join (join row21116 row21117) (join row21118 row21119))))))) (join (join (join (join (join (join (join row21120 row21121) (join row21122 row21123)) (join (join row21124 row21125) (join row21126 row21127))) (join (join (join row21128 row21129) (join row21130 row21131)) (join (join row21132 row21133) (join row21134 row21135)))) (join (join (join (join row21136 row21137) (join row21138 row21139)) (join (join row21140 row21141) (join row21142 row21143))) (join (join (join row21144 row21145) (join row21146 row21147)) (join (join row21148 row21149) (join row21150 row21151))))) (join (join (join (join (join row21152 row21153) (join row21154 row21155)) (join (join row21156 row21157) (join row21158 row21159))) (join (join (join row21160 row21161) (join row21162 row21163)) (join (join row21164 row21165) (join row21166 row21167)))) (join (join (join (join row21168 row21169) (join row21170 row21171)) (join (join row21172 row21173) (join row21174 row21175))) (join (join (join row21176 row21177) (join row21178 row21179)) (join (join row21180 row21181) (join row21182 row21183)))))) (join (join (join (join (join (join row21184 row21185) (join row21186 row21187)) (join (join row21188 row21189) (join row21190 row21191))) (join (join (join row21192 row21193) (join row21194 row21195)) (join (join row21196 row21197) (join row21198 row21199)))) (join (join (join (join row21200 row21201) (join row21202 row21203)) (join (join row21204 row21205) (join row21206 row21207))) (join (join (join row21208 row21209) (join row21210 row21211)) (join (join row21212 row21213) (join row21214 row21215))))) (join (join (join (join (join row21216 row21217) (join row21218 row21219)) (join (join row21220 row21221) (join row21222 row21223))) (join (join (join row21224 row21225) (join row21226 row21227)) (join (join row21228 row21229) (join row21230 row21231)))) (join (join (join (join row21232 row21233) (join row21234 row21235)) (join (join row21236 row21237) (join row21238 row21239))) (join (join (join row21240 row21241) (join row21242 row21243)) (join (join row21244 row21245) (join row21246 row21247)))))))) (join (join (join (join (join (join (join (join row21248 row21249) (join row21250 row21251)) (join (join row21252 row21253) (join row21254 row21255))) (join (join (join row21256 row21257) (join row21258 row21259)) (join (join row21260 row21261) (join row21262 row21263)))) (join (join (join (join row21264 row21265) (join row21266 row21267)) (join (join row21268 row21269) (join row21270 row21271))) (join (join (join row21272 row21273) (join row21274 row21275)) (join (join row21276 row21277) (join row21278 row21279))))) (join (join (join (join (join row21280 row21281) (join row21282 row21283)) (join (join row21284 row21285) (join row21286 row21287))) (join (join (join row21288 row21289) (join row21290 row21291)) (join (join row21292 row21293) (join row21294 row21295)))) (join (join (join (join row21296 row21297) (join row21298 row21299)) (join (join row21300 row21301) (join row21302 row21303))) (join (join (join row21304 row21305) (join row21306 row21307)) (join (join row21308 row21309) (join row21310 row21311)))))) (join (join (join (join (join (join row21312 row21313) (join row21314 row21315)) (join (join row21316 row21317) (join row21318 row21319))) (join (join (join row21320 row21321) (join row21322 row21323)) (join (join row21324 row21325) (join row21326 row21327)))) (join (join (join (join row21328 row21329) (join row21330 row21331)) (join (join row21332 row21333) (join row21334 row21335))) (join (join (join row21336 row21337) (join row21338 row21339)) (join (join row21340 row21341) (join row21342 row21343))))) (join (join (join (join (join row21344 row21345) (join row21346 row21347)) (join (join row21348 row21349) (join row21350 row21351))) (join (join (join row21352 row21353) (join row21354 row21355)) (join (join row21356 row21357) (join row21358 row21359)))) (join (join (join (join row21360 row21361) (join row21362 row21363)) (join (join row21364 row21365) (join row21366 row21367))) (join (join (join row21368 row21369) (join row21370 row21371)) (join (join row21372 row21373) (join row21374 row21375))))))) (join (join (join (join (join (join (join row21376 row21377) (join row21378 row21379)) (join (join row21380 row21381) (join row21382 row21383))) (join (join (join row21384 row21385) (join row21386 row21387)) (join (join row21388 row21389) (join row21390 row21391)))) (join (join (join (join row21392 row21393) (join row21394 row21395)) (join (join row21396 row21397) (join row21398 row21399))) (join (join (join row21400 row21401) (join row21402 row21403)) (join (join row21404 row21405) (join row21406 row21407))))) (join (join (join (join (join row21408 row21409) (join row21410 row21411)) (join (join row21412 row21413) (join row21414 row21415))) (join (join (join row21416 row21417) (join row21418 row21419)) (join (join row21420 row21421) (join row21422 row21423)))) (join (join (join (join row21424 row21425) (join row21426 row21427)) (join (join row21428 row21429) (join row21430 row21431))) (join (join (join row21432 row21433) (join row21434 row21435)) (join (join row21436 row21437) (join row21438 row21439)))))) (join (join (join (join (join (join row21440 row21441) (join row21442 row21443)) (join (join row21444 row21445) (join row21446 row21447))) (join (join (join row21448 row21449) (join row21450 row21451)) (join (join row21452 row21453) (join row21454 row21455)))) (join (join (join (join row21456 row21457) (join row21458 row21459)) (join (join row21460 row21461) (join row21462 row21463))) (join (join (join row21464 row21465) (join row21466 row21467)) (join (join row21468 row21469) (join row21470 row21471))))) (join (join (join (join (join row21472 row21473) (join row21474 row21475)) (join (join row21476 row21477) (join row21478 row21479))) (join (join (join row21480 row21481) (join row21482 row21483)) (join (join row21484 row21485) (join row21486 row21487)))) (join (join (join (join row21488 row21489) (join row21490 row21491)) (join (join row21492 row21493) (join row21494 row21495))) (join (join (join row21496 row21497) (join row21498 row21499)) (join (join row21500 row21501) (join row21502 row21503)))))))))

end Erdos470PrimePairs.Finite
