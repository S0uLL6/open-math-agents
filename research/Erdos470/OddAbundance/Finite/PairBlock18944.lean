module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p7577 : Nat.Prime 7577 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1)]) (.cons p2 (.cons p947 .nil)) (by decide +kernel)
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p37897 : Nat.Prime 37897 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p1579 .nil))) (by decide +kernel)
private theorem p5742911381 : Nat.Prime 5742911381 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7577, 1), (37897, 1)]) (.cons p2 (.cons p5 (.cons p7577 (.cons p37897 .nil)))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p64921 : Nat.Prime 64921 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p541 .nil)))) (by decide +kernel)
private theorem p2871455831 : Nat.Prime 2871455831 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (4423, 1), (64921, 1)]) (.cons p2 (.cons p5 (.cons p4423 (.cons p64921 .nil)))) (by decide +kernel)
private theorem p5742911663 : Nat.Prime 5742911663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2871455831, 1)]) (.cons p2 (.cons p2871455831 .nil)) (by decide +kernel)
private theorem row18944 : Covered 18944 18945 :=
  one (certified_pair (j:=18944) (d:=141) p5742911381 p5742911663 (by decide +kernel))
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7927 : Nat.Prime 7927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p47563 : Nat.Prime 47563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7927, 1)]) (.cons p2 (.cons p3 (.cons p7927 .nil))) (by decide +kernel)
private theorem p5743517629 : Nat.Prime 5743517629 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (29, 1), (347, 1), (47563, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p347 (.cons p47563 .nil))))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p16339 : Nat.Prime 16339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p389 .nil)))) (by decide +kernel)
private theorem p5743517959 : Nat.Prime 5743517959 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (59, 1), (331, 1), (16339, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p331 (.cons p16339 .nil))))) (by decide +kernel)
private theorem row18945 : Covered 18945 18946 :=
  one (certified_pair (j:=18945) (d:=165) p5743517629 p5743517959 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p9199 : Nat.Prime 9199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p533543 : Nat.Prime 533543 :=
  certified_prime (a:=10) (f:=[(2, 1), (29, 1), (9199, 1)]) (.cons p2 (.cons p29 (.cons p9199 .nil))) (by decide +kernel)
private theorem p5744123939 : Nat.Prime 5744123939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (769, 1), (533543, 1)]) (.cons p2 (.cons p7 (.cons p769 (.cons p533543 .nil)))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p8219 : Nat.Prime 8219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p587 .nil))) (by decide +kernel)
private theorem p197257 : Nat.Prime 197257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (8219, 1)]) (.cons p2 (.cons p3 (.cons p8219 .nil))) (by decide +kernel)
private theorem p13807991 : Nat.Prime 13807991 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (197257, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p197257 .nil)))) (by decide +kernel)
private theorem p5744124257 : Nat.Prime 5744124257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (13, 1), (13807991, 1)]) (.cons p2 (.cons p13 (.cons p13807991 .nil))) (by decide +kernel)
private theorem row18946 : Covered 18946 18947 :=
  one (certified_pair (j:=18946) (d:=159) p5744123939 p5744124257 (by decide +kernel))
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p29587 : Nat.Prime 29587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4931, 1)]) (.cons p2 (.cons p3 (.cons p4931 .nil))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p48541 : Nat.Prime 48541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p809 .nil)))) (by decide +kernel)
private theorem p5744730269 : Nat.Prime 5744730269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29587, 1), (48541, 1)]) (.cons p2 (.cons p29587 (.cons p48541 .nil))) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p21569 : Nat.Prime 21569 :=
  certified_prime (a:=3) (f:=[(2, 6), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p5744730599 : Nat.Prime 5744730599 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (19, 1), (43, 1), (163, 1), (21569, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p163 (.cons p21569 .nil))))) (by decide +kernel)
private theorem row18947 : Covered 18947 18948 :=
  one (certified_pair (j:=18947) (d:=165) p5744730269 p5744730599 (by decide +kernel))
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p5745336763 : Nat.Prime 5745336763 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (11, 2), (17, 2), (139, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p139 (.cons p197 .nil)))))) (by decide +kernel)
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p6089 : Nat.Prime 6089 :=
  certified_prime (a:=3) (f:=[(2, 3), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p5745336841 : Nat.Prime 5745336841 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (2621, 1), (6089, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2621 (.cons p6089 .nil))))) (by decide +kernel)
private theorem row18948 : Covered 18948 18949 :=
  one (certified_pair (j:=18948) (d:=39) p5745336763 p5745336841 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p65294809 : Nat.Prime 65294809 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1579, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p1579 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p5745943193 : Nat.Prime 5745943193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (65294809, 1)]) (.cons p2 (.cons p11 (.cons p65294809 .nil))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p11519 : Nat.Prime 11519 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p161267 : Nat.Prime 161267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11519, 1)]) (.cons p2 (.cons p7 (.cons p11519 .nil))) (by decide +kernel)
private theorem p5745943211 : Nat.Prime 5745943211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (509, 1), (161267, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p509 (.cons p161267 .nil))))) (by decide +kernel)
private theorem row18949 : Covered 18949 18950 :=
  one (certified_pair (j:=18949) (d:=9) p5745943193 p5745943211 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p186649 : Nat.Prime 186649 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p101 .nil))))) (by decide +kernel)
private theorem p66820343 : Nat.Prime 66820343 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (186649, 1)]) (.cons p2 (.cons p179 (.cons p186649 .nil))) (by decide +kernel)
private theorem p5746549499 : Nat.Prime 5746549499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (66820343, 1)]) (.cons p2 (.cons p43 (.cons p66820343 .nil))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p3760831 : Nat.Prime 3760831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (4643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4643 .nil)))) (by decide +kernel)
private theorem p5746549769 : Nat.Prime 5746549769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (191, 1), (3760831, 1)]) (.cons p2 (.cons p191 (.cons p3760831 .nil))) (by decide +kernel)
private theorem row18950 : Covered 18950 18951 :=
  one (certified_pair (j:=18950) (d:=135) p5746549499 p5746549769 (by decide +kernel))
private theorem p5659 : Nat.Prime 5659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p5747155903 : Nat.Prime 5747155903 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (5659, 1), (6269, 1)]) (.cons p2 (.cons p3 (.cons p5659 (.cons p6269 .nil)))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p38561 : Nat.Prime 38561 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p231367 : Nat.Prime 231367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (38561, 1)]) (.cons p2 (.cons p3 (.cons p38561 .nil))) (by decide +kernel)
private theorem p478929691 : Nat.Prime 478929691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (231367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p231367 .nil))))) (by decide +kernel)
private theorem p5747156293 : Nat.Prime 5747156293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (478929691, 1)]) (.cons p2 (.cons p3 (.cons p478929691 .nil))) (by decide +kernel)
private theorem row18951 : Covered 18951 18952 :=
  one (certified_pair (j:=18951) (d:=195) p5747155903 p5747156293 (by decide +kernel))
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p5747762177 : Nat.Prime 5747762177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 10), (13, 1), (113, 1), (3821, 1)]) (.cons p2 (.cons p13 (.cons p113 (.cons p3821 .nil)))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p35863 : Nat.Prime 35863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p139 .nil)))) (by decide +kernel)
private theorem p5747763011 : Nat.Prime 5747763011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (31, 1), (47, 1), (35863, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p47 (.cons p35863 .nil)))))) (by decide +kernel)
private theorem row18952 : Covered 18952 18953 :=
  one (certified_pair (j:=18952) (d:=417) p5747762177 p5747763011 (by decide +kernel))
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8069 : Nat.Prime 8069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1)]) (.cons p2 (.cons p2017 .nil)) (by decide +kernel)
private theorem p16139 : Nat.Prime 16139 :=
  certified_prime (a:=2) (f:=[(2, 1), (8069, 1)]) (.cons p2 (.cons p8069 .nil)) (by decide +kernel)
private theorem p129113 : Nat.Prime 129113 :=
  certified_prime (a:=3) (f:=[(2, 3), (16139, 1)]) (.cons p2 (.cons p16139 .nil)) (by decide +kernel)
private theorem p5748368987 : Nat.Prime 5748368987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (113, 1), (197, 1), (129113, 1)]) (.cons p2 (.cons p113 (.cons p197 (.cons p129113 .nil)))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p29599 : Nat.Prime 29599 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (4933, 1)]) (.cons p2 (.cons p3 (.cons p4933 .nil))) (by decide +kernel)
private theorem p1006367 : Nat.Prime 1006367 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (29599, 1)]) (.cons p2 (.cons p17 (.cons p29599 .nil))) (by decide +kernel)
private theorem p6038203 : Nat.Prime 6038203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1006367, 1)]) (.cons p2 (.cons p3 (.cons p1006367 .nil))) (by decide +kernel)
private theorem p5748369257 : Nat.Prime 5748369257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (6038203, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p6038203 .nil)))) (by decide +kernel)
private theorem row18953 : Covered 18953 18954 :=
  one (certified_pair (j:=18953) (d:=135) p5748368987 p5748369257 (by decide +kernel))
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p475751 : Nat.Prime 475751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (11, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p173 .nil)))) (by decide +kernel)
private theorem p18078539 : Nat.Prime 18078539 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (475751, 1)]) (.cons p2 (.cons p19 (.cons p475751 .nil))) (by decide +kernel)
private theorem p5748975403 : Nat.Prime 5748975403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (18078539, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p18078539 .nil)))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p75209 : Nat.Prime 75209 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5748975961 : Nat.Prime 5748975961 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (13, 1), (75209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p75209 .nil)))))) (by decide +kernel)
private theorem row18954 : Covered 18954 18955 :=
  one (certified_pair (j:=18954) (d:=279) p5748975403 p5748975961 (by decide +kernel))
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p30260959 : Nat.Prime 30260959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (19, 1), (2917, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p2917 .nil)))))) (by decide +kernel)
private theorem p5749582211 : Nat.Prime 5749582211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (30260959, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p30260959 .nil)))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p11229653 : Nat.Prime 11229653 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (389, 1), (1031, 1)]) (.cons p2 (.cons p7 (.cons p389 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p5749582337 : Nat.Prime 5749582337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 9), (11229653, 1)]) (.cons p2 (.cons p11229653 .nil)) (by decide +kernel)
private theorem row18955 : Covered 18955 18956 :=
  one (certified_pair (j:=18955) (d:=63) p5749582211 p5749582337 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p75660373 : Nat.Prime 75660373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (769, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p769 (.cons p911 .nil)))) (by decide +kernel)
private theorem p5750188349 : Nat.Prime 5750188349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (75660373, 1)]) (.cons p2 (.cons p19 (.cons p75660373 .nil))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6389 : Nat.Prime 6389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1597, 1)]) (.cons p2 (.cons p1597 .nil)) (by decide +kernel)
private theorem p5750189447 : Nat.Prime 5750189447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (103, 1), (257, 1), (6389, 1)]) (.cons p2 (.cons p17 (.cons p103 (.cons p257 (.cons p6389 .nil))))) (by decide +kernel)
private theorem row18956 : Covered 18956 18957 :=
  one (certified_pair (j:=18956) (d:=549) p5750188349 p5750189447 (by decide +kernel))
private theorem p254911 : Nat.Prime 254911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p293 .nil))))) (by decide +kernel)
private theorem p2549111 : Nat.Prime 2549111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (254911, 1)]) (.cons p2 (.cons p5 (.cons p254911 .nil))) (by decide +kernel)
private theorem p5750794417 : Nat.Prime 5750794417 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (47, 1), (2549111, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p2549111 .nil)))) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p20759 : Nat.Prime 20759 :=
  certified_prime (a:=7) (f:=[(2, 1), (97, 1), (107, 1)]) (.cons p2 (.cons p97 (.cons p107 .nil))) (by decide +kernel)
private theorem p41519 : Nat.Prime 41519 :=
  certified_prime (a:=7) (f:=[(2, 1), (20759, 1)]) (.cons p2 (.cons p20759 .nil)) (by decide +kernel)
private theorem p5750796691 : Nat.Prime 5750796691 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (3, 6), (5, 1), (19, 1), (41519, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p41519 .nil))))) (by decide +kernel)
private theorem row18957 : Covered 18957 18958 :=
  one (certified_pair (j:=18957) (d:=1137) p5750794417 p5750796691 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p9203 : Nat.Prime 9203 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p43 (.cons p107 .nil))) (by decide +kernel)
private theorem p1049143 : Nat.Prime 1049143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (9203, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p9203 .nil)))) (by decide +kernel)
private theorem p5751401927 : Nat.Prime 5751401927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2741, 1), (1049143, 1)]) (.cons p2 (.cons p2741 (.cons p1049143 .nil))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p8501 : Nat.Prime 8501 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 3), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p5751402557 : Nat.Prime 5751402557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (79, 1), (2141, 1), (8501, 1)]) (.cons p2 (.cons p79 (.cons p2141 (.cons p8501 .nil)))) (by decide +kernel)
private theorem row18958 : Covered 18958 18959 :=
  one (certified_pair (j:=18958) (d:=315) p5751401927 p5751402557 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p102451 : Nat.Prime 102451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p683 .nil)))) (by decide +kernel)
private theorem p719001119 : Nat.Prime 719001119 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 2), (29, 1), (102451, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p102451 .nil)))) (by decide +kernel)
private theorem p5752008953 : Nat.Prime 5752008953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (719001119, 1)]) (.cons p2 (.cons p719001119 .nil)) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p145879 : Nat.Prime 145879 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (41, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p593 .nil)))) (by decide +kernel)
private theorem p5752008971 : Nat.Prime 5752008971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (3943, 1), (145879, 1)]) (.cons p2 (.cons p5 (.cons p3943 (.cons p145879 .nil)))) (by decide +kernel)
private theorem row18959 : Covered 18959 18960 :=
  one (certified_pair (j:=18959) (d:=9) p5752008953 p5752008971 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p5846153 : Nat.Prime 5846153 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (67, 1), (839, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p839 .nil)))) (by decide +kernel)
private theorem p958769093 : Nat.Prime 958769093 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (5846153, 1)]) (.cons p2 (.cons p41 (.cons p5846153 .nil))) (by decide +kernel)
private theorem p5752614559 : Nat.Prime 5752614559 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 1), (958769093, 1)]) (.cons p2 (.cons p3 (.cons p958769093 .nil))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p53264971 : Nat.Prime 53264971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (173, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p173 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p5752616869 : Nat.Prime 5752616869 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 3), (53264971, 1)]) (.cons p2 (.cons p3 (.cons p53264971 .nil))) (by decide +kernel)
private theorem row18960 : Covered 18960 18961 :=
  one (certified_pair (j:=18960) (d:=1155) p5752614559 p5752616869 (by decide +kernel))
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p14461 : Nat.Prime 14461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p36412799 : Nat.Prime 36412799 :=
  certified_prime (a:=11) (f:=[(2, 1), (1259, 1), (14461, 1)]) (.cons p2 (.cons p1259 (.cons p14461 .nil))) (by decide +kernel)
private theorem p5753222243 : Nat.Prime 5753222243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (79, 1), (36412799, 1)]) (.cons p2 (.cons p79 (.cons p36412799 .nil))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p181421 : Nat.Prime 181421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p193 .nil)))) (by decide +kernel)
private theorem p5753222753 : Nat.Prime 5753222753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (991, 1), (181421, 1)]) (.cons p2 (.cons p991 (.cons p181421 .nil))) (by decide +kernel)
private theorem row18961 : Covered 18961 18962 :=
  one (certified_pair (j:=18961) (d:=255) p5753222243 p5753222753 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p36389 : Nat.Prime 36389 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (827, 1)]) (.cons p2 (.cons p11 (.cons p827 .nil))) (by decide +kernel)
private theorem p5753828681 : Nat.Prime 5753828681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (59, 1), (67, 1), (36389, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p67 (.cons p36389 .nil))))) (by decide +kernel)
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p5647 : Nat.Prime 5647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p941 .nil))) (by decide +kernel)
private theorem p5753829947 : Nat.Prime 5753829947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (131, 1), (3889, 1), (5647, 1)]) (.cons p2 (.cons p131 (.cons p3889 (.cons p5647 .nil)))) (by decide +kernel)
private theorem row18962 : Covered 18962 18963 :=
  one (certified_pair (j:=18962) (d:=633) p5753828681 p5753829947 (by decide +kernel))
private theorem p6421 : Nat.Prime 6421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p29873 : Nat.Prime 29873 :=
  certified_prime (a:=3) (f:=[(2, 4), (1867, 1)]) (.cons p2 (.cons p1867 .nil)) (by decide +kernel)
private theorem p5754435991 : Nat.Prime 5754435991 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (6421, 1), (29873, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6421 (.cons p29873 .nil))))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p5754436333 : Nat.Prime 5754436333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (89, 1), (317, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p89 (.cons p317 (.cons p739 .nil)))))) (by decide +kernel)
private theorem row18963 : Covered 18963 18964 :=
  one (certified_pair (j:=18963) (d:=171) p5754435991 p5754436333 (by decide +kernel))
private theorem p24809 : Nat.Prime 24809 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p115987 : Nat.Prime 115987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1487 .nil)))) (by decide +kernel)
private theorem p5755042967 : Nat.Prime 5755042967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (24809, 1), (115987, 1)]) (.cons p2 (.cons p24809 (.cons p115987 .nil))) (by decide +kernel)
private theorem p115777 : Nat.Prime 115777 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p5755043117 : Nat.Prime 5755043117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 2), (43, 1), (115777, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p115777 .nil)))) (by decide +kernel)
private theorem row18964 : Covered 18964 18965 :=
  one (certified_pair (j:=18964) (d:=75) p5755042967 p5755043117 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p12512281 : Nat.Prime 12512281 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (9479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p9479 .nil))))) (by decide +kernel)
private theorem p5755649261 : Nat.Prime 5755649261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (12512281, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p12512281 .nil)))) (by decide +kernel)
private theorem p1809953 : Nat.Prime 1809953 :=
  certified_prime (a:=3) (f:=[(2, 5), (163, 1), (347, 1)]) (.cons p2 (.cons p163 (.cons p347 .nil))) (by decide +kernel)
private theorem p54298591 : Nat.Prime 54298591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1809953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1809953 .nil)))) (by decide +kernel)
private theorem p5755650647 : Nat.Prime 5755650647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (54298591, 1)]) (.cons p2 (.cons p53 (.cons p54298591 .nil))) (by decide +kernel)
private theorem row18965 : Covered 18965 18966 :=
  one (certified_pair (j:=18965) (d:=693) p5755649261 p5755650647 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p21407 : Nat.Prime 21407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p139 .nil)))) (by decide +kernel)
private theorem p239844029 : Nat.Prime 239844029 :=
  certified_prime (a:=2) (f:=[(2, 2), (2801, 1), (21407, 1)]) (.cons p2 (.cons p2801 (.cons p21407 .nil))) (by decide +kernel)
private theorem p5756256697 : Nat.Prime 5756256697 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (239844029, 1)]) (.cons p2 (.cons p3 (.cons p239844029 .nil))) (by decide +kernel)
private theorem p7411 : Nat.Prime 7411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p43151 : Nat.Prime 43151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (863, 1)]) (.cons p2 (.cons p5 (.cons p863 .nil))) (by decide +kernel)
private theorem p5756257099 : Nat.Prime 5756257099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7411, 1), (43151, 1)]) (.cons p2 (.cons p3 (.cons p7411 (.cons p43151 .nil)))) (by decide +kernel)
private theorem row18966 : Covered 18966 18967 :=
  one (certified_pair (j:=18966) (d:=201) p5756256697 p5756257099 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5756863841 : Nat.Prime 5756863841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (13, 1), (271, 1), (1459, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p271 (.cons p1459 .nil)))))) (by decide +kernel)
private theorem p58129 : Nat.Prime 58129 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p21972763 : Nat.Prime 21972763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (58129, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p58129 .nil)))) (by decide +kernel)
private theorem p5756863907 : Nat.Prime 5756863907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (131, 1), (21972763, 1)]) (.cons p2 (.cons p131 (.cons p21972763 .nil))) (by decide +kernel)
private theorem row18967 : Covered 18967 18968 :=
  one (certified_pair (j:=18967) (d:=33) p5756863841 p5756863907 (by decide +kernel))
private theorem p359841901 : Nat.Prime 359841901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (11, 2), (23, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p431 .nil)))))) (by decide +kernel)
private theorem p5757470417 : Nat.Prime 5757470417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (359841901, 1)]) (.cons p2 (.cons p359841901 .nil)) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p32381 : Nat.Prime 32381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1619, 1)]) (.cons p2 (.cons p5 (.cons p1619 .nil))) (by decide +kernel)
private theorem p261703243 : Nat.Prime 261703243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (449, 1), (32381, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p32381 .nil)))) (by decide +kernel)
private theorem p5757471347 : Nat.Prime 5757471347 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (261703243, 1)]) (.cons p2 (.cons p11 (.cons p261703243 .nil))) (by decide +kernel)
private theorem row18968 : Covered 18968 18969 :=
  one (certified_pair (j:=18968) (d:=465) p5757470417 p5757471347 (by decide +kernel))
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6199 : Nat.Prime 6199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p25254727 : Nat.Prime 25254727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (97, 1), (6199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p6199 .nil))))) (by decide +kernel)
private theorem p5758077757 : Nat.Prime 5758077757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (25254727, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p25254727 .nil)))) (by decide +kernel)
private theorem p24481 : Nat.Prime 24481 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5758078087 : Nat.Prime 5758078087 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (73, 1), (179, 1), (24481, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p179 (.cons p24481 .nil))))) (by decide +kernel)
private theorem row18969 : Covered 18969 18970 :=
  one (certified_pair (j:=18969) (d:=165) p5758077757 p5758078087 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p39079 : Nat.Prime 39079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p1875793 : Nat.Prime 1875793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (39079, 1)]) (.cons p2 (.cons p3 (.cons p39079 .nil))) (by decide +kernel)
private theorem p5758684511 : Nat.Prime 5758684511 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (307, 1), (1875793, 1)]) (.cons p2 (.cons p5 (.cons p307 (.cons p1875793 .nil)))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p40829 : Nat.Prime 40829 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (173, 1)]) (.cons p2 (.cons p59 (.cons p173 .nil))) (by decide +kernel)
private theorem p5758685477 : Nat.Prime 5758685477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (953, 1), (40829, 1)]) (.cons p2 (.cons p37 (.cons p953 (.cons p40829 .nil)))) (by decide +kernel)
private theorem row18970 : Covered 18970 18971 :=
  one (certified_pair (j:=18970) (d:=483) p5758684511 p5758685477 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p45863 : Nat.Prime 45863 :=
  certified_prime (a:=10) (f:=[(2, 1), (23, 1), (997, 1)]) (.cons p2 (.cons p23 (.cons p997 .nil))) (by decide +kernel)
private theorem p5759292089 : Nat.Prime 5759292089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (1427, 1), (45863, 1)]) (.cons p2 (.cons p11 (.cons p1427 (.cons p45863 .nil)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p1291321 : Nat.Prime 1291321 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p211 .nil))))) (by decide +kernel)
private theorem p12913211 : Nat.Prime 12913211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1291321, 1)]) (.cons p2 (.cons p5 (.cons p1291321 .nil))) (by decide +kernel)
private theorem p5759292107 : Nat.Prime 5759292107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (223, 1), (12913211, 1)]) (.cons p2 (.cons p223 (.cons p12913211 .nil))) (by decide +kernel)
private theorem row18971 : Covered 18971 18972 :=
  one (certified_pair (j:=18971) (d:=9) p5759292089 p5759292107 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p69383 : Nat.Prime 69383 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (307, 1)]) (.cons p2 (.cons p113 (.cons p307 .nil))) (by decide +kernel)
private theorem p5759899129 : Nat.Prime 5759899129 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (1153, 1), (69383, 1)]) (.cons p2 (.cons p3 (.cons p1153 (.cons p69383 .nil)))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p196879 : Nat.Prime 196879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p157 .nil))))) (by decide +kernel)
private theorem p787517 : Nat.Prime 787517 :=
  certified_prime (a:=2) (f:=[(2, 2), (196879, 1)]) (.cons p2 (.cons p196879 .nil)) (by decide +kernel)
private theorem p5759899339 : Nat.Prime 5759899339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (53, 1), (787517, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 (.cons p787517 .nil))))) (by decide +kernel)
private theorem row18972 : Covered 18972 18973 :=
  one (certified_pair (j:=18972) (d:=105) p5759899129 p5759899339 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p5760506201 : Nat.Prime 5760506201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (79, 1), (443, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p443 (.cons p823 .nil))))) (by decide +kernel)
private theorem p5760506603 : Nat.Prime 5760506603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 2), (83, 1), (97, 1), (991, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p97 (.cons p991 .nil))))) (by decide +kernel)
private theorem row18973 : Covered 18973 18974 :=
  one (certified_pair (j:=18973) (d:=201) p5760506201 p5760506603 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p21107 : Nat.Prime 21107 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (173, 1)]) (.cons p2 (.cons p61 (.cons p173 .nil))) (by decide +kernel)
private theorem p5761113437 : Nat.Prime 5761113437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (181, 1), (21107, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p181 (.cons p21107 .nil))))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p68819 : Nat.Prime 68819 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1811, 1)]) (.cons p2 (.cons p19 (.cons p1811 .nil))) (by decide +kernel)
private theorem p5761113767 : Nat.Prime 5761113767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (2203, 1), (68819, 1)]) (.cons p2 (.cons p19 (.cons p2203 (.cons p68819 .nil)))) (by decide +kernel)
private theorem row18974 : Covered 18974 18975 :=
  one (certified_pair (j:=18974) (d:=165) p5761113437 p5761113767 (by decide +kernel))
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p5761720819 : Nat.Prime 5761720819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (1031, 1), (2609, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p1031 (.cons p2609 .nil)))))) (by decide +kernel)
private theorem p95191 : Nat.Prime 95191 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p167 .nil))))) (by decide +kernel)
private theorem p5761720849 : Nat.Prime 5761720849 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (97, 1), (95191, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97 (.cons p95191 .nil))))) (by decide +kernel)
private theorem row18975 : Covered 18975 18976 :=
  one (certified_pair (j:=18975) (d:=15) p5761720819 p5761720849 (by decide +kernel))
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p137447 : Nat.Prime 137447 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (3617, 1)]) (.cons p2 (.cons p19 (.cons p3617 .nil))) (by decide +kernel)
private theorem p5762328029 : Nat.Prime 5762328029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (47, 1), (223, 1), (137447, 1)]) (.cons p2 (.cons p47 (.cons p223 (.cons p137447 .nil)))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p877601 : Nat.Prime 877601 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (1097, 1)]) (.cons p2 (.cons p5 (.cons p1097 .nil))) (by decide +kernel)
private theorem p5762328167 : Nat.Prime 5762328167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (67, 1), (877601, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p877601 .nil)))) (by decide +kernel)
private theorem row18976 : Covered 18976 18977 :=
  one (certified_pair (j:=18976) (d:=69) p5762328029 p5762328167 (by decide +kernel))
private theorem p45289 : Nat.Prime 45289 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1440733669 : Nat.Prime 1440733669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (241, 1), (45289, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p241 (.cons p45289 .nil))))) (by decide +kernel)
private theorem p5762934677 : Nat.Prime 5762934677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1440733669, 1)]) (.cons p2 (.cons p1440733669 .nil)) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p6037 : Nat.Prime 6037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p362221 : Nat.Prime 362221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (6037, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6037 .nil)))) (by decide +kernel)
private theorem p5762936111 : Nat.Prime 5762936111 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (37, 1), (43, 1), (362221, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p43 (.cons p362221 .nil))))) (by decide +kernel)
private theorem row18977 : Covered 18977 18978 :=
  one (certified_pair (j:=18977) (d:=717) p5762934677 p5762936111 (by decide +kernel))
private theorem p13613 : Nat.Prime 13613 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (83, 1)]) (.cons p2 (.cons p41 (.cons p83 .nil))) (by decide +kernel)
private theorem p353939 : Nat.Prime 353939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (13613, 1)]) (.cons p2 (.cons p13 (.cons p13613 .nil))) (by decide +kernel)
private theorem p5763542677 : Nat.Prime 5763542677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (59, 1), (353939, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p59 (.cons p353939 .nil))))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p33123809 : Nat.Prime 33123809 :=
  certified_prime (a:=3) (f:=[(2, 5), (479, 1), (2161, 1)]) (.cons p2 (.cons p479 (.cons p2161 .nil))) (by decide +kernel)
private theorem p5763542767 : Nat.Prime 5763542767 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (33123809, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p33123809 .nil)))) (by decide +kernel)
private theorem row18978 : Covered 18978 18979 :=
  one (certified_pair (j:=18978) (d:=45) p5763542677 p5763542767 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p213329 : Nat.Prime 213329 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (199, 1)]) (.cons p2 (.cons p67 (.cons p199 .nil))) (by decide +kernel)
private theorem p5764149581 : Nat.Prime 5764149581 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (193, 1), (213329, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p193 (.cons p213329 .nil))))) (by decide +kernel)
private theorem p100913 : Nat.Prime 100913 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p288207529 : Nat.Prime 288207529 :=
  certified_prime (a:=58) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (100913, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p100913 .nil))))) (by decide +kernel)
private theorem p2882075291 : Nat.Prime 2882075291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (288207529, 1)]) (.cons p2 (.cons p5 (.cons p288207529 .nil))) (by decide +kernel)
private theorem p5764150583 : Nat.Prime 5764150583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2882075291, 1)]) (.cons p2 (.cons p2882075291 .nil)) (by decide +kernel)
private theorem row18979 : Covered 18979 18980 :=
  one (certified_pair (j:=18979) (d:=501) p5764149581 p5764150583 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p356113 : Nat.Prime 356113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (2473, 1)]) (.cons p2 (.cons p3 (.cons p2473 .nil))) (by decide +kernel)
private theorem p40596883 : Nat.Prime 40596883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (356113, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p356113 .nil)))) (by decide +kernel)
private theorem p5764757387 : Nat.Prime 5764757387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 1), (40596883, 1)]) (.cons p2 (.cons p71 (.cons p40596883 .nil))) (by decide +kernel)
private theorem p19433 : Nat.Prime 19433 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p347 .nil))) (by decide +kernel)
private theorem p38867 : Nat.Prime 38867 :=
  certified_prime (a:=2) (f:=[(2, 1), (19433, 1)]) (.cons p2 (.cons p19433 .nil)) (by decide +kernel)
private theorem p1399213 : Nat.Prime 1399213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (38867, 1)]) (.cons p2 (.cons p3 (.cons p38867 .nil))) (by decide +kernel)
private theorem p5764757561 : Nat.Prime 5764757561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (103, 1), (1399213, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p1399213 .nil)))) (by decide +kernel)
private theorem row18980 : Covered 18980 18981 :=
  one (certified_pair (j:=18980) (d:=87) p5764757387 p5764757561 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p7170851 : Nat.Prime 7170851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (173, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p829 .nil)))) (by decide +kernel)
private theorem p14341703 : Nat.Prime 14341703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7170851, 1)]) (.cons p2 (.cons p7170851 .nil)) (by decide +kernel)
private theorem p5765364607 : Nat.Prime 5765364607 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (14341703, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p14341703 .nil)))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p5765365189 : Nat.Prime 5765365189 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 4), (11, 1), (569, 1), (2843, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p569 (.cons p2843 .nil))))) (by decide +kernel)
private theorem row18981 : Covered 18981 18982 :=
  one (certified_pair (j:=18981) (d:=291) p5765364607 p5765365189 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p1553333 : Nat.Prime 1553333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (43, 1), (821, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p821 .nil)))) (by decide +kernel)
private theorem p2882986049 : Nat.Prime 2882986049 :=
  certified_prime (a:=3) (f:=[(2, 6), (29, 1), (1553333, 1)]) (.cons p2 (.cons p29 (.cons p1553333 .nil))) (by decide +kernel)
private theorem p5765972099 : Nat.Prime 5765972099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2882986049, 1)]) (.cons p2 (.cons p2882986049 .nil)) (by decide +kernel)
private theorem p5519 : Nat.Prime 5519 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p77267 : Nat.Prime 77267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (5519, 1)]) (.cons p2 (.cons p7 (.cons p5519 .nil))) (by decide +kernel)
private theorem p5765972609 : Nat.Prime 5765972609 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 7), (11, 1), (53, 1), (77267, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p77267 .nil)))) (by decide +kernel)
private theorem row18982 : Covered 18982 18983 :=
  one (certified_pair (j:=18982) (d:=255) p5765972099 p5765972609 (by decide +kernel))
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p1764559 : Nat.Prime 1764559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (41, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p797 .nil)))) (by decide +kernel)
private theorem p5766578813 : Nat.Prime 5766578813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (43, 1), (1764559, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p1764559 .nil)))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p12269321 : Nat.Prime 12269321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (29, 1), (1511, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p1511 .nil))))) (by decide +kernel)
private theorem p5766580871 : Nat.Prime 5766580871 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (47, 1), (12269321, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p12269321 .nil)))) (by decide +kernel)
private theorem row18983 : Covered 18983 18984 :=
  one (certified_pair (j:=18983) (d:=1029) p5766578813 p5766580871 (by decide +kernel))
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p26953 : Nat.Prime 26953 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p1123 .nil))) (by decide +kernel)
private theorem p5767187317 : Nat.Prime 5767187317 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (1621, 1), (26953, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1621 (.cons p26953 .nil))))) (by decide +kernel)
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p12703 : Nat.Prime 12703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p5767187407 : Nat.Prime 5767187407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (4451, 1), (12703, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4451 (.cons p12703 .nil))))) (by decide +kernel)
private theorem row18984 : Covered 18984 18985 :=
  one (certified_pair (j:=18984) (d:=45) p5767187317 p5767187407 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p862409 : Nat.Prime 862409 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (43, 1), (109, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1724819 : Nat.Prime 1724819 :=
  certified_prime (a:=2) (f:=[(2, 1), (862409, 1)]) (.cons p2 (.cons p862409 .nil)) (by decide +kernel)
private theorem p5767794737 : Nat.Prime 5767794737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (19, 1), (1724819, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1724819 .nil)))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p27961 : Nat.Prime 27961 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p576779509 : Nat.Prime 576779509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (191, 1), (27961, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p27961 .nil)))) (by decide +kernel)
private theorem p5767795091 : Nat.Prime 5767795091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (576779509, 1)]) (.cons p2 (.cons p5 (.cons p576779509 .nil))) (by decide +kernel)
private theorem row18985 : Covered 18985 18986 :=
  one (certified_pair (j:=18985) (d:=177) p5767794737 p5767795091 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p15847259 : Nat.Prime 15847259 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (229, 1), (4943, 1)]) (.cons p2 (.cons p7 (.cons p229 (.cons p4943 .nil)))) (by decide +kernel)
private theorem p31694519 : Nat.Prime 31694519 :=
  certified_prime (a:=19) (f:=[(2, 1), (15847259, 1)]) (.cons p2 (.cons p15847259 .nil)) (by decide +kernel)
private theorem p5768402459 : Nat.Prime 5768402459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (31694519, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31694519 .nil)))) (by decide +kernel)
private theorem p6637 : Nat.Prime 6637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5768402537 : Nat.Prime 5768402537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (61, 1), (137, 1), (6637, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p137 (.cons p6637 .nil))))) (by decide +kernel)
private theorem row18986 : Covered 18986 18987 :=
  one (certified_pair (j:=18986) (d:=39) p5768402459 p5768402537 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p5769009751 : Nat.Prime 5769009751 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (277, 1), (3967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p277 (.cons p3967 .nil)))))) (by decide +kernel)
private theorem p9601 : Nat.Prime 9601 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p16691 : Nat.Prime 16691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1669, 1)]) (.cons p2 (.cons p5 (.cons p1669 .nil))) (by decide +kernel)
private theorem p5769010477 : Nat.Prime 5769010477 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (9601, 1), (16691, 1)]) (.cons p2 (.cons p3 (.cons p9601 (.cons p16691 .nil)))) (by decide +kernel)
private theorem row18987 : Covered 18987 18988 :=
  one (certified_pair (j:=18987) (d:=363) p5769009751 p5769010477 (by decide +kernel))
private theorem p1292477 : Nat.Prime 1292477 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (83, 1), (229, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p229 .nil)))) (by decide +kernel)
private theorem p1442404333 : Nat.Prime 1442404333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (31, 1), (1292477, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1292477 .nil)))) (by decide +kernel)
private theorem p5769617333 : Nat.Prime 5769617333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1442404333, 1)]) (.cons p2 (.cons p1442404333 .nil)) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p11774731 : Nat.Prime 11774731 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (31, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p1151 .nil)))))) (by decide +kernel)
private theorem p5769618191 : Nat.Prime 5769618191 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (11774731, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11774731 .nil)))) (by decide +kernel)
private theorem row18988 : Covered 18988 18989 :=
  one (certified_pair (j:=18988) (d:=429) p5769617333 p5769618191 (by decide +kernel))
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1095751 : Nat.Prime 1095751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p487 .nil)))) (by decide +kernel)
private theorem p5770224767 : Nat.Prime 5770224767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2633, 1), (1095751, 1)]) (.cons p2 (.cons p2633 (.cons p1095751 .nil))) (by decide +kernel)
private theorem p4293323 : Nat.Prime 4293323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (113, 1), (157, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p157 .nil)))) (by decide +kernel)
private theorem p1442556529 : Nat.Prime 1442556529 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (4293323, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4293323 .nil)))) (by decide +kernel)
private theorem p5770226117 : Nat.Prime 5770226117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1442556529, 1)]) (.cons p2 (.cons p1442556529 .nil)) (by decide +kernel)
private theorem row18989 : Covered 18989 18990 :=
  one (certified_pair (j:=18989) (d:=675) p5770224767 p5770226117 (by decide +kernel))
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p36497 : Nat.Prime 36497 :=
  certified_prime (a:=3) (f:=[(2, 4), (2281, 1)]) (.cons p2 (.cons p2281 .nil)) (by decide +kernel)
private theorem p5770832647 : Nat.Prime 5770832647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (19, 2), (73, 1), (36497, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 (.cons p36497 .nil))))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p5770833661 : Nat.Prime 5770833661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (59, 1), (173, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p173 (.cons p349 .nil)))))) (by decide +kernel)
private theorem row18990 : Covered 18990 18991 :=
  one (certified_pair (j:=18990) (d:=507) p5770832647 p5770833661 (by decide +kernel))
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p32009 : Nat.Prime 32009 :=
  certified_prime (a:=3) (f:=[(2, 3), (4001, 1)]) (.cons p2 (.cons p4001 .nil)) (by decide +kernel)
private theorem p64019 : Nat.Prime 64019 :=
  certified_prime (a:=2) (f:=[(2, 1), (32009, 1)]) (.cons p2 (.cons p32009 .nil)) (by decide +kernel)
private theorem p5771440889 : Nat.Prime 5771440889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (59, 1), (191, 1), (64019, 1)]) (.cons p2 (.cons p59 (.cons p191 (.cons p64019 .nil)))) (by decide +kernel)
private theorem p474391 : Nat.Prime 474391 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p251 .nil))))) (by decide +kernel)
private theorem p5771440907 : Nat.Prime 5771440907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (79, 1), (474391, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p79 (.cons p474391 .nil))))) (by decide +kernel)
private theorem row18991 : Covered 18991 18992 :=
  one (certified_pair (j:=18991) (d:=9) p5771440889 p5771440907 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p222773 : Nat.Prime 222773 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (61, 1), (83, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p83 .nil)))) (by decide +kernel)
private theorem p5772048431 : Nat.Prime 5772048431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (2591, 1), (222773, 1)]) (.cons p2 (.cons p5 (.cons p2591 (.cons p222773 .nil)))) (by decide +kernel)
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p301381 : Nat.Prime 301381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5023 .nil)))) (by decide +kernel)
private theorem p1443012229 : Nat.Prime 1443012229 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (7, 1), (19, 1), (301381, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p301381 .nil))))) (by decide +kernel)
private theorem p5772048917 : Nat.Prime 5772048917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1443012229, 1)]) (.cons p2 (.cons p1443012229 .nil)) (by decide +kernel)
private theorem row18992 : Covered 18992 18993 :=
  one (certified_pair (j:=18992) (d:=243) p5772048431 p5772048917 (by decide +kernel))
private theorem p11971 : Nat.Prime 11971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p6823471 : Nat.Prime 6823471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (11971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p11971 .nil))))) (by decide +kernel)
private theorem p5772656467 : Nat.Prime 5772656467 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (47, 1), (6823471, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p6823471 .nil)))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5772656497 : Nat.Prime 5772656497 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (223, 1), (313, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p313 (.cons p1723 .nil))))) (by decide +kernel)
private theorem row18993 : Covered 18993 18994 :=
  one (certified_pair (j:=18993) (d:=15) p5772656467 p5772656497 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p18991001 : Nat.Prime 18991001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1), (2713, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2713 .nil)))) (by decide +kernel)
private theorem p721658039 : Nat.Prime 721658039 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (18991001, 1)]) (.cons p2 (.cons p19 (.cons p18991001 .nil))) (by decide +kernel)
private theorem p5773264313 : Nat.Prime 5773264313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (721658039, 1)]) (.cons p2 (.cons p721658039 .nil)) (by decide +kernel)
private theorem p5605111 : Nat.Prime 5605111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 2), (31, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p5773264331 : Nat.Prime 5773264331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (103, 1), (5605111, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p5605111 .nil)))) (by decide +kernel)
private theorem row18994 : Covered 18994 18995 :=
  one (certified_pair (j:=18994) (d:=9) p5773264313 p5773264331 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p5773872017 : Nat.Prime 5773872017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (31, 1), (661, 1), (1601, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p661 (.cons p1601 .nil))))) (by decide +kernel)
private theorem p327317 : Nat.Prime 327317 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (43, 1), (173, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p173 .nil)))) (by decide +kernel)
private theorem p11783413 : Nat.Prime 11783413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (327317, 1)]) (.cons p2 (.cons p3 (.cons p327317 .nil))) (by decide +kernel)
private theorem p5773872371 : Nat.Prime 5773872371 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (11783413, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11783413 .nil)))) (by decide +kernel)
private theorem row18995 : Covered 18995 18996 :=
  one (certified_pair (j:=18995) (d:=177) p5773872017 p5773872371 (by decide +kernel))
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p21817 : Nat.Prime 21817 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p5774479927 : Nat.Prime 5774479927 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (1423, 1), (21817, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1423 (.cons p21817 .nil))))) (by decide +kernel)
private theorem p376531 : Nat.Prime 376531 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p163 .nil)))))) (by decide +kernel)
private theorem p6777559 : Nat.Prime 6777559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (376531, 1)]) (.cons p2 (.cons p3 (.cons p376531 .nil))) (by decide +kernel)
private theorem p5774480269 : Nat.Prime 5774480269 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (71, 1), (6777559, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p6777559 .nil)))) (by decide +kernel)
private theorem row18996 : Covered 18996 18997 :=
  one (certified_pair (j:=18996) (d:=171) p5774479927 p5774480269 (by decide +kernel))
private theorem p106859 : Nat.Prime 106859 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 2), (101, 1)]) (.cons p2 (.cons p23 (.cons p101 .nil))) (by decide +kernel)
private theorem p5775087797 : Nat.Prime 5775087797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (229, 1), (106859, 1)]) (.cons p2 (.cons p59 (.cons p229 (.cons p106859 .nil)))) (by decide +kernel)
private theorem p2661331 : Nat.Prime 2661331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p23 (.cons p29 .nil))))))) (by decide +kernel)
private theorem p5775088271 : Nat.Prime 5775088271 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (2661331, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p2661331 .nil))))) (by decide +kernel)
private theorem row18997 : Covered 18997 18998 :=
  one (certified_pair (j:=18997) (d:=237) p5775087797 p5775088271 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p5775695771 : Nat.Prime 5775695771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (17, 1), (599, 1), (4363, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p599 (.cons p4363 .nil)))))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p18679 : Nat.Prime 18679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p38651 : Nat.Prime 38651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (773, 1)]) (.cons p2 (.cons p5 (.cons p773 .nil))) (by decide +kernel)
private theorem p5775696233 : Nat.Prime 5775696233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (18679, 1), (38651, 1)]) (.cons p2 (.cons p18679 (.cons p38651 .nil))) (by decide +kernel)
private theorem row18998 : Covered 18998 18999 :=
  one (certified_pair (j:=18998) (d:=231) p5775695771 p5775696233 (by decide +kernel))
private theorem p23981 : Nat.Prime 23981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p5776303471 : Nat.Prime 5776303471 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (31, 1), (37, 1), (23981, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p37 (.cons p23981 .nil))))))) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p6211 : Nat.Prime 6211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5776304533 : Nat.Prime 5776304533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (4079, 1), (6211, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4079 (.cons p6211 .nil))))) (by decide +kernel)
private theorem row18999 : Covered 18999 19000 :=
  one (certified_pair (j:=18999) (d:=531) p5776303471 p5776304533 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p269069 : Nat.Prime 269069 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (491, 1)]) (.cons p2 (.cons p137 (.cons p491 .nil))) (by decide +kernel)
private theorem p5776911431 : Nat.Prime 5776911431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (113, 1), (269069, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p113 (.cons p269069 .nil))))) (by decide +kernel)
private theorem p4527361 : Nat.Prime 4527361 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 3), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p5776912637 : Nat.Prime 5776912637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (4527361, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p4527361 .nil)))) (by decide +kernel)
private theorem row19000 : Covered 19000 19001 :=
  one (certified_pair (j:=19000) (d:=603) p5776911431 p5776912637 (by decide +kernel))
private theorem p10271 : Nat.Prime 10271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p70313 : Nat.Prime 70313 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p140627 : Nat.Prime 140627 :=
  certified_prime (a:=2) (f:=[(2, 1), (70313, 1)]) (.cons p2 (.cons p70313 .nil)) (by decide +kernel)
private theorem p5777519669 : Nat.Prime 5777519669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (10271, 1), (140627, 1)]) (.cons p2 (.cons p10271 (.cons p140627 .nil))) (by decide +kernel)
private theorem p29383 : Nat.Prime 29383 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (59, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p83 .nil)))) (by decide +kernel)
private theorem p12289 : Nat.Prime 12289 :=
  certified_prime (a:=11) (f:=[(2, 12), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p49157 : Nat.Prime 49157 :=
  certified_prime (a:=2) (f:=[(2, 2), (12289, 1)]) (.cons p2 (.cons p12289 .nil)) (by decide +kernel)
private theorem p2888760263 : Nat.Prime 2888760263 :=
  certified_prime (a:=5) (f:=[(2, 1), (29383, 1), (49157, 1)]) (.cons p2 (.cons p29383 (.cons p49157 .nil))) (by decide +kernel)
private theorem p5777520527 : Nat.Prime 5777520527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2888760263, 1)]) (.cons p2 (.cons p2888760263 .nil)) (by decide +kernel)
private theorem row19001 : Covered 19001 19002 :=
  one (certified_pair (j:=19001) (d:=429) p5777519669 p5777520527 (by decide +kernel))
private theorem p37571 : Nat.Prime 37571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (17, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p676279 : Nat.Prime 676279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (37571, 1)]) (.cons p2 (.cons p3 (.cons p37571 .nil))) (by decide +kernel)
private theorem p5778127777 : Nat.Prime 5778127777 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 5), (3, 1), (89, 1), (676279, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p676279 .nil)))) (by decide +kernel)
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p12007 : Nat.Prime 12007 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5778128611 : Nat.Prime 5778128611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (5347, 1), (12007, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5347 (.cons p12007 .nil))))) (by decide +kernel)
private theorem row19002 : Covered 19002 19003 :=
  one (certified_pair (j:=19002) (d:=417) p5778127777 p5778128611 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p819911 : Nat.Prime 819911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p1639823 : Nat.Prime 1639823 :=
  certified_prime (a:=5) (f:=[(2, 1), (819911, 1)]) (.cons p2 (.cons p819911 .nil)) (by decide +kernel)
private theorem p5778736253 : Nat.Prime 5778736253 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (881, 1), (1639823, 1)]) (.cons p2 (.cons p881 (.cons p1639823 .nil))) (by decide +kernel)
private theorem p5778736391 : Nat.Prime 5778736391 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (41, 1), (83, 1), (1427, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p41 (.cons p83 (.cons p1427 .nil))))))) (by decide +kernel)
private theorem row19003 : Covered 19003 19004 :=
  one (certified_pair (j:=19003) (d:=69) p5778736253 p5778736391 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p329683 : Nat.Prime 329683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (2389, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2389 .nil)))) (by decide +kernel)
private theorem p5779342991 : Nat.Prime 5779342991 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (1753, 1), (329683, 1)]) (.cons p2 (.cons p5 (.cons p1753 (.cons p329683 .nil)))) (by decide +kernel)
private theorem p125813 : Nat.Prime 125813 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (443, 1)]) (.cons p2 (.cons p71 (.cons p443 .nil))) (by decide +kernel)
private theorem p1444836493 : Nat.Prime 1444836493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (29, 1), (125813, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p125813 .nil))))) (by decide +kernel)
private theorem p5779345973 : Nat.Prime 5779345973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1444836493, 1)]) (.cons p2 (.cons p1444836493 .nil)) (by decide +kernel)
private theorem row19004 : Covered 19004 19005 :=
  one (certified_pair (j:=19004) (d:=1491) p5779342991 p5779345973 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p11468159 : Nat.Prime 11468159 :=
  certified_prime (a:=17) (f:=[(2, 1), (13, 1), (197, 1), (2239, 1)]) (.cons p2 (.cons p13 (.cons p197 (.cons p2239 .nil)))) (by decide +kernel)
private theorem p5779952137 : Nat.Prime 5779952137 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (11468159, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11468159 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5779953211 : Nat.Prime 5779953211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (569, 1), (571, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p569 (.cons p571 (.cons p593 .nil)))))) (by decide +kernel)
private theorem row19005 : Covered 19005 19006 :=
  one (certified_pair (j:=19005) (d:=537) p5779952137 p5779953211 (by decide +kernel))
private theorem p38011 : Nat.Prime 38011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p181 .nil))))) (by decide +kernel)
private theorem p125664367 : Nat.Prime 125664367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (38011, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p38011 .nil))))) (by decide +kernel)
private theorem p5780560883 : Nat.Prime 5780560883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (125664367, 1)]) (.cons p2 (.cons p23 (.cons p125664367 .nil))) (by decide +kernel)
private theorem p73417 : Nat.Prime 73417 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p5780560913 : Nat.Prime 5780560913 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (7, 1), (19, 1), (37, 1), (73417, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 (.cons p73417 .nil))))) (by decide +kernel)
private theorem row19006 : Covered 19006 19007 :=
  one (certified_pair (j:=19006) (d:=15) p5780560883 p5780560913 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p10333 : Nat.Prime 10333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p5781168839 : Nat.Prime 5781168839 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (41, 1), (6823, 1), (10333, 1)]) (.cons p2 (.cons p41 (.cons p6823 (.cons p10333 .nil)))) (by decide +kernel)
private theorem p17401 : Nat.Prime 17401 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p13259563 : Nat.Prime 13259563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (127, 1), (17401, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p17401 .nil)))) (by decide +kernel)
private theorem p5781169469 : Nat.Prime 5781169469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (109, 1), (13259563, 1)]) (.cons p2 (.cons p109 (.cons p13259563 .nil))) (by decide +kernel)
private theorem row19007 : Covered 19007 19008 :=
  one (certified_pair (j:=19007) (d:=315) p5781168839 p5781169469 (by decide +kernel))
private theorem p7643 : Nat.Prime 7643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3821, 1)]) (.cons p2 (.cons p3821 .nil)) (by decide +kernel)
private theorem p5781776641 : Nat.Prime 5781776641 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 8), (3, 1), (5, 1), (197, 1), (7643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 (.cons p7643 .nil))))) (by decide +kernel)
private theorem p50717353 : Nat.Prime 50717353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 3), (61, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p101 .nil))))) (by decide +kernel)
private theorem p5781778243 : Nat.Prime 5781778243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (50717353, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p50717353 .nil)))) (by decide +kernel)
private theorem row19008 : Covered 19008 19009 :=
  one (certified_pair (j:=19008) (d:=801) p5781776641 p5781778243 (by decide +kernel))
private theorem p422689 : Nat.Prime 422689 :=
  certified_prime (a:=26) (f:=[(2, 5), (3, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p30433609 : Nat.Prime 30433609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (422689, 1)]) (.cons p2 (.cons p3 (.cons p422689 .nil))) (by decide +kernel)
private theorem p5782385711 : Nat.Prime 5782385711 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (30433609, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p30433609 .nil)))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p127399 : Nat.Prime 127399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1249 .nil)))) (by decide +kernel)
private theorem p5782385813 : Nat.Prime 5782385813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (1621, 1), (127399, 1)]) (.cons p2 (.cons p7 (.cons p1621 (.cons p127399 .nil)))) (by decide +kernel)
private theorem row19009 : Covered 19009 19010 :=
  one (certified_pair (j:=19009) (d:=51) p5782385711 p5782385813 (by decide +kernel))
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p285721 : Nat.Prime 285721 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (2381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2381 .nil)))) (by decide +kernel)
private theorem p13143167 : Nat.Prime 13143167 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (285721, 1)]) (.cons p2 (.cons p23 (.cons p285721 .nil))) (by decide +kernel)
private theorem p5782993481 : Nat.Prime 5782993481 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (5, 1), (11, 1), (13143167, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13143167 .nil)))) (by decide +kernel)
private theorem p111143 : Nat.Prime 111143 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (911, 1)]) (.cons p2 (.cons p61 (.cons p911 .nil))) (by decide +kernel)
private theorem p2667433 : Nat.Prime 2667433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (111143, 1)]) (.cons p2 (.cons p3 (.cons p111143 .nil))) (by decide +kernel)
private theorem p2891497373 : Nat.Prime 2891497373 :=
  certified_prime (a:=2) (f:=[(2, 2), (271, 1), (2667433, 1)]) (.cons p2 (.cons p271 (.cons p2667433 .nil))) (by decide +kernel)
private theorem p5782994747 : Nat.Prime 5782994747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2891497373, 1)]) (.cons p2 (.cons p2891497373 .nil)) (by decide +kernel)
private theorem row19010 : Covered 19010 19011 :=
  one (certified_pair (j:=19010) (d:=633) p5782993481 p5782994747 (by decide +kernel))
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p53719 : Nat.Prime 53719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1279 .nil)))) (by decide +kernel)
private theorem p5783602417 : Nat.Prime 5783602417 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 1), (2243, 1), (53719, 1)]) (.cons p2 (.cons p3 (.cons p2243 (.cons p53719 .nil)))) (by decide +kernel)
private theorem p12043 : Nat.Prime 12043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p5783602579 : Nat.Prime 5783602579 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (13, 1), (47, 1), (131, 1), (12043, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p131 (.cons p12043 .nil)))))) (by decide +kernel)
private theorem row19011 : Covered 19011 19012 :=
  one (certified_pair (j:=19011) (d:=81) p5783602417 p5783602579 (by decide +kernel))
private theorem p2743933 : Nat.Prime 2743933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (251, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p911 .nil)))) (by decide +kernel)
private theorem p93293723 : Nat.Prime 93293723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (2743933, 1)]) (.cons p2 (.cons p17 (.cons p2743933 .nil))) (by decide +kernel)
private theorem p5784210827 : Nat.Prime 5784210827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (93293723, 1)]) (.cons p2 (.cons p31 (.cons p93293723 .nil))) (by decide +kernel)
private theorem p5784211 : Nat.Prime 5784211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (37, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p193 .nil))))) (by decide +kernel)
private theorem p5784211001 : Nat.Prime 5784211001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 3), (5784211, 1)]) (.cons p2 (.cons p5 (.cons p5784211 .nil))) (by decide +kernel)
private theorem row19012 : Covered 19012 19013 :=
  one (certified_pair (j:=19012) (d:=87) p5784210827 p5784211001 (by decide +kernel))
private theorem p14347 : Nat.Prime 14347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p57389 : Nat.Prime 57389 :=
  certified_prime (a:=2) (f:=[(2, 2), (14347, 1)]) (.cons p2 (.cons p14347 .nil)) (by decide +kernel)
private theorem p803447 : Nat.Prime 803447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (57389, 1)]) (.cons p2 (.cons p7 (.cons p57389 .nil))) (by decide +kernel)
private theorem p14462047 : Nat.Prime 14462047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (803447, 1)]) (.cons p2 (.cons p3 (.cons p803447 .nil))) (by decide +kernel)
private theorem p5784818801 : Nat.Prime 5784818801 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 2), (14462047, 1)]) (.cons p2 (.cons p5 (.cons p14462047 .nil))) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p65287 : Nat.Prime 65287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5784819923 : Nat.Prime 5784819923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (6329, 1), (65287, 1)]) (.cons p2 (.cons p7 (.cons p6329 (.cons p65287 .nil)))) (by decide +kernel)
private theorem row19013 : Covered 19013 19014 :=
  one (certified_pair (j:=19013) (d:=561) p5784818801 p5784819923 (by decide +kernel))
private theorem p12277 : Nat.Prime 12277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p417419 : Nat.Prime 417419 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (12277, 1)]) (.cons p2 (.cons p17 (.cons p12277 .nil))) (by decide +kernel)
private theorem p5785427341 : Nat.Prime 5785427341 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (417419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p417419 .nil)))))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p964238057 : Nat.Prime 964238057 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (1367, 1), (2383, 1)]) (.cons p2 (.cons p37 (.cons p1367 (.cons p2383 .nil)))) (by decide +kernel)
private theorem p5785428343 : Nat.Prime 5785428343 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (964238057, 1)]) (.cons p2 (.cons p3 (.cons p964238057 .nil))) (by decide +kernel)
private theorem row19014 : Covered 19014 19015 :=
  one (certified_pair (j:=19014) (d:=501) p5785427341 p5785428343 (by decide +kernel))
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p5786036171 : Nat.Prime 5786036171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (4447, 1), (5657, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p4447 (.cons p5657 .nil))))) (by decide +kernel)
private theorem p5786036537 : Nat.Prime 5786036537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (103, 1), (109, 1), (9203, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p109 (.cons p9203 .nil))))) (by decide +kernel)
private theorem row19015 : Covered 19015 19016 :=
  one (certified_pair (j:=19015) (d:=183) p5786036171 p5786036537 (by decide +kernel))
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p5786644823 : Nat.Prime 5786644823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (37, 1), (173, 1), (2083, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p37 (.cons p173 (.cons p2083 .nil)))))) (by decide +kernel)
private theorem p3265601 : Nat.Prime 3265601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (13, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5786644973 : Nat.Prime 5786644973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (443, 1), (3265601, 1)]) (.cons p2 (.cons p443 (.cons p3265601 .nil))) (by decide +kernel)
private theorem row19016 : Covered 19016 19017 :=
  one (certified_pair (j:=19016) (d:=75) p5786644823 p5786644973 (by decide +kernel))
private theorem p321514021 : Nat.Prime 321514021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (31, 1), (157, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p157 (.cons p367 .nil)))))) (by decide +kernel)
private theorem p5787252379 : Nat.Prime 5787252379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (321514021, 1)]) (.cons p2 (.cons p3 (.cons p321514021 .nil))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p241135607 : Nat.Prime 241135607 :=
  certified_prime (a:=5) (f:=[(2, 1), (307, 1), (607, 1), (647, 1)]) (.cons p2 (.cons p307 (.cons p607 (.cons p647 .nil)))) (by decide +kernel)
private theorem p5787254569 : Nat.Prime 5787254569 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (241135607, 1)]) (.cons p2 (.cons p3 (.cons p241135607 .nil))) (by decide +kernel)
private theorem row19017 : Covered 19017 19018 :=
  one (certified_pair (j:=19017) (d:=1095) p5787252379 p5787254569 (by decide +kernel))
private theorem p56171 : Nat.Prime 56171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p137 .nil)))) (by decide +kernel)
private theorem p3145577 : Nat.Prime 3145577 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (56171, 1)]) (.cons p2 (.cons p7 (.cons p56171 .nil))) (by decide +kernel)
private theorem p2893930841 : Nat.Prime 2893930841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (3145577, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p3145577 .nil)))) (by decide +kernel)
private theorem p5787861683 : Nat.Prime 5787861683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2893930841, 1)]) (.cons p2 (.cons p2893930841 .nil)) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1808707 : Nat.Prime 1808707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (251, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p72348281 : Nat.Prime 72348281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1808707, 1)]) (.cons p2 (.cons p5 (.cons p1808707 .nil))) (by decide +kernel)
private theorem p5787862481 : Nat.Prime 5787862481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (72348281, 1)]) (.cons p2 (.cons p5 (.cons p72348281 .nil))) (by decide +kernel)
private theorem row19018 : Covered 19018 19019 :=
  one (certified_pair (j:=19018) (d:=399) p5787861683 p5787862481 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p5788470473 : Nat.Prime 5788470473 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (53, 1), (2689, 1), (5077, 1)]) (.cons p2 (.cons p53 (.cons p2689 (.cons p5077 .nil)))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p18672487 : Nat.Prime 18672487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (409, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p409 (.cons p1087 .nil))))) (by decide +kernel)
private theorem p5788470971 : Nat.Prime 5788470971 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (31, 1), (18672487, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p18672487 .nil)))) (by decide +kernel)
private theorem row19019 : Covered 19019 19020 :=
  one (certified_pair (j:=19019) (d:=249) p5788470473 p5788470971 (by decide +kernel))
private theorem p17851 : Nat.Prime 17851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p5789079301 : Nat.Prime 5789079301 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (23, 1), (47, 1), (17851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p47 (.cons p17851 .nil)))))) (by decide +kernel)
private theorem p235099 : Nat.Prime 235099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p353 .nil)))) (by decide +kernel)
private theorem p4231783 : Nat.Prime 4231783 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (235099, 1)]) (.cons p2 (.cons p3 (.cons p235099 .nil))) (by decide +kernel)
private theorem p16927133 : Nat.Prime 16927133 :=
  certified_prime (a:=2) (f:=[(2, 2), (4231783, 1)]) (.cons p2 (.cons p4231783 .nil)) (by decide +kernel)
private theorem p5789079487 : Nat.Prime 5789079487 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (16927133, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p16927133 .nil)))) (by decide +kernel)
private theorem row19020 : Covered 19020 19021 :=
  one (certified_pair (j:=19020) (d:=93) p5789079301 p5789079487 (by decide +kernel))
private theorem p206774569 : Nat.Prime 206774569 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p19 (.cons p151 .nil))))))) (by decide +kernel)
private theorem p5789687933 : Nat.Prime 5789687933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (206774569, 1)]) (.cons p2 (.cons p7 (.cons p206774569 .nil))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p16477 : Nat.Prime 16477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p1373 .nil))) (by decide +kernel)
private theorem p17569 : Nat.Prime 17569 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2894844131 : Nat.Prime 2894844131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (16477, 1), (17569, 1)]) (.cons p2 (.cons p5 (.cons p16477 (.cons p17569 .nil)))) (by decide +kernel)
private theorem p5789688263 : Nat.Prime 5789688263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2894844131, 1)]) (.cons p2 (.cons p2894844131 .nil)) (by decide +kernel)
private theorem row19021 : Covered 19021 19022 :=
  one (certified_pair (j:=19021) (d:=165) p5789687933 p5789688263 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p163337 : Nat.Prime 163337 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (1201, 1)]) (.cons p2 (.cons p17 (.cons p1201 .nil))) (by decide +kernel)
private theorem p5790296651 : Nat.Prime 5790296651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (709, 1), (163337, 1)]) (.cons p2 (.cons p5 (.cons p709 (.cons p163337 .nil)))) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p27743 : Nat.Prime 27743 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p5790297017 : Nat.Prime 5790297017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (3727, 1), (27743, 1)]) (.cons p2 (.cons p7 (.cons p3727 (.cons p27743 .nil)))) (by decide +kernel)
private theorem row19022 : Covered 19022 19023 :=
  one (certified_pair (j:=19022) (d:=183) p5790296651 p5790297017 (by decide +kernel))
private theorem p323009 : Nat.Prime 323009 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2), (103, 1)]) (.cons p2 (.cons p7 (.cons p103 .nil))) (by decide +kernel)
private theorem p5790905353 : Nat.Prime 5790905353 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (83, 1), (323009, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p323009 .nil)))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p465133 : Nat.Prime 465133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (83, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p467 .nil)))) (by decide +kernel)
private theorem p5790905851 : Nat.Prime 5790905851 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (5, 2), (83, 1), (465133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p465133 .nil))))) (by decide +kernel)
private theorem row19023 : Covered 19023 19024 :=
  one (certified_pair (j:=19023) (d:=249) p5790905353 p5790905851 (by decide +kernel))
private theorem p113089 : Nat.Prime 113089 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p13344503 : Nat.Prime 13344503 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (113089, 1)]) (.cons p2 (.cons p59 (.cons p113089 .nil))) (by decide +kernel)
private theorem p5791514303 : Nat.Prime 5791514303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (13344503, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p13344503 .nil)))) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p11213 : Nat.Prime 11213 :=
  certified_prime (a:=2) (f:=[(2, 2), (2803, 1)]) (.cons p2 (.cons p2803 .nil)) (by decide +kernel)
private theorem p5791514501 : Nat.Prime 5791514501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 3), (1033, 1), (11213, 1)]) (.cons p2 (.cons p5 (.cons p1033 (.cons p11213 .nil)))) (by decide +kernel)
private theorem row19024 : Covered 19024 19025 :=
  one (certified_pair (j:=19024) (d:=99) p5791514303 p5791514501 (by decide +kernel))
private theorem p58601 : Nat.Prime 58601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (293, 1)]) (.cons p2 (.cons p5 (.cons p293 .nil))) (by decide +kernel)
private theorem p5792122841 : Nat.Prime 5792122841 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (5, 1), (7, 1), (353, 1), (58601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p353 (.cons p58601 .nil))))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p5792123627 : Nat.Prime 5792123627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 2), (71, 1), (83, 1), (929, 1)]) (.cons p2 (.cons p23 (.cons p71 (.cons p83 (.cons p929 .nil))))) (by decide +kernel)
private theorem row19025 : Covered 19025 19026 :=
  one (certified_pair (j:=19025) (d:=393) p5792122841 p5792123627 (by decide +kernel))
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5781169 : Nat.Prime 5781169 :=
  certified_prime (a:=58) (f:=[(2, 4), (3, 2), (19, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2113 .nil)))) (by decide +kernel)
private theorem p5792731339 : Nat.Prime 5792731339 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (167, 1), (5781169, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p5781169 .nil)))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p72547 : Nat.Prime 72547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p113 .nil)))) (by decide +kernel)
private theorem p5792732857 : Nat.Prime 5792732857 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 3), (3, 2), (1109, 1), (72547, 1)]) (.cons p2 (.cons p3 (.cons p1109 (.cons p72547 .nil)))) (by decide +kernel)
private theorem row19026 : Covered 19026 19027 :=
  one (certified_pair (j:=19026) (d:=759) p5792731339 p5792732857 (by decide +kernel))
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p61631287 : Nat.Prime 61631287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (103, 1), (3217, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p103 (.cons p3217 .nil))))) (by decide +kernel)
private theorem p5793340979 : Nat.Prime 5793340979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (61631287, 1)]) (.cons p2 (.cons p47 (.cons p61631287 .nil))) (by decide +kernel)
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p5793341009 : Nat.Prime 5793341009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (31, 1), (37, 1), (3469, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 (.cons p37 (.cons p3469 .nil)))))) (by decide +kernel)
private theorem row19027 : Covered 19027 19028 :=
  one (certified_pair (j:=19027) (d:=15) p5793340979 p5793341009 (by decide +kernel))
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p14423 : Nat.Prime 14423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7211, 1)]) (.cons p2 (.cons p7211 .nil)) (by decide +kernel)
private theorem p413853563 : Nat.Prime 413853563 :=
  certified_prime (a:=2) (f:=[(2, 1), (14347, 1), (14423, 1)]) (.cons p2 (.cons p14347 (.cons p14423 .nil))) (by decide +kernel)
private theorem p5793949883 : Nat.Prime 5793949883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (413853563, 1)]) (.cons p2 (.cons p7 (.cons p413853563 .nil))) (by decide +kernel)
private theorem p7333 : Nat.Prime 7333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p19753 : Nat.Prime 19753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p823 .nil))) (by decide +kernel)
private theorem p5793949961 : Nat.Prime 5793949961 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (5, 1), (7333, 1), (19753, 1)]) (.cons p2 (.cons p5 (.cons p7333 (.cons p19753 .nil)))) (by decide +kernel)
private theorem row19028 : Covered 19028 19029 :=
  one (certified_pair (j:=19028) (d:=39) p5793949883 p5793949961 (by decide +kernel))
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p434831 : Nat.Prime 434831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 (.cons p67 .nil))))) (by decide +kernel)
private theorem p5794557907 : Nat.Prime 5794557907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (2221, 1), (434831, 1)]) (.cons p2 (.cons p3 (.cons p2221 (.cons p434831 .nil)))) (by decide +kernel)
private theorem p66733 : Nat.Prime 66733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p83 .nil)))) (by decide +kernel)
private theorem p5794559857 : Nat.Prime 5794559857 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 4), (67, 1), (66733, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p66733 .nil)))) (by decide +kernel)
private theorem row19029 : Covered 19029 19030 :=
  one (certified_pair (j:=19029) (d:=975) p5794557907 p5794559857 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p94261 : Nat.Prime 94261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1571 .nil)))) (by decide +kernel)
private theorem p5795166281 : Nat.Prime 5795166281 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (53, 1), (94261, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p53 (.cons p94261 .nil))))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p96179 : Nat.Prime 96179 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2531, 1)]) (.cons p2 (.cons p19 (.cons p2531 .nil))) (by decide +kernel)
private theorem p5795169467 : Nat.Prime 5795169467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (641, 1), (96179, 1)]) (.cons p2 (.cons p47 (.cons p641 (.cons p96179 .nil)))) (by decide +kernel)
private theorem row19030 : Covered 19030 19031 :=
  one (certified_pair (j:=19030) (d:=1593) p5795166281 p5795169467 (by decide +kernel))
private theorem p8053 : Nat.Prime 8053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p89963 : Nat.Prime 89963 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (1451, 1)]) (.cons p2 (.cons p31 (.cons p1451 .nil))) (by decide +kernel)
private theorem p5795776313 : Nat.Prime 5795776313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (8053, 1), (89963, 1)]) (.cons p2 (.cons p8053 (.cons p89963 .nil))) (by decide +kernel)
private theorem p55933 : Nat.Prime 55933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p79 .nil)))) (by decide +kernel)
private theorem p263444431 : Nat.Prime 263444431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (157, 1), (55933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p55933 .nil))))) (by decide +kernel)
private theorem p5795777483 : Nat.Prime 5795777483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (263444431, 1)]) (.cons p2 (.cons p11 (.cons p263444431 .nil))) (by decide +kernel)
private theorem row19031 : Covered 19031 19032 :=
  one (certified_pair (j:=19031) (d:=585) p5795776313 p5795777483 (by decide +kernel))
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p2156393 : Nat.Prime 2156393 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (5501, 1)]) (.cons p2 (.cons p7 (.cons p5501 .nil))) (by decide +kernel)
private theorem p4312787 : Nat.Prime 4312787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2156393, 1)]) (.cons p2 (.cons p2156393 .nil)) (by decide +kernel)
private theorem p5796385729 : Nat.Prime 5796385729 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 6), (3, 1), (7, 1), (4312787, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4312787 .nil)))) (by decide +kernel)
private theorem p102359 : Nat.Prime 102359 :=
  certified_prime (a:=11) (f:=[(2, 1), (61, 1), (839, 1)]) (.cons p2 (.cons p61 (.cons p839 .nil))) (by decide +kernel)
private theorem p7984003 : Nat.Prime 7984003 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (102359, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p102359 .nil)))) (by decide +kernel)
private theorem p5796386179 : Nat.Prime 5796386179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (7984003, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7984003 .nil)))) (by decide +kernel)
private theorem row19032 : Covered 19032 19033 :=
  one (certified_pair (j:=19032) (d:=225) p5796385729 p5796386179 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p7717 : Nat.Prime 7717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p643 .nil))) (by decide +kernel)
private theorem p53657 : Nat.Prime 53657 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (353, 1)]) (.cons p2 (.cons p19 (.cons p353 .nil))) (by decide +kernel)
private theorem p5796994967 : Nat.Prime 5796994967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (7717, 1), (53657, 1)]) (.cons p2 (.cons p7 (.cons p7717 (.cons p53657 .nil)))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p20509 : Nat.Prime 20509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p1709 .nil))) (by decide +kernel)
private theorem p1804793 : Nat.Prime 1804793 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (20509, 1)]) (.cons p2 (.cons p11 (.cons p20509 .nil))) (by decide +kernel)
private theorem p5796995117 : Nat.Prime 5796995117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (73, 1), (1804793, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p1804793 .nil)))) (by decide +kernel)
private theorem row19033 : Covered 19033 19034 :=
  one (certified_pair (j:=19033) (d:=75) p5796994967 p5796995117 (by decide +kernel))
private theorem p11549011 : Nat.Prime 11549011 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (79, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p79 (.cons p443 .nil)))))) (by decide +kernel)
private theorem p5797603523 : Nat.Prime 5797603523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (251, 1), (11549011, 1)]) (.cons p2 (.cons p251 (.cons p11549011 .nil))) (by decide +kernel)
private theorem p5797604801 : Nat.Prime 5797604801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 2), (13, 1), (211, 1), (1321, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p211 (.cons p1321 .nil))))) (by decide +kernel)
private theorem row19034 : Covered 19034 19035 :=
  one (certified_pair (j:=19034) (d:=639) p5797603523 p5797604801 (by decide +kernel))
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p97613 : Nat.Prime 97613 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1061, 1)]) (.cons p2 (.cons p23 (.cons p1061 .nil))) (by decide +kernel)
private theorem p8785171 : Nat.Prime 8785171 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (97613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97613 .nil)))) (by decide +kernel)
private theorem p193273763 : Nat.Prime 193273763 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (8785171, 1)]) (.cons p2 (.cons p11 (.cons p8785171 .nil))) (by decide +kernel)
private theorem p5798212891 : Nat.Prime 5798212891 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (193273763, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193273763 .nil)))) (by decide +kernel)
private theorem p13259 : Nat.Prime 13259 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (947, 1)]) (.cons p2 (.cons p7 (.cons p947 .nil))) (by decide +kernel)
private theorem p5798213737 : Nat.Prime 5798213737 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (137, 1), (13259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p137 (.cons p13259 .nil)))))) (by decide +kernel)
private theorem row19035 : Covered 19035 19036 :=
  one (certified_pair (j:=19035) (d:=423) p5798212891 p5798213737 (by decide +kernel))
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p9371 : Nat.Prime 9371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p18743 : Nat.Prime 18743 :=
  certified_prime (a:=5) (f:=[(2, 1), (9371, 1)]) (.cons p2 (.cons p9371 .nil)) (by decide +kernel)
private theorem p5798821799 : Nat.Prime 5798821799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 3), (11, 1), (41, 1), (18743, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p41 (.cons p18743 .nil))))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1449705799 : Nat.Prime 1449705799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (541, 1), (3631, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p541 (.cons p3631 .nil))))) (by decide +kernel)
private theorem p5798823197 : Nat.Prime 5798823197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1449705799, 1)]) (.cons p2 (.cons p1449705799 .nil)) (by decide +kernel)
private theorem row19036 : Covered 19036 19037 :=
  one (certified_pair (j:=19036) (d:=699) p5798821799 p5798823197 (by decide +kernel))
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p223055051 : Nat.Prime 223055051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1447, 1), (3083, 1)]) (.cons p2 (.cons p5 (.cons p1447 (.cons p3083 .nil)))) (by decide +kernel)
private theorem p5799431327 : Nat.Prime 5799431327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (223055051, 1)]) (.cons p2 (.cons p13 (.cons p223055051 .nil))) (by decide +kernel)
private theorem p7039 : Nat.Prime 7039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5799432101 : Nat.Prime 5799432101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (107, 1), (7039, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p107 (.cons p7039 .nil)))))) (by decide +kernel)
private theorem row19037 : Covered 19037 19038 :=
  one (certified_pair (j:=19037) (d:=387) p5799431327 p5799432101 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p1582117 : Nat.Prime 1582117 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (31, 1), (4253, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p4253 .nil)))) (by decide +kernel)
private theorem p5800040923 : Nat.Prime 5800040923 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (47, 1), (1582117, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p1582117 .nil))))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p5800041001 : Nat.Prime 5800041001 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 2), (5, 3), (13, 1), (89, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p89 (.cons p557 .nil)))))) (by decide +kernel)
private theorem row19038 : Covered 19038 19039 :=
  one (certified_pair (j:=19038) (d:=39) p5800040923 p5800041001 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p793957 : Nat.Prime 793957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (109, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p607 .nil)))) (by decide +kernel)
private theorem p5800649843 : Nat.Prime 5800649843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (281, 1), (793957, 1)]) (.cons p2 (.cons p13 (.cons p281 (.cons p793957 .nil)))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p72508133 : Nat.Prime 72508133 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (547, 1), (1069, 1)]) (.cons p2 (.cons p31 (.cons p547 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p5800650641 : Nat.Prime 5800650641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (72508133, 1)]) (.cons p2 (.cons p5 (.cons p72508133 .nil))) (by decide +kernel)
private theorem row19039 : Covered 19039 19040 :=
  one (certified_pair (j:=19039) (d:=399) p5800649843 p5800650641 (by decide +kernel))
private theorem p724433 : Nat.Prime 724433 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (2383, 1)]) (.cons p2 (.cons p19 (.cons p2383 .nil))) (by decide +kernel)
private theorem p2900629733 : Nat.Prime 2900629733 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (13, 1), (724433, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p724433 .nil))))) (by decide +kernel)
private theorem p5801259467 : Nat.Prime 5801259467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2900629733, 1)]) (.cons p2 (.cons p2900629733 .nil)) (by decide +kernel)
private theorem p15923 : Nat.Prime 15923 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (419, 1)]) (.cons p2 (.cons p19 (.cons p419 .nil))) (by decide +kernel)
private theorem p31847 : Nat.Prime 31847 :=
  certified_prime (a:=5) (f:=[(2, 1), (15923, 1)]) (.cons p2 (.cons p15923 .nil)) (by decide +kernel)
private theorem p573247 : Nat.Prime 573247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31847, 1)]) (.cons p2 (.cons p3 (.cons p31847 .nil))) (by decide +kernel)
private theorem p5801259641 : Nat.Prime 5801259641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (23, 1), (573247, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p573247 .nil))))) (by decide +kernel)
private theorem row19040 : Covered 19040 19041 :=
  one (certified_pair (j:=19040) (d:=87) p5801259467 p5801259641 (by decide +kernel))
private theorem p107442007 : Nat.Prime 107442007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 3), (17, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p37 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p5801868379 : Nat.Prime 5801868379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (107442007, 1)]) (.cons p2 (.cons p3 (.cons p107442007 .nil))) (by decide +kernel)
private theorem p16871 : Nat.Prime 16871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p241 .nil)))) (by decide +kernel)
private theorem p5801869417 : Nat.Prime 5801869417 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (23, 1), (89, 1), (16871, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p89 (.cons p16871 .nil)))))) (by decide +kernel)
private theorem row19041 : Covered 19041 19042 :=
  one (certified_pair (j:=19041) (d:=519) p5801868379 p5801869417 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p165181 : Nat.Prime 165181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2753 .nil)))) (by decide +kernel)
private theorem p5802478169 : Nat.Prime 5802478169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (4391, 1), (165181, 1)]) (.cons p2 (.cons p4391 (.cons p165181 .nil))) (by decide +kernel)
private theorem p6829 : Nat.Prime 6829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p424841 : Nat.Prime 424841 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p43 .nil))))) (by decide +kernel)
private theorem p5802478379 : Nat.Prime 5802478379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (6829, 1), (424841, 1)]) (.cons p2 (.cons p6829 (.cons p424841 .nil))) (by decide +kernel)
private theorem row19042 : Covered 19042 19043 :=
  one (certified_pair (j:=19042) (d:=105) p5802478169 p5802478379 (by decide +kernel))
private theorem p10453 : Nat.Prime 10453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p13879 : Nat.Prime 13879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p5803087481 : Nat.Prime 5803087481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (10453, 1), (13879, 1)]) (.cons p2 (.cons p5 (.cons p10453 (.cons p13879 .nil)))) (by decide +kernel)
private theorem p5419 : Nat.Prime 5419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p28181 : Nat.Prime 28181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1409, 1)]) (.cons p2 (.cons p5 (.cons p1409 .nil))) (by decide +kernel)
private theorem p5803087883 : Nat.Prime 5803087883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (5419, 1), (28181, 1)]) (.cons p2 (.cons p19 (.cons p5419 (.cons p28181 .nil)))) (by decide +kernel)
private theorem row19043 : Covered 19043 19044 :=
  one (certified_pair (j:=19043) (d:=201) p5803087481 p5803087883 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p6857 : Nat.Prime 6857 :=
  certified_prime (a:=3) (f:=[(2, 3), (857, 1)]) (.cons p2 (.cons p857 .nil)) (by decide +kernel)
private theorem p5803696231 : Nat.Prime 5803696231 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1), (317, 1), (6857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p317 (.cons p6857 .nil)))))) (by decide +kernel)
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p58453 : Nat.Prime 58453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4871, 1)]) (.cons p2 (.cons p3 (.cons p4871 .nil))) (by decide +kernel)
private theorem p350719 : Nat.Prime 350719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (58453, 1)]) (.cons p2 (.cons p3 (.cons p58453 .nil))) (by decide +kernel)
private theorem p5803698013 : Nat.Prime 5803698013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (197, 1), (350719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p197 (.cons p350719 .nil))))) (by decide +kernel)
private theorem row19044 : Covered 19044 19045 :=
  one (certified_pair (j:=19044) (d:=891) p5803696231 p5803698013 (by decide +kernel))
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p5804306441 : Nat.Prime 5804306441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (223, 1), (419, 1), (1553, 1)]) (.cons p2 (.cons p5 (.cons p223 (.cons p419 (.cons p1553 .nil))))) (by decide +kernel)
private theorem p19801 : Nat.Prime 19801 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p414593339 : Nat.Prime 414593339 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 2), (29, 1), (19801, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p19801 .nil)))) (by decide +kernel)
private theorem p5804306747 : Nat.Prime 5804306747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (414593339, 1)]) (.cons p2 (.cons p7 (.cons p414593339 .nil))) (by decide +kernel)
private theorem row19045 : Covered 19045 19046 :=
  one (certified_pair (j:=19045) (d:=153) p5804306441 p5804306747 (by decide +kernel))
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p5804916017 : Nat.Prime 5804916017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (17, 1), (101, 1), (131, 1), (1613, 1)]) (.cons p2 (.cons p17 (.cons p101 (.cons p131 (.cons p1613 .nil))))) (by decide +kernel)
private theorem p5641 : Nat.Prime 5641 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p514529 : Nat.Prime 514529 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (2297, 1)]) (.cons p2 (.cons p7 (.cons p2297 .nil))) (by decide +kernel)
private theorem p5804916179 : Nat.Prime 5804916179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5641, 1), (514529, 1)]) (.cons p2 (.cons p5641 (.cons p514529 .nil))) (by decide +kernel)
private theorem row19046 : Covered 19046 19047 :=
  one (certified_pair (j:=19046) (d:=81) p5804916017 p5804916179 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p2995627 : Nat.Prime 2995627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (239, 1), (2089, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p2089 .nil)))) (by decide +kernel)
private theorem p5805525127 : Nat.Prime 5805525127 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (2995627, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p2995627 .nil))))) (by decide +kernel)
private theorem p1402301 : Nat.Prime 1402301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (37, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p379 .nil)))) (by decide +kernel)
private theorem p5805526141 : Nat.Prime 5805526141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (1402301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1402301 .nil))))) (by decide +kernel)
private theorem row19047 : Covered 19047 19048 :=
  one (certified_pair (j:=19047) (d:=507) p5805525127 p5805526141 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p7621 : Nat.Prime 7621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p5806135061 : Nat.Prime 5806135061 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (3463, 1), (7621, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3463 (.cons p7621 .nil))))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p59246279 : Nat.Prime 59246279 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (13, 1), (367, 1), (887, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p367 (.cons p887 .nil))))) (by decide +kernel)
private theorem p5806135343 : Nat.Prime 5806135343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (59246279, 1)]) (.cons p2 (.cons p7 (.cons p59246279 .nil))) (by decide +kernel)
private theorem row19048 : Covered 19048 19049 :=
  one (certified_pair (j:=19048) (d:=141) p5806135061 p5806135343 (by decide +kernel))
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p328213 : Nat.Prime 328213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p5806744397 : Nat.Prime 5806744397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (4423, 1), (328213, 1)]) (.cons p2 (.cons p4423 (.cons p328213 .nil))) (by decide +kernel)
private theorem p6979261 : Nat.Prime 6979261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (293, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 (.cons p397 .nil))))) (by decide +kernel)
private theorem p111668177 : Nat.Prime 111668177 :=
  certified_prime (a:=3) (f:=[(2, 4), (6979261, 1)]) (.cons p2 (.cons p6979261 .nil)) (by decide +kernel)
private theorem p2903372603 : Nat.Prime 2903372603 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (111668177, 1)]) (.cons p2 (.cons p13 (.cons p111668177 .nil))) (by decide +kernel)
private theorem p5806745207 : Nat.Prime 5806745207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2903372603, 1)]) (.cons p2 (.cons p2903372603 .nil)) (by decide +kernel)
private theorem row19049 : Covered 19049 19050 :=
  one (certified_pair (j:=19049) (d:=405) p5806744397 p5806745207 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p30307 : Nat.Prime 30307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5051, 1)]) (.cons p2 (.cons p3 (.cons p5051 .nil))) (by decide +kernel)
private theorem p121229 : Nat.Prime 121229 :=
  certified_prime (a:=2) (f:=[(2, 2), (30307, 1)]) (.cons p2 (.cons p30307 .nil)) (by decide +kernel)
private theorem p5807354017 : Nat.Prime 5807354017 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 1), (499, 1), (121229, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p121229 .nil)))) (by decide +kernel)
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p5807354851 : Nat.Prime 5807354851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (223, 1), (5261, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p223 (.cons p5261 .nil)))))) (by decide +kernel)
private theorem row19050 : Covered 19050 19051 :=
  one (certified_pair (j:=19050) (d:=417) p5807354017 p5807354851 (by decide +kernel))
private theorem p362997751 : Nat.Prime 362997751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (37, 1), (103, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p103 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p5807964017 : Nat.Prime 5807964017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (362997751, 1)]) (.cons p2 (.cons p362997751 .nil)) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p4202579 : Nat.Prime 4202579 :=
  certified_prime (a:=2) (f:=[(2, 1), (499, 1), (4211, 1)]) (.cons p2 (.cons p499 (.cons p4211 .nil))) (by decide +kernel)
private theorem p5807964179 : Nat.Prime 5807964179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (691, 1), (4202579, 1)]) (.cons p2 (.cons p691 (.cons p4202579 .nil))) (by decide +kernel)
private theorem row19051 : Covered 19051 19052 :=
  one (certified_pair (j:=19051) (d:=81) p5807964017 p5807964179 (by decide +kernel))
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p6153149 : Nat.Prime 6153149 :=
  certified_prime (a:=2) (f:=[(2, 2), (263, 1), (5849, 1)]) (.cons p2 (.cons p263 (.cons p5849 .nil))) (by decide +kernel)
private theorem p5808572657 : Nat.Prime 5808572657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (59, 1), (6153149, 1)]) (.cons p2 (.cons p59 (.cons p6153149 .nil))) (by decide +kernel)
private theorem p21319 : Nat.Prime 21319 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p30571447 : Nat.Prime 30571447 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (239, 1), (21319, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p21319 .nil)))) (by decide +kernel)
private theorem p5808574931 : Nat.Prime 5808574931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (30571447, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p30571447 .nil)))) (by decide +kernel)
private theorem row19052 : Covered 19052 19053 :=
  one (certified_pair (j:=19052) (d:=1137) p5808572657 p5808574931 (by decide +kernel))
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p138313883 : Nat.Prime 138313883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (269, 1), (1933, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p269 (.cons p1933 .nil))))) (by decide +kernel)
private theorem p5809183087 : Nat.Prime 5809183087 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (138313883, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p138313883 .nil)))) (by decide +kernel)
private theorem p157277 : Nat.Prime 157277 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (41, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p137 .nil)))) (by decide +kernel)
private theorem p8492959 : Nat.Prime 8492959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (157277, 1)]) (.cons p2 (.cons p3 (.cons p157277 .nil))) (by decide +kernel)
private theorem p5809183957 : Nat.Prime 5809183957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (8492959, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p8492959 .nil)))) (by decide +kernel)
private theorem row19053 : Covered 19053 19054 :=
  one (certified_pair (j:=19053) (d:=435) p5809183087 p5809183957 (by decide +kernel))
private theorem p10099 : Nat.Prime 10099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p143821 : Nat.Prime 143821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p47 .nil))))) (by decide +kernel)
private theorem p5809793117 : Nat.Prime 5809793117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (10099, 1), (143821, 1)]) (.cons p2 (.cons p10099 (.cons p143821 .nil))) (by decide +kernel)
private theorem p8171 : Nat.Prime 8171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p14813 : Nat.Prime 14813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 2)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p355513 : Nat.Prime 355513 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (14813, 1)]) (.cons p2 (.cons p3 (.cons p14813 .nil))) (by decide +kernel)
private theorem p5809793447 : Nat.Prime 5809793447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (8171, 1), (355513, 1)]) (.cons p2 (.cons p8171 (.cons p355513 .nil))) (by decide +kernel)
private theorem row19054 : Covered 19054 19055 :=
  one (certified_pair (j:=19054) (d:=165) p5809793117 p5809793447 (by decide +kernel))
private theorem p96221 : Nat.Prime 96221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p283 .nil)))) (by decide +kernel)
private theorem p5810401307 : Nat.Prime 5810401307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (109, 1), (277, 1), (96221, 1)]) (.cons p2 (.cons p109 (.cons p277 (.cons p96221 .nil)))) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p161221 : Nat.Prime 161221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2687 .nil)))) (by decide +kernel)
private theorem p5810404841 : Nat.Prime 5810404841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (53, 1), (161221, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 (.cons p161221 .nil))))) (by decide +kernel)
private theorem row19055 : Covered 19055 19056 :=
  one (certified_pair (j:=19055) (d:=1767) p5810401307 p5810404841 (by decide +kernel))
private theorem p17581 : Nat.Prime 17581 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 .nil)))) (by decide +kernel)
private theorem p5811012769 : Nat.Prime 5811012769 :=
  certified_prime_with_fuel (fuel:=33) (a:=37) (f:=[(2, 5), (3, 1), (11, 1), (313, 1), (17581, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p313 (.cons p17581 .nil))))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5811013027 : Nat.Prime 5811013027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (853, 1), (4159, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p853 (.cons p4159 .nil)))))) (by decide +kernel)
private theorem row19056 : Covered 19056 19057 :=
  one (certified_pair (j:=19056) (d:=129) p5811012769 p5811013027 (by decide +kernel))
private theorem p5811622721 : Nat.Prime 5811622721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (17, 1), (19, 1), (59, 1), (953, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p59 (.cons p953 .nil)))))) (by decide +kernel)
private theorem p4127573 : Nat.Prime 4127573 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (167, 2)]) (.cons p2 (.cons p37 (.cons p167 .nil))) (by decide +kernel)
private theorem p2905811393 : Nat.Prime 2905811393 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (4127573, 1)]) (.cons p2 (.cons p11 (.cons p4127573 .nil))) (by decide +kernel)
private theorem p5811622787 : Nat.Prime 5811622787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2905811393, 1)]) (.cons p2 (.cons p2905811393 .nil)) (by decide +kernel)
private theorem row19057 : Covered 19057 19058 :=
  one (certified_pair (j:=19057) (d:=33) p5811622721 p5811622787 (by decide +kernel))
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p5812232141 : Nat.Prime 5812232141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (491, 1), (4139, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p491 (.cons p4139 .nil)))))) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p962609 : Nat.Prime 962609 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (3539, 1)]) (.cons p2 (.cons p17 (.cons p3539 .nil))) (by decide +kernel)
private theorem p5812233143 : Nat.Prime 5812233143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3019, 1), (962609, 1)]) (.cons p2 (.cons p3019 (.cons p962609 .nil))) (by decide +kernel)
private theorem row19058 : Covered 19058 19059 :=
  one (certified_pair (j:=19058) (d:=501) p5812232141 p5812233143 (by decide +kernel))
private theorem p698491 : Nat.Prime 698491 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (13, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p199 .nil))))) (by decide +kernel)
private theorem p5812842103 : Nat.Prime 5812842103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (73, 1), (698491, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 (.cons p698491 .nil))))) (by decide +kernel)
private theorem p2691131 : Nat.Prime 2691131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (127, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p127 (.cons p163 .nil))))) (by decide +kernel)
private theorem p96880717 : Nat.Prime 96880717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (2691131, 1)]) (.cons p2 (.cons p3 (.cons p2691131 .nil))) (by decide +kernel)
private theorem p5812843021 : Nat.Prime 5812843021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (96880717, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p96880717 .nil)))) (by decide +kernel)
private theorem row19059 : Covered 19059 19060 :=
  one (certified_pair (j:=19059) (d:=459) p5812842103 p5812843021 (by decide +kernel))
private theorem p11257 : Nat.Prime 11257 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p5813452511 : Nat.Prime 5813452511 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 1), (5, 1), (43, 1), (1201, 1), (11257, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1201 (.cons p11257 .nil))))) (by decide +kernel)
private theorem p5813452517 : Nat.Prime 5813452517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 2), (569, 2)]) (.cons p2 (.cons p67 (.cons p569 .nil))) (by decide +kernel)
private theorem row19060 : Covered 19060 19061 :=
  one (certified_pair (j:=19060) (d:=3) p5813452511 p5813452517 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5814062039 : Nat.Prime 5814062039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (23, 1), (79, 1), (1021, 1), (1567, 1)]) (.cons p2 (.cons p23 (.cons p79 (.cons p1021 (.cons p1567 .nil))))) (by decide +kernel)
private theorem p291169 : Nat.Prime 291169 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 3), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p18634817 : Nat.Prime 18634817 :=
  certified_prime (a:=3) (f:=[(2, 6), (291169, 1)]) (.cons p2 (.cons p291169 .nil)) (by decide +kernel)
private theorem p111808903 : Nat.Prime 111808903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (18634817, 1)]) (.cons p2 (.cons p3 (.cons p18634817 .nil))) (by decide +kernel)
private theorem p5814062957 : Nat.Prime 5814062957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (111808903, 1)]) (.cons p2 (.cons p13 (.cons p111808903 .nil))) (by decide +kernel)
private theorem row19061 : Covered 19061 19062 :=
  one (certified_pair (j:=19061) (d:=459) p5814062039 p5814062957 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p5814672397 : Nat.Prime 5814672397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (37, 1), (853, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p853 (.cons p1181 .nil)))))) (by decide +kernel)
private theorem p27407 : Nat.Prime 27407 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (193, 1)]) (.cons p2 (.cons p71 (.cons p193 .nil))) (by decide +kernel)
private theorem p1863677 : Nat.Prime 1863677 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (27407, 1)]) (.cons p2 (.cons p17 (.cons p27407 .nil))) (by decide +kernel)
private theorem p14909417 : Nat.Prime 14909417 :=
  certified_prime (a:=3) (f:=[(2, 3), (1863677, 1)]) (.cons p2 (.cons p1863677 .nil)) (by decide +kernel)
private theorem p5814672631 : Nat.Prime 5814672631 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (14909417, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p14909417 .nil))))) (by decide +kernel)
private theorem row19062 : Covered 19062 19063 :=
  one (certified_pair (j:=19062) (d:=117) p5814672397 p5814672631 (by decide +kernel))
private theorem p19915351 : Nat.Prime 19915351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (13, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p1459 .nil)))))) (by decide +kernel)
private theorem p5815282493 : Nat.Prime 5815282493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (73, 1), (19915351, 1)]) (.cons p2 (.cons p73 (.cons p19915351 .nil))) (by decide +kernel)
private theorem p13845911 : Nat.Prime 13845911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (73, 1), (1459, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p73 (.cons p1459 .nil))))) (by decide +kernel)
private theorem p581528263 : Nat.Prime 581528263 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (13845911, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13845911 .nil)))) (by decide +kernel)
private theorem p5815282631 : Nat.Prime 5815282631 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (581528263, 1)]) (.cons p2 (.cons p5 (.cons p581528263 .nil))) (by decide +kernel)
private theorem row19063 : Covered 19063 19064 :=
  one (certified_pair (j:=19063) (d:=69) p5815282493 p5815282631 (by decide +kernel))
private theorem p9323 : Nat.Prime 9323 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p59 (.cons p79 .nil))) (by decide +kernel)
private theorem p5815892507 : Nat.Prime 5815892507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (131, 1), (2381, 1), (9323, 1)]) (.cons p2 (.cons p131 (.cons p2381 (.cons p9323 .nil)))) (by decide +kernel)
private theorem p26041 : Nat.Prime 26041 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p27917 : Nat.Prime 27917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (997, 1)]) (.cons p2 (.cons p7 (.cons p997 .nil))) (by decide +kernel)
private theorem p5815892777 : Nat.Prime 5815892777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (26041, 1), (27917, 1)]) (.cons p2 (.cons p26041 (.cons p27917 .nil))) (by decide +kernel)
private theorem row19064 : Covered 19064 19065 :=
  one (certified_pair (j:=19064) (d:=135) p5815892507 p5815892777 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p5816502511 : Nat.Prime 5816502511 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (751, 1), (2837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p751 (.cons p2837 .nil))))))) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p398609 : Nat.Prime 398609 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (3559, 1)]) (.cons p2 (.cons p7 (.cons p3559 .nil))) (by decide +kernel)
private theorem p12755489 : Nat.Prime 12755489 :=
  certified_prime (a:=3) (f:=[(2, 5), (398609, 1)]) (.cons p2 (.cons p398609 .nil)) (by decide +kernel)
private theorem p484708583 : Nat.Prime 484708583 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (12755489, 1)]) (.cons p2 (.cons p19 (.cons p12755489 .nil))) (by decide +kernel)
private theorem p5816502997 : Nat.Prime 5816502997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (484708583, 1)]) (.cons p2 (.cons p3 (.cons p484708583 .nil))) (by decide +kernel)
private theorem row19065 : Covered 19065 19066 :=
  one (certified_pair (j:=19065) (d:=243) p5816502511 p5816502997 (by decide +kernel))
private theorem p40123 : Nat.Prime 40123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (743, 1)]) (.cons p2 (.cons p3 (.cons p743 .nil))) (by decide +kernel)
private theorem p5817112787 : Nat.Prime 5817112787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 1), (1021, 1), (40123, 1)]) (.cons p2 (.cons p71 (.cons p1021 (.cons p40123 .nil)))) (by decide +kernel)
private theorem p7419787 : Nat.Prime 7419787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 2), (389, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p389 .nil))))) (by decide +kernel)
private theorem p5817113009 : Nat.Prime 5817113009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 2), (7419787, 1)]) (.cons p2 (.cons p7 (.cons p7419787 .nil))) (by decide +kernel)
private theorem row19066 : Covered 19066 19067 :=
  one (certified_pair (j:=19066) (d:=111) p5817112787 p5817113009 (by decide +kernel))
private theorem p3430261 : Nat.Prime 3430261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p5817722657 : Nat.Prime 5817722657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (53, 1), (3430261, 1)]) (.cons p2 (.cons p53 (.cons p3430261 .nil))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p144253 : Nat.Prime 144253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4007, 1)]) (.cons p2 (.cons p3 (.cons p4007 .nil))) (by decide +kernel)
private theorem p5817723491 : Nat.Prime 5817723491 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (37, 1), (109, 1), (144253, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p109 (.cons p144253 .nil))))) (by decide +kernel)
private theorem row19067 : Covered 19067 19068 :=
  one (certified_pair (j:=19067) (d:=417) p5817722657 p5817723491 (by decide +kernel))
private theorem p98389 : Nat.Prime 98389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (911, 1)]) (.cons p2 (.cons p3 (.cons p911 .nil))) (by decide +kernel)
private theorem p8658233 : Nat.Prime 8658233 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (98389, 1)]) (.cons p2 (.cons p11 (.cons p98389 .nil))) (by decide +kernel)
private theorem p5818332577 : Nat.Prime 5818332577 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (8658233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8658233 .nil)))) (by decide +kernel)
private theorem p4552687 : Nat.Prime 4552687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (157, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p179 .nil)))) (by decide +kernel)
private theorem p5818333987 : Nat.Prime 5818333987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (71, 1), (4552687, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p4552687 .nil)))) (by decide +kernel)
private theorem row19068 : Covered 19068 19069 :=
  one (certified_pair (j:=19068) (d:=705) p5818332577 p5818333987 (by decide +kernel))
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p15161 : Nat.Prime 15161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p379 .nil))) (by decide +kernel)
private theorem p5818943411 : Nat.Prime 5818943411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (5483, 1), (15161, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5483 (.cons p15161 .nil))))) (by decide +kernel)
private theorem p15153499 : Nat.Prime 15153499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (61, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p61 (.cons p373 .nil))))) (by decide +kernel)
private theorem p363683977 : Nat.Prime 363683977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (15153499, 1)]) (.cons p2 (.cons p3 (.cons p15153499 .nil))) (by decide +kernel)
private theorem p5818943633 : Nat.Prime 5818943633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (363683977, 1)]) (.cons p2 (.cons p363683977 .nil)) (by decide +kernel)
private theorem row19069 : Covered 19069 19070 :=
  one (certified_pair (j:=19069) (d:=111) p5818943411 p5818943633 (by decide +kernel))
private theorem p4973 : Nat.Prime 4973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p5851 : Nat.Prime 5851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p58511 : Nat.Prime 58511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (5851, 1)]) (.cons p2 (.cons p5 (.cons p5851 .nil))) (by decide +kernel)
private theorem p117023 : Nat.Prime 117023 :=
  certified_prime (a:=5) (f:=[(2, 1), (58511, 1)]) (.cons p2 (.cons p58511 .nil)) (by decide +kernel)
private theorem p5819553791 : Nat.Prime 5819553791 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (4973, 1), (117023, 1)]) (.cons p2 (.cons p5 (.cons p4973 (.cons p117023 .nil)))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p5819553797 : Nat.Prime 5819553797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (5449, 2)]) (.cons p2 (.cons p7 (.cons p5449 .nil))) (by decide +kernel)
private theorem row19070 : Covered 19070 19071 :=
  one (certified_pair (j:=19070) (d:=3) p5819553791 p5819553797 (by decide +kernel))
private theorem p339289 : Nat.Prime 339289 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (67, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p211 .nil)))) (by decide +kernel)
private theorem p5820163507 : Nat.Prime 5820163507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (953, 1), (339289, 1)]) (.cons p2 (.cons p3 (.cons p953 (.cons p339289 .nil)))) (by decide +kernel)
private theorem p25073 : Nat.Prime 25073 :=
  certified_prime (a:=3) (f:=[(2, 4), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p300877 : Nat.Prime 300877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (25073, 1)]) (.cons p2 (.cons p3 (.cons p25073 .nil))) (by decide +kernel)
private theorem p5820164689 : Nat.Prime 5820164689 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (31, 1), (300877, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p300877 .nil))))) (by decide +kernel)
private theorem row19071 : Covered 19071 19072 :=
  one (certified_pair (j:=19071) (d:=591) p5820163507 p5820164689 (by decide +kernel))
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p30197 : Nat.Prime 30197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7549, 1)]) (.cons p2 (.cons p7549 .nil)) (by decide +kernel)
private theorem p36840341 : Nat.Prime 36840341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (61, 1), (30197, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p30197 .nil)))) (by decide +kernel)
private theorem p5820773879 : Nat.Prime 5820773879 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (79, 1), (36840341, 1)]) (.cons p2 (.cons p79 (.cons p36840341 .nil))) (by decide +kernel)
private theorem p5820774989 : Nat.Prime 5820774989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (163, 1), (1013, 1), (1259, 1)]) (.cons p2 (.cons p7 (.cons p163 (.cons p1013 (.cons p1259 .nil))))) (by decide +kernel)
private theorem row19072 : Covered 19072 19073 :=
  one (certified_pair (j:=19072) (d:=555) p5820773879 p5820774989 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p17989 : Nat.Prime 17989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p1499 .nil))) (by decide +kernel)
private theorem p5821384313 : Nat.Prime 5821384313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (2129, 1), (17989, 1)]) (.cons p2 (.cons p19 (.cons p2129 (.cons p17989 .nil)))) (by decide +kernel)
private theorem p38861 : Nat.Prime 38861 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (29, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p67 .nil)))) (by decide +kernel)
private theorem p777221 : Nat.Prime 777221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (38861, 1)]) (.cons p2 (.cons p5 (.cons p38861 .nil))) (by decide +kernel)
private theorem p5821385291 : Nat.Prime 5821385291 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (107, 1), (777221, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p107 (.cons p777221 .nil))))) (by decide +kernel)
private theorem row19073 : Covered 19073 19074 :=
  one (certified_pair (j:=19073) (d:=489) p5821384313 p5821385291 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p15461 : Nat.Prime 15461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (773, 1)]) (.cons p2 (.cons p5 (.cons p773 .nil))) (by decide +kernel)
private theorem p16172207 : Nat.Prime 16172207 :=
  certified_prime (a:=5) (f:=[(2, 1), (523, 1), (15461, 1)]) (.cons p2 (.cons p523 (.cons p15461 .nil))) (by decide +kernel)
private theorem p970332421 : Nat.Prime 970332421 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (16172207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16172207 .nil)))) (by decide +kernel)
private theorem p5821994527 : Nat.Prime 5821994527 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (970332421, 1)]) (.cons p2 (.cons p3 (.cons p970332421 .nil))) (by decide +kernel)
private theorem p129793 : Nat.Prime 129793 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5451307 : Nat.Prime 5451307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (129793, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p129793 .nil)))) (by decide +kernel)
private theorem p5821995877 : Nat.Prime 5821995877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (5451307, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p5451307 .nil)))) (by decide +kernel)
private theorem row19074 : Covered 19074 19075 :=
  one (certified_pair (j:=19074) (d:=675) p5821994527 p5821995877 (by decide +kernel))
private theorem p6427 : Nat.Prime 6427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8200853 : Nat.Prime 8200853 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (6427, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p6427 .nil)))) (by decide +kernel)
private theorem p5822605631 : Nat.Prime 5822605631 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (71, 1), (8200853, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p8200853 .nil)))) (by decide +kernel)
private theorem p38153 : Nat.Prime 38153 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p5822605637 : Nat.Prime 5822605637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (38153, 2)]) (.cons p2 (.cons p38153 .nil)) (by decide +kernel)
private theorem row19075 : Covered 19075 19076 :=
  one (certified_pair (j:=19075) (d:=3) p5822605631 p5822605637 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p17753707 : Nat.Prime 17753707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (613, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p613 (.cons p1609 .nil)))) (by decide +kernel)
private theorem p5823215897 : Nat.Prime 5823215897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (41, 1), (17753707, 1)]) (.cons p2 (.cons p41 (.cons p17753707 .nil))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p121403 : Nat.Prime 121403 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (601, 1)]) (.cons p2 (.cons p101 (.cons p601 .nil))) (by decide +kernel)
private theorem p5823216299 : Nat.Prime 5823216299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (827, 1), (121403, 1)]) (.cons p2 (.cons p29 (.cons p827 (.cons p121403 .nil)))) (by decide +kernel)
private theorem row19076 : Covered 19076 19077 :=
  one (certified_pair (j:=19076) (d:=201) p5823215897 p5823216299 (by decide +kernel))
private theorem p6361 : Nat.Prime 6361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p22059949 : Nat.Prime 22059949 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (17, 2), (6361, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p6361 .nil)))) (by decide +kernel)
private theorem p5823826537 : Nat.Prime 5823826537 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (22059949, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p22059949 .nil)))) (by decide +kernel)
private theorem p5823826651 : Nat.Prime 5823826651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (97, 1), (101, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p101 (.cons p1321 .nil)))))) (by decide +kernel)
private theorem row19077 : Covered 19077 19078 :=
  one (certified_pair (j:=19077) (d:=57) p5823826537 p5823826651 (by decide +kernel))
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p51593 : Nat.Prime 51593 :=
  certified_prime (a:=3) (f:=[(2, 3), (6449, 1)]) (.cons p2 (.cons p6449 .nil)) (by decide +kernel)
private theorem p5824436957 : Nat.Prime 5824436957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 2), (167, 1), (51593, 1)]) (.cons p2 (.cons p13 (.cons p167 (.cons p51593 .nil)))) (by decide +kernel)
private theorem p4178219 : Nat.Prime 4178219 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (179, 1), (1061, 1)]) (.cons p2 (.cons p11 (.cons p179 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p5824437287 : Nat.Prime 5824437287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (41, 1), (4178219, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p4178219 .nil)))) (by decide +kernel)
private theorem row19078 : Covered 19078 19079 :=
  one (certified_pair (j:=19078) (d:=165) p5824436957 p5824437287 (by decide +kernel))
private theorem p86297 : Nat.Prime 86297 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p67 .nil)))) (by decide +kernel)
private theorem p582504751 : Nat.Prime 582504751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 3), (86297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p86297 .nil)))) (by decide +kernel)
private theorem p5825047511 : Nat.Prime 5825047511 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (582504751, 1)]) (.cons p2 (.cons p5 (.cons p582504751 .nil))) (by decide +kernel)
private theorem p67891 : Nat.Prime 67891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p73 .nil))))) (by decide +kernel)
private theorem p112020151 : Nat.Prime 112020151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (67891, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p67891 .nil))))) (by decide +kernel)
private theorem p5825047853 : Nat.Prime 5825047853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (112020151, 1)]) (.cons p2 (.cons p13 (.cons p112020151 .nil))) (by decide +kernel)
private theorem row19079 : Covered 19079 19080 :=
  one (certified_pair (j:=19079) (d:=171) p5825047511 p5825047853 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p5825656957 : Nat.Prime 5825656957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (37, 1), (47, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p37 (.cons p47 (.cons p2099 .nil))))))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p13831 : Nat.Prime 13831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 .nil)))) (by decide +kernel)
private theorem p138311 : Nat.Prime 138311 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (13831, 1)]) (.cons p2 (.cons p5 (.cons p13831 .nil))) (by decide +kernel)
private theorem p21576517 : Nat.Prime 21576517 :=
  certified_prime (a:=19) (f:=[(2, 2), (3, 1), (13, 1), (138311, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p138311 .nil)))) (by decide +kernel)
private theorem p5825659591 : Nat.Prime 5825659591 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (21576517, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21576517 .nil)))) (by decide +kernel)
private theorem row19080 : Covered 19080 19081 :=
  one (certified_pair (j:=19080) (d:=1317) p5825656957 p5825659591 (by decide +kernel))
private theorem p11034599 : Nat.Prime 11034599 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 3), (1123, 1)]) (.cons p2 (.cons p17 (.cons p1123 .nil))) (by decide +kernel)
private theorem p22069199 : Nat.Prime 22069199 :=
  certified_prime (a:=11) (f:=[(2, 1), (11034599, 1)]) (.cons p2 (.cons p11034599 .nil)) (by decide +kernel)
private theorem p264830389 : Nat.Prime 264830389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (22069199, 1)]) (.cons p2 (.cons p3 (.cons p22069199 .nil))) (by decide +kernel)
private theorem p5826268559 : Nat.Prime 5826268559 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (264830389, 1)]) (.cons p2 (.cons p11 (.cons p264830389 .nil))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p9029 : Nat.Prime 9029 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (61, 1)]) (.cons p2 (.cons p37 (.cons p61 .nil))) (by decide +kernel)
private theorem p5826269237 : Nat.Prime 5826269237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (353, 1), (457, 1), (9029, 1)]) (.cons p2 (.cons p353 (.cons p457 (.cons p9029 .nil)))) (by decide +kernel)
private theorem row19081 : Covered 19081 19082 :=
  one (certified_pair (j:=19081) (d:=339) p5826268559 p5826269237 (by decide +kernel))
private theorem p366701 : Nat.Prime 366701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p193 .nil)))) (by decide +kernel)
private theorem p5826878891 : Nat.Prime 5826878891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (227, 1), (366701, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p227 (.cons p366701 .nil))))) (by decide +kernel)
private theorem p7057 : Nat.Prime 7057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5826880217 : Nat.Prime 5826880217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (3559, 1), (7057, 1)]) (.cons p2 (.cons p29 (.cons p3559 (.cons p7057 .nil)))) (by decide +kernel)
private theorem row19082 : Covered 19082 19083 :=
  one (certified_pair (j:=19082) (d:=663) p5826878891 p5826880217 (by decide +kernel))
private theorem p26879 : Nat.Prime 26879 :=
  certified_prime (a:=13) (f:=[(2, 1), (89, 1), (151, 1)]) (.cons p2 (.cons p89 (.cons p151 .nil))) (by decide +kernel)
private theorem p376307 : Nat.Prime 376307 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (26879, 1)]) (.cons p2 (.cons p7 (.cons p26879 .nil))) (by decide +kernel)
private theorem p5827490203 : Nat.Prime 5827490203 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (89, 1), (376307, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p89 (.cons p376307 .nil))))) (by decide +kernel)
private theorem p16187473 : Nat.Prime 16187473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (7, 1), (53, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p101 .nil))))) (by decide +kernel)
private theorem p5827490281 : Nat.Prime 5827490281 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (16187473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16187473 .nil)))) (by decide +kernel)
private theorem row19083 : Covered 19083 19084 :=
  one (certified_pair (j:=19083) (d:=39) p5827490203 p5827490281 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p1204153 : Nat.Prime 1204153 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (131, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p383 .nil)))) (by decide +kernel)
private theorem p5828100521 : Nat.Prime 5828100521 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (11, 2), (1204153, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1204153 .nil)))) (by decide +kernel)
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p19037 : Nat.Prime 19037 :=
  certified_prime (a:=2) (f:=[(2, 2), (4759, 1)]) (.cons p2 (.cons p4759 .nil)) (by decide +kernel)
private theorem p153073 : Nat.Prime 153073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p5828101403 : Nat.Prime 5828101403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19037, 1), (153073, 1)]) (.cons p2 (.cons p19037 (.cons p153073 .nil))) (by decide +kernel)
private theorem row19084 : Covered 19084 19085 :=
  one (certified_pair (j:=19084) (d:=441) p5828100521 p5828101403 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p6977 : Nat.Prime 6977 :=
  certified_prime (a:=3) (f:=[(2, 6), (109, 1)]) (.cons p2 (.cons p109 .nil)) (by decide +kernel)
private theorem p5828711387 : Nat.Prime 5828711387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (617, 1), (677, 1), (6977, 1)]) (.cons p2 (.cons p617 (.cons p677 (.cons p6977 .nil)))) (by decide +kernel)
private theorem p132833 : Nat.Prime 132833 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (593, 1)]) (.cons p2 (.cons p7 (.cons p593 .nil))) (by decide +kernel)
private theorem p5828712041 : Nat.Prime 5828712041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (1097, 1), (132833, 1)]) (.cons p2 (.cons p5 (.cons p1097 (.cons p132833 .nil)))) (by decide +kernel)
private theorem row19085 : Covered 19085 19086 :=
  one (certified_pair (j:=19085) (d:=327) p5828711387 p5828712041 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p17349173 : Nat.Prime 17349173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1607, 1), (2699, 1)]) (.cons p2 (.cons p1607 (.cons p2699 .nil))) (by decide +kernel)
private theorem p5829322129 : Nat.Prime 5829322129 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (17349173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17349173 .nil)))) (by decide +kernel)
private theorem p146849 : Nat.Prime 146849 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (353, 1)]) (.cons p2 (.cons p13 (.cons p353 .nil))) (by decide +kernel)
private theorem p1174793 : Nat.Prime 1174793 :=
  certified_prime (a:=3) (f:=[(2, 3), (146849, 1)]) (.cons p2 (.cons p146849 .nil)) (by decide +kernel)
private theorem p5829322867 : Nat.Prime 5829322867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (827, 1), (1174793, 1)]) (.cons p2 (.cons p3 (.cons p827 (.cons p1174793 .nil)))) (by decide +kernel)
private theorem row19086 : Covered 19086 19087 :=
  one (certified_pair (j:=19086) (d:=369) p5829322129 p5829322867 (by decide +kernel))
private theorem p5829933047 : Nat.Prime 5829933047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (29, 1), (37, 2), (617, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p29 (.cons p37 (.cons p617 .nil)))))) (by decide +kernel)
private theorem p6202057 : Nat.Prime 6202057 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (29, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p29 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p5829933581 : Nat.Prime 5829933581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (6202057, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p6202057 .nil)))) (by decide +kernel)
private theorem row19087 : Covered 19087 19088 :=
  one (certified_pair (j:=19087) (d:=267) p5829933047 p5829933581 (by decide +kernel))
private theorem p84437 : Nat.Prime 84437 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (101, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p101 .nil)))) (by decide +kernel)
private theorem p47791343 : Nat.Prime 47791343 :=
  certified_prime (a:=5) (f:=[(2, 1), (283, 1), (84437, 1)]) (.cons p2 (.cons p283 (.cons p84437 .nil))) (by decide +kernel)
private theorem p5830543847 : Nat.Prime 5830543847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (61, 1), (47791343, 1)]) (.cons p2 (.cons p61 (.cons p47791343 .nil))) (by decide +kernel)
private theorem p15791 : Nat.Prime 15791 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (1579, 1)]) (.cons p2 (.cons p5 (.cons p1579 .nil))) (by decide +kernel)
private theorem p2968709 : Nat.Prime 2968709 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (15791, 1)]) (.cons p2 (.cons p47 (.cons p15791 .nil))) (by decide +kernel)
private theorem p5830544477 : Nat.Prime 5830544477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (491, 1), (2968709, 1)]) (.cons p2 (.cons p491 (.cons p2968709 .nil))) (by decide +kernel)
private theorem row19088 : Covered 19088 19089 :=
  one (certified_pair (j:=19088) (d:=315) p5830543847 p5830544477 (by decide +kernel))
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p40494131 : Nat.Prime 40494131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (67, 1), (3181, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p67 (.cons p3181 .nil))))) (by decide +kernel)
private theorem p485929573 : Nat.Prime 485929573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (40494131, 1)]) (.cons p2 (.cons p3 (.cons p40494131 .nil))) (by decide +kernel)
private theorem p5831154877 : Nat.Prime 5831154877 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (485929573, 1)]) (.cons p2 (.cons p3 (.cons p485929573 .nil))) (by decide +kernel)
private theorem p5831155207 : Nat.Prime 5831155207 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (83, 1), (641, 1), (6089, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p641 (.cons p6089 .nil))))) (by decide +kernel)
private theorem row19089 : Covered 19089 19090 :=
  one (certified_pair (j:=19089) (d:=165) p5831154877 p5831155207 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p81769 : Nat.Prime 81769 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p3407 .nil))) (by decide +kernel)
private theorem p5831765081 : Nat.Prime 5831765081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (1783, 1), (81769, 1)]) (.cons p2 (.cons p5 (.cons p1783 (.cons p81769 .nil)))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p2915883413 : Nat.Prime 2915883413 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (19, 1), (131, 1), (1733, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p131 (.cons p1733 .nil))))) (by decide +kernel)
private theorem p5831766827 : Nat.Prime 5831766827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2915883413, 1)]) (.cons p2 (.cons p2915883413 .nil)) (by decide +kernel)
private theorem row19090 : Covered 19090 19091 :=
  one (certified_pair (j:=19090) (d:=873) p5831765081 p5831766827 (by decide +kernel))
private theorem p5832376757 : Nat.Prime 5832376757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (73, 1), (181, 1), (211, 1), (523, 1)]) (.cons p2 (.cons p73 (.cons p181 (.cons p211 (.cons p523 .nil))))) (by decide +kernel)
private theorem p51551 : Nat.Prime 51551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (1031, 1)]) (.cons p2 (.cons p5 (.cons p1031 .nil))) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p56569 : Nat.Prime 56569 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p2357 .nil))) (by decide +kernel)
private theorem p5832377039 : Nat.Prime 5832377039 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (51551, 1), (56569, 1)]) (.cons p2 (.cons p51551 (.cons p56569 .nil))) (by decide +kernel)
private theorem row19091 : Covered 19091 19092 :=
  one (certified_pair (j:=19091) (d:=141) p5832376757 p5832377039 (by decide +kernel))
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p16889 : Nat.Prime 16889 :=
  certified_prime (a:=3) (f:=[(2, 3), (2111, 1)]) (.cons p2 (.cons p2111 .nil)) (by decide +kernel)
private theorem p5832987709 : Nat.Prime 5832987709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (1693, 1), (16889, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1693 (.cons p16889 .nil))))) (by decide +kernel)
private theorem p12809 : Nat.Prime 12809 :=
  certified_prime (a:=3) (f:=[(2, 3), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p5832988039 : Nat.Prime 5832988039 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 5), (937, 1), (12809, 1)]) (.cons p2 (.cons p3 (.cons p937 (.cons p12809 .nil)))) (by decide +kernel)
private theorem row19092 : Covered 19092 19093 :=
  one (certified_pair (j:=19092) (d:=165) p5832987709 p5832988039 (by decide +kernel))
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p234187 : Nat.Prime 234187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (1697, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1697 .nil)))) (by decide +kernel)
private theorem p5833598171 : Nat.Prime 5833598171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (53, 1), (234187, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p53 (.cons p234187 .nil))))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p129959 : Nat.Prime 129959 :=
  certified_prime (a:=7) (f:=[(2, 1), (181, 1), (359, 1)]) (.cons p2 (.cons p181 (.cons p359 .nil))) (by decide +kernel)
private theorem p5833599593 : Nat.Prime 5833599593 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (31, 1), (181, 1), (129959, 1)]) (.cons p2 (.cons p31 (.cons p181 (.cons p129959 .nil)))) (by decide +kernel)
private theorem row19093 : Covered 19093 19094 :=
  one (certified_pair (j:=19093) (d:=711) p5833598171 p5833599593 (by decide +kernel))
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p35145841 : Nat.Prime 35145841 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (6367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p6367 .nil))))) (by decide +kernel)
private theorem p5834209607 : Nat.Prime 5834209607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (35145841, 1)]) (.cons p2 (.cons p83 (.cons p35145841 .nil))) (by decide +kernel)
private theorem p125101 : Nat.Prime 125101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 .nil)))) (by decide +kernel)
private theorem p5834210237 : Nat.Prime 5834210237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (89, 1), (131, 1), (125101, 1)]) (.cons p2 (.cons p89 (.cons p131 (.cons p125101 .nil)))) (by decide +kernel)
private theorem row19094 : Covered 19094 19095 :=
  one (certified_pair (j:=19094) (d:=315) p5834209607 p5834210237 (by decide +kernel))
private theorem p28837 : Nat.Prime 28837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p5834820907 : Nat.Prime 5834820907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (1249, 1), (28837, 1)]) (.cons p2 (.cons p3 (.cons p1249 (.cons p28837 .nil)))) (by decide +kernel)
private theorem p4420319 : Nat.Prime 4420319 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (71, 1), (4447, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p4447 .nil)))) (by decide +kernel)
private theorem p5834821081 : Nat.Prime 5834821081 :=
  certified_prime_with_fuel (fuel:=33) (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (4420319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p4420319 .nil))))) (by decide +kernel)
private theorem row19095 : Covered 19095 19096 :=
  one (certified_pair (j:=19095) (d:=87) p5834820907 p5834821081 (by decide +kernel))
private theorem p11527 : Nat.Prime 11527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 .nil)))) (by decide +kernel)
private theorem p2605103 : Nat.Prime 2605103 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (11527, 1)]) (.cons p2 (.cons p113 (.cons p11527 .nil))) (by decide +kernel)
private theorem p5210207 : Nat.Prime 5210207 :=
  certified_prime (a:=5) (f:=[(2, 1), (2605103, 1)]) (.cons p2 (.cons p2605103 .nil)) (by decide +kernel)
private theorem p2917715921 : Nat.Prime 2917715921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (5210207, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5210207 .nil)))) (by decide +kernel)
private theorem p5835431843 : Nat.Prime 5835431843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2917715921, 1)]) (.cons p2 (.cons p2917715921 .nil)) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p80369 : Nat.Prime 80369 :=
  certified_prime (a:=3) (f:=[(2, 4), (5023, 1)]) (.cons p2 (.cons p5023 .nil)) (by decide +kernel)
private theorem p5835432353 : Nat.Prime 5835432353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (2269, 1), (80369, 1)]) (.cons p2 (.cons p2269 (.cons p80369 .nil))) (by decide +kernel)
private theorem row19096 : Covered 19096 19097 :=
  one (certified_pair (j:=19096) (d:=255) p5835431843 p5835432353 (by decide +kernel))
private theorem p364752673 : Nat.Prime 364752673 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1), (199, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p199 (.cons p313 .nil))))) (by decide +kernel)
private theorem p5836042769 : Nat.Prime 5836042769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (364752673, 1)]) (.cons p2 (.cons p364752673 .nil)) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p6719 : Nat.Prime 6719 :=
  certified_prime (a:=11) (f:=[(2, 1), (3359, 1)]) (.cons p2 (.cons p3359 .nil)) (by decide +kernel)
private theorem p6302423 : Nat.Prime 6302423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (67, 1), (6719, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p6719 .nil)))) (by decide +kernel)
private theorem p5836043699 : Nat.Prime 5836043699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (463, 1), (6302423, 1)]) (.cons p2 (.cons p463 (.cons p6302423 .nil))) (by decide +kernel)
private theorem row19097 : Covered 19097 19098 :=
  one (certified_pair (j:=19097) (d:=465) p5836042769 p5836043699 (by decide +kernel))
private theorem p434081 : Nat.Prime 434081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (2713, 1)]) (.cons p2 (.cons p5 (.cons p2713 .nil))) (by decide +kernel)
private theorem p5836653127 : Nat.Prime 5836653127 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (83, 1), (434081, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p434081 .nil)))) (by decide +kernel)
private theorem p263911 : Nat.Prime 263911 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p463 .nil))))) (by decide +kernel)
private theorem p5836655677 : Nat.Prime 5836655677 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (97, 1), (263911, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 (.cons p263911 .nil))))) (by decide +kernel)
private theorem row19098 : Covered 19098 19099 :=
  one (certified_pair (j:=19098) (d:=1275) p5836653127 p5836655677 (by decide +kernel))
private theorem p8447 : Nat.Prime 8447 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p41 (.cons p103 .nil))) (by decide +kernel)
private theorem p5837265563 : Nat.Prime 5837265563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (167, 1), (2069, 1), (8447, 1)]) (.cons p2 (.cons p167 (.cons p2069 (.cons p8447 .nil)))) (by decide +kernel)
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p23473 : Nat.Prime 23473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p5837265641 : Nat.Prime 5837265641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (6217, 1), (23473, 1)]) (.cons p2 (.cons p5 (.cons p6217 (.cons p23473 .nil)))) (by decide +kernel)
private theorem row19099 : Covered 19099 19100 :=
  one (certified_pair (j:=19099) (d:=39) p5837265563 p5837265641 (by decide +kernel))
private theorem p6577 : Nat.Prime 6577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p44381 : Nat.Prime 44381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p317 .nil)))) (by decide +kernel)
private theorem p5837876741 : Nat.Prime 5837876741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (6577, 1), (44381, 1)]) (.cons p2 (.cons p5 (.cons p6577 (.cons p44381 .nil)))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3183139 : Nat.Prime 3183139 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p401 .nil)))) (by decide +kernel)
private theorem p5837876927 : Nat.Prime 5837876927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (131, 1), (3183139, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p3183139 .nil)))) (by decide +kernel)
private theorem row19100 : Covered 19100 19101 :=
  one (certified_pair (j:=19100) (d:=93) p5837876741 p5837876927 (by decide +kernel))
private theorem p81090109 : Nat.Prime 81090109 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (11, 1), (193, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 (.cons p1061 .nil))))) (by decide +kernel)
private theorem p324360437 : Nat.Prime 324360437 :=
  certified_prime (a:=2) (f:=[(2, 2), (81090109, 1)]) (.cons p2 (.cons p81090109 .nil)) (by decide +kernel)
private theorem p5838487867 : Nat.Prime 5838487867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (324360437, 1)]) (.cons p2 (.cons p3 (.cons p324360437 .nil))) (by decide +kernel)
private theorem p11057743 : Nat.Prime 11057743 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (193, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p243270347 : Nat.Prime 243270347 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (11057743, 1)]) (.cons p2 (.cons p11 (.cons p11057743 .nil))) (by decide +kernel)
private theorem p5838488329 : Nat.Prime 5838488329 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (243270347, 1)]) (.cons p2 (.cons p3 (.cons p243270347 .nil))) (by decide +kernel)
private theorem row19101 : Covered 19101 19102 :=
  one (certified_pair (j:=19101) (d:=231) p5838487867 p5838488329 (by decide +kernel))
private theorem p14820049 : Nat.Prime 14820049 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (97, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p5839099307 : Nat.Prime 5839099307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (197, 1), (14820049, 1)]) (.cons p2 (.cons p197 (.cons p14820049 .nil))) (by decide +kernel)
private theorem p78779 : Nat.Prime 78779 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (331, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p331 .nil)))) (by decide +kernel)
private theorem p5839099481 : Nat.Prime 5839099481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (109, 1), (78779, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p109 (.cons p78779 .nil))))) (by decide +kernel)
private theorem row19102 : Covered 19102 19103 :=
  one (certified_pair (j:=19102) (d:=87) p5839099307 p5839099481 (by decide +kernel))
private theorem p21617 : Nat.Prime 21617 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p193 .nil))) (by decide +kernel)
private theorem p778213 : Nat.Prime 778213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (21617, 1)]) (.cons p2 (.cons p3 (.cons p21617 .nil))) (by decide +kernel)
private theorem p5839710353 : Nat.Prime 5839710353 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (7, 1), (67, 1), (778213, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p778213 .nil)))) (by decide +kernel)
private theorem p14951 : Nat.Prime 14951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5839711091 : Nat.Prime 5839711091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (139, 1), (281, 1), (14951, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p281 (.cons p14951 .nil))))) (by decide +kernel)
private theorem row19103 : Covered 19103 19104 :=
  one (certified_pair (j:=19103) (d:=369) p5839710353 p5839711091 (by decide +kernel))
private theorem p327409 : Nat.Prime 327409 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p359 .nil)))) (by decide +kernel)
private theorem p5840321743 : Nat.Prime 5840321743 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (991, 1), (327409, 1)]) (.cons p2 (.cons p3 (.cons p991 (.cons p327409 .nil)))) (by decide +kernel)
private theorem p6083669 : Nat.Prime 6083669 :=
  certified_prime (a:=2) (f:=[(2, 2), (587, 1), (2591, 1)]) (.cons p2 (.cons p587 (.cons p2591 .nil))) (by decide +kernel)
private theorem p48669353 : Nat.Prime 48669353 :=
  certified_prime (a:=3) (f:=[(2, 3), (6083669, 1)]) (.cons p2 (.cons p6083669 .nil)) (by decide +kernel)
private theorem p97338707 : Nat.Prime 97338707 :=
  certified_prime (a:=2) (f:=[(2, 1), (48669353, 1)]) (.cons p2 (.cons p48669353 .nil)) (by decide +kernel)
private theorem p5840322421 : Nat.Prime 5840322421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (97338707, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97338707 .nil)))) (by decide +kernel)
private theorem row19104 : Covered 19104 19105 :=
  one (certified_pair (j:=19104) (d:=339) p5840321743 p5840322421 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p29347 : Nat.Prime 29347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p73 .nil)))) (by decide +kernel)
private theorem p5840933411 : Nat.Prime 5840933411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (1531, 1), (29347, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1531 (.cons p29347 .nil))))) (by decide +kernel)
private theorem p7936051 : Nat.Prime 7936051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (191, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p277 .nil))))) (by decide +kernel)
private theorem p5840933537 : Nat.Prime 5840933537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (23, 1), (7936051, 1)]) (.cons p2 (.cons p23 (.cons p7936051 .nil))) (by decide +kernel)
private theorem row19105 : Covered 19105 19106 :=
  one (certified_pair (j:=19105) (d:=63) p5840933411 p5840933537 (by decide +kernel))
private theorem p574051 : Nat.Prime 574051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (43, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p89 .nil))))) (by decide +kernel)
private theorem p3444307 : Nat.Prime 3444307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (574051, 1)]) (.cons p2 (.cons p3 (.cons p574051 .nil))) (by decide +kernel)
private theorem p5841544673 : Nat.Prime 5841544673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (53, 1), (3444307, 1)]) (.cons p2 (.cons p53 (.cons p3444307 .nil))) (by decide +kernel)
private theorem p15131 : Nat.Prime 15131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p544717 : Nat.Prime 544717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (15131, 1)]) (.cons p2 (.cons p3 (.cons p15131 .nil))) (by decide +kernel)
private theorem p417253223 : Nat.Prime 417253223 :=
  certified_prime (a:=5) (f:=[(2, 1), (383, 1), (544717, 1)]) (.cons p2 (.cons p383 (.cons p544717 .nil))) (by decide +kernel)
private theorem p5841545123 : Nat.Prime 5841545123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (417253223, 1)]) (.cons p2 (.cons p7 (.cons p417253223 .nil))) (by decide +kernel)
private theorem row19106 : Covered 19106 19107 :=
  one (certified_pair (j:=19106) (d:=225) p5841544673 p5841545123 (by decide +kernel))
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p5842155841 : Nat.Prime 5842155841 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 6), (3, 1), (5, 1), (31, 1), (109, 1), (1801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p109 (.cons p1801 .nil)))))) (by decide +kernel)
private theorem p10699921 : Nat.Prime 10699921 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p193 .nil)))))) (by decide +kernel)
private theorem p5842156867 : Nat.Prime 5842156867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (10699921, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p10699921 .nil))))) (by decide +kernel)
private theorem row19107 : Covered 19107 19108 :=
  one (certified_pair (j:=19107) (d:=513) p5842155841 p5842156867 (by decide +kernel))
private theorem p5842767521 : Nat.Prime 5842767521 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (5, 1), (19, 1), (503, 1), (3821, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p503 (.cons p3821 .nil))))) (by decide +kernel)
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p37940053 : Nat.Prime 37940053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (821, 1), (3851, 1)]) (.cons p2 (.cons p3 (.cons p821 (.cons p3851 .nil)))) (by decide +kernel)
private theorem p5842768163 : Nat.Prime 5842768163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (37940053, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p37940053 .nil)))) (by decide +kernel)
private theorem row19108 : Covered 19108 19109 :=
  one (certified_pair (j:=19108) (d:=321) p5842767521 p5842768163 (by decide +kernel))
private theorem p46861 : Nat.Prime 46861 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 .nil))))) (by decide +kernel)
private theorem p5843379257 : Nat.Prime 5843379257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (109, 1), (46861, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p109 (.cons p46861 .nil))))) (by decide +kernel)
private theorem p12959 : Nat.Prime 12959 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p544279 : Nat.Prime 544279 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (12959, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12959 .nil)))) (by decide +kernel)
private theorem p47896553 : Nat.Prime 47896553 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (544279, 1)]) (.cons p2 (.cons p11 (.cons p544279 .nil))) (by decide +kernel)
private theorem p5843379467 : Nat.Prime 5843379467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (61, 1), (47896553, 1)]) (.cons p2 (.cons p61 (.cons p47896553 .nil))) (by decide +kernel)
private theorem row19109 : Covered 19109 19110 :=
  one (certified_pair (j:=19109) (d:=105) p5843379257 p5843379467 (by decide +kernel))
private theorem p9521 : Nat.Prime 9521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5903021 : Nat.Prime 5903021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (9521, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p9521 .nil)))) (by decide +kernel)
private theorem p5843990791 : Nat.Prime 5843990791 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (5903021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p5903021 .nil))))) (by decide +kernel)
private theorem p37461481 : Nat.Prime 37461481 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (23, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p277 .nil)))))) (by decide +kernel)
private theorem p5843991037 : Nat.Prime 5843991037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (37461481, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37461481 .nil)))) (by decide +kernel)
private theorem row19110 : Covered 19110 19111 :=
  one (certified_pair (j:=19110) (d:=123) p5843990791 p5843991037 (by decide +kernel))
private theorem p8671517 : Nat.Prime 8671517 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1), (5077, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p5077 .nil)))) (by decide +kernel)
private theorem p5844602459 : Nat.Prime 5844602459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (337, 1), (8671517, 1)]) (.cons p2 (.cons p337 (.cons p8671517 .nil))) (by decide +kernel)
private theorem p15737 : Nat.Prime 15737 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (281, 1)]) (.cons p2 (.cons p7 (.cons p281 .nil))) (by decide +kernel)
private theorem p881273 : Nat.Prime 881273 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (15737, 1)]) (.cons p2 (.cons p7 (.cons p15737 .nil))) (by decide +kernel)
private theorem p5844602537 : Nat.Prime 5844602537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (829, 1), (881273, 1)]) (.cons p2 (.cons p829 (.cons p881273 .nil))) (by decide +kernel)
private theorem row19111 : Covered 19111 19112 :=
  one (certified_pair (j:=19111) (d:=39) p5844602459 p5844602537 (by decide +kernel))
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p208757641 : Nat.Prime 208757641 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (13, 1), (2731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p2731 .nil)))))) (by decide +kernel)
private theorem p5845213949 : Nat.Prime 5845213949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (208757641, 1)]) (.cons p2 (.cons p7 (.cons p208757641 .nil))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p549259 : Nat.Prime 549259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (2953, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2953 .nil)))) (by decide +kernel)
private theorem p5845214279 : Nat.Prime 5845214279 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (313, 1), (549259, 1)]) (.cons p2 (.cons p17 (.cons p313 (.cons p549259 .nil)))) (by decide +kernel)
private theorem row19112 : Covered 19112 19113 :=
  one (certified_pair (j:=19112) (d:=165) p5845213949 p5845214279 (by decide +kernel))
private theorem p1318409 : Nat.Prime 1318409 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (1811, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1811 .nil)))) (by decide +kernel)
private theorem p5845825507 : Nat.Prime 5845825507 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (739, 1), (1318409, 1)]) (.cons p2 (.cons p3 (.cons p739 (.cons p1318409 .nil)))) (by decide +kernel)
private theorem p189701 : Nat.Prime 189701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p5845826017 : Nat.Prime 5845826017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (107, 1), (189701, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p189701 .nil)))) (by decide +kernel)
private theorem row19113 : Covered 19113 19114 :=
  one (certified_pair (j:=19113) (d:=255) p5845825507 p5845826017 (by decide +kernel))
private theorem p17400109 : Nat.Prime 17400109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (193, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 (.cons p683 .nil))))) (by decide +kernel)
private theorem p208801309 : Nat.Prime 208801309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17400109, 1)]) (.cons p2 (.cons p3 (.cons p17400109 .nil))) (by decide +kernel)
private theorem p5846436653 : Nat.Prime 5846436653 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (208801309, 1)]) (.cons p2 (.cons p7 (.cons p208801309 .nil))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p5846438231 : Nat.Prime 5846438231 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (281, 1), (409, 1), (5087, 1)]) (.cons p2 (.cons p5 (.cons p281 (.cons p409 (.cons p5087 .nil))))) (by decide +kernel)
private theorem row19114 : Covered 19114 19115 :=
  one (certified_pair (j:=19114) (d:=789) p5846436653 p5846438231 (by decide +kernel))
private theorem p2768489 : Nat.Prime 2768489 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (47, 1), (199, 1)]) (.cons p2 (.cons p37 (.cons p47 (.cons p199 .nil)))) (by decide +kernel)
private theorem p33221869 : Nat.Prime 33221869 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (2768489, 1)]) (.cons p2 (.cons p3 (.cons p2768489 .nil))) (by decide +kernel)
private theorem p2923524473 : Nat.Prime 2923524473 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 1), (33221869, 1)]) (.cons p2 (.cons p11 (.cons p33221869 .nil))) (by decide +kernel)
private theorem p5847048947 : Nat.Prime 5847048947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2923524473, 1)]) (.cons p2 (.cons p2923524473 .nil)) (by decide +kernel)
private theorem p5847049361 : Nat.Prime 5847049361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (19, 1), (41, 1), (5519, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p41 (.cons p5519 .nil)))))) (by decide +kernel)
private theorem row19115 : Covered 19115 19116 :=
  one (certified_pair (j:=19115) (d:=207) p5847048947 p5847049361 (by decide +kernel))
private theorem p5847660877 : Nat.Prime 5847660877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (263, 1), (1153, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p1153 (.cons p1607 .nil))))) (by decide +kernel)
private theorem p5847660919 : Nat.Prime 5847660919 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 3), (11, 1), (17, 1), (83, 1), (6977, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p83 (.cons p6977 .nil)))))) (by decide +kernel)
private theorem row19116 : Covered 19116 19117 :=
  one (certified_pair (j:=19116) (d:=21) p5847660877 p5847660919 (by decide +kernel))
private theorem p11743 : Nat.Prime 11743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 .nil)))) (by decide +kernel)
private theorem p8893 : Nat.Prime 8893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p35573 : Nat.Prime 35573 :=
  certified_prime (a:=2) (f:=[(2, 2), (8893, 1)]) (.cons p2 (.cons p8893 .nil)) (by decide +kernel)
private theorem p5848272347 : Nat.Prime 5848272347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11743, 1), (35573, 1)]) (.cons p2 (.cons p7 (.cons p11743 (.cons p35573 .nil)))) (by decide +kernel)
private theorem p5848273 : Nat.Prime 5848273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (17, 1), (2389, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2389 .nil)))) (by decide +kernel)
private theorem p5848273001 : Nat.Prime 5848273001 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 3), (5848273, 1)]) (.cons p2 (.cons p5 (.cons p5848273 .nil))) (by decide +kernel)
private theorem row19117 : Covered 19117 19118 :=
  one (certified_pair (j:=19117) (d:=327) p5848272347 p5848273001 (by decide +kernel))
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p417777449 : Nat.Prime 417777449 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (17, 1), (97, 1), (2879, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p97 (.cons p2879 .nil))))) (by decide +kernel)
private theorem p5848884287 : Nat.Prime 5848884287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (417777449, 1)]) (.cons p2 (.cons p7 (.cons p417777449 .nil))) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p12011 : Nat.Prime 12011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1201, 1)]) (.cons p2 (.cons p5 (.cons p1201 .nil))) (by decide +kernel)
private theorem p720661 : Nat.Prime 720661 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (12011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12011 .nil)))) (by decide +kernel)
private theorem p5848884677 : Nat.Prime 5848884677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2029, 1), (720661, 1)]) (.cons p2 (.cons p2029 (.cons p720661 .nil))) (by decide +kernel)
private theorem row19118 : Covered 19118 19119 :=
  one (certified_pair (j:=19118) (d:=195) p5848884287 p5848884677 (by decide +kernel))
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p21163 : Nat.Prime 21163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p3527 .nil))) (by decide +kernel)
private theorem p5849495527 : Nat.Prime 5849495527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (6581, 1), (21163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6581 (.cons p21163 .nil))))) (by decide +kernel)
private theorem p33641 : Nat.Prime 33641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 2)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p162486031 : Nat.Prime 162486031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (33641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p33641 .nil)))))) (by decide +kernel)
private theorem p5849497117 : Nat.Prime 5849497117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (162486031, 1)]) (.cons p2 (.cons p3 (.cons p162486031 .nil))) (by decide +kernel)
private theorem row19119 : Covered 19119 19120 :=
  one (certified_pair (j:=19119) (d:=795) p5849495527 p5849497117 (by decide +kernel))
private theorem p4398577 : Nat.Prime 4398577 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p5850107411 : Nat.Prime 5850107411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (4398577, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p4398577 .nil))))) (by decide +kernel)
private theorem p12187727 : Nat.Prime 12187727 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (109, 1), (1511, 1)]) (.cons p2 (.cons p37 (.cons p109 (.cons p1511 .nil)))) (by decide +kernel)
private theorem p365631811 : Nat.Prime 365631811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (12187727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12187727 .nil)))) (by decide +kernel)
private theorem p5850108977 : Nat.Prime 5850108977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (365631811, 1)]) (.cons p2 (.cons p365631811 .nil)) (by decide +kernel)
private theorem row19120 : Covered 19120 19121 :=
  one (certified_pair (j:=19120) (d:=783) p5850107411 p5850108977 (by decide +kernel))
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p32083 : Nat.Prime 32083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5347, 1)]) (.cons p2 (.cons p3 (.cons p5347 .nil))) (by decide +kernel)
private theorem p5850720047 : Nat.Prime 5850720047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (4799, 1), (32083, 1)]) (.cons p2 (.cons p19 (.cons p4799 (.cons p32083 .nil)))) (by decide +kernel)
private theorem p74071 : Nat.Prime 74071 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p823 .nil)))) (by decide +kernel)
private theorem p5850720149 : Nat.Prime 5850720149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (31, 1), (74071, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 (.cons p74071 .nil))))) (by decide +kernel)
private theorem row19121 : Covered 19121 19122 :=
  one (certified_pair (j:=19121) (d:=51) p5850720047 p5850720149 (by decide +kernel))
private theorem p14717 : Nat.Prime 14717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (283, 1)]) (.cons p2 (.cons p13 (.cons p283 .nil))) (by decide +kernel)
private theorem p5851332031 : Nat.Prime 5851332031 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (457, 1), (14717, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p457 (.cons p14717 .nil)))))) (by decide +kernel)
private theorem p5851332037 : Nat.Prime 5851332037 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (11, 2), (19, 2), (61, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p61 .nil))))) (by decide +kernel)
private theorem row19122 : Covered 19122 19123 :=
  one (certified_pair (j:=19122) (d:=3) p5851332031 p5851332037 (by decide +kernel))
private theorem p26029 : Nat.Prime 26029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p5851943897 : Nat.Prime 5851943897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (157, 1), (179, 1), (26029, 1)]) (.cons p2 (.cons p157 (.cons p179 (.cons p26029 .nil)))) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p759401 : Nat.Prime 759401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (3797, 1)]) (.cons p2 (.cons p5 (.cons p3797 .nil))) (by decide +kernel)
private theorem p5851944107 : Nat.Prime 5851944107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3853, 1), (759401, 1)]) (.cons p2 (.cons p3853 (.cons p759401 .nil))) (by decide +kernel)
private theorem row19123 : Covered 19123 19124 :=
  one (certified_pair (j:=19123) (d:=105) p5851943897 p5851944107 (by decide +kernel))
private theorem p13099 : Nat.Prime 13099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 .nil)))) (by decide +kernel)
private theorem p5852554607 : Nat.Prime 5852554607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 2), (773, 1), (13099, 1)]) (.cons p2 (.cons p17 (.cons p773 (.cons p13099 .nil)))) (by decide +kernel)
private theorem p32321 : Nat.Prime 32321 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p5852557397 : Nat.Prime 5852557397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (223, 1), (32321, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p223 (.cons p32321 .nil))))) (by decide +kernel)
private theorem row19124 : Covered 19124 19125 :=
  one (certified_pair (j:=19124) (d:=1395) p5852554607 p5852557397 (by decide +kernel))
private theorem p13921 : Nat.Prime 13921 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p17519 : Nat.Prime 17519 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (461, 1)]) (.cons p2 (.cons p19 (.cons p461 .nil))) (by decide +kernel)
private theorem p5853167977 : Nat.Prime 5853167977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (13921, 1), (17519, 1)]) (.cons p2 (.cons p3 (.cons p13921 (.cons p17519 .nil)))) (by decide +kernel)
private theorem p5853168091 : Nat.Prime 5853168091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 3), (11, 2), (1567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p1567 .nil)))))) (by decide +kernel)
private theorem row19125 : Covered 19125 19126 :=
  one (certified_pair (j:=19125) (d:=57) p5853167977 p5853168091 (by decide +kernel))
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p5853778877 : Nat.Prime 5853778877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (1753, 1), (2617, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p1753 (.cons p2617 .nil))))) (by decide +kernel)
private theorem p863899 : Nat.Prime 863899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p307 .nil))))) (by decide +kernel)
private theorem p3455597 : Nat.Prime 3455597 :=
  certified_prime (a:=2) (f:=[(2, 2), (863899, 1)]) (.cons p2 (.cons p863899 .nil)) (by decide +kernel)
private theorem p5853781319 : Nat.Prime 5853781319 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 2), (3455597, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p3455597 .nil)))) (by decide +kernel)
private theorem row19126 : Covered 19126 19127 :=
  one (certified_pair (j:=19126) (d:=1221) p5853778877 p5853781319 (by decide +kernel))
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p5854391897 : Nat.Prime 5854391897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (37, 1), (2579, 1), (7669, 1)]) (.cons p2 (.cons p37 (.cons p2579 (.cons p7669 .nil)))) (by decide +kernel)
private theorem p641929 : Nat.Prime 641929 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (3821, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3821 .nil)))) (by decide +kernel)
private theorem p585439249 : Nat.Prime 585439249 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (19, 1), (641929, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p641929 .nil)))) (by decide +kernel)
private theorem p5854392491 : Nat.Prime 5854392491 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (585439249, 1)]) (.cons p2 (.cons p5 (.cons p585439249 .nil))) (by decide +kernel)
private theorem row19127 : Covered 19127 19128 :=
  one (certified_pair (j:=19127) (d:=297) p5854391897 p5854392491 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p53617 : Nat.Prime 53617 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p214469 : Nat.Prime 214469 :=
  certified_prime (a:=2) (f:=[(2, 2), (53617, 1)]) (.cons p2 (.cons p53617 .nil)) (by decide +kernel)
private theorem p5855003701 : Nat.Prime 5855003701 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (13, 1), (214469, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p214469 .nil)))))) (by decide +kernel)
private theorem p12799 : Nat.Prime 12799 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 4), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p76243 : Nat.Prime 76243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p131 .nil)))) (by decide +kernel)
private theorem p5855004943 : Nat.Prime 5855004943 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (12799, 1), (76243, 1)]) (.cons p2 (.cons p3 (.cons p12799 (.cons p76243 .nil)))) (by decide +kernel)
private theorem row19128 : Covered 19128 19129 :=
  one (certified_pair (j:=19128) (d:=621) p5855003701 p5855004943 (by decide +kernel))
private theorem p234131 : Nat.Prime 234131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (1801, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1801 .nil)))) (by decide +kernel)
private theorem p5855616311 : Nat.Prime 5855616311 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (41, 1), (61, 1), (234131, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p61 (.cons p234131 .nil))))) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p1463904163 : Nat.Prime 1463904163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (2719, 1), (4273, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2719 (.cons p4273 .nil))))) (by decide +kernel)
private theorem p5855616653 : Nat.Prime 5855616653 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1463904163, 1)]) (.cons p2 (.cons p1463904163 .nil)) (by decide +kernel)
private theorem row19129 : Covered 19129 19130 :=
  one (certified_pair (j:=19129) (d:=171) p5855616311 p5855616653 (by decide +kernel))
private theorem p61651 : Nat.Prime 61651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p5856228491 : Nat.Prime 5856228491 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (59, 1), (61651, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p59 (.cons p61651 .nil)))))) (by decide +kernel)
private theorem p38459 : Nat.Prime 38459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p67 .nil)))) (by decide +kernel)
private theorem p732028607 : Nat.Prime 732028607 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (307, 1), (38459, 1)]) (.cons p2 (.cons p31 (.cons p307 (.cons p38459 .nil)))) (by decide +kernel)
private theorem p5856228857 : Nat.Prime 5856228857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (732028607, 1)]) (.cons p2 (.cons p732028607 .nil)) (by decide +kernel)
private theorem row19130 : Covered 19130 19131 :=
  one (certified_pair (j:=19130) (d:=183) p5856228491 p5856228857 (by decide +kernel))
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p4670527 : Nat.Prime 4670527 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (61, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p1823 .nil))))) (by decide +kernel)
private theorem p5856840859 : Nat.Prime 5856840859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (4670527, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p4670527 .nil))))) (by decide +kernel)
private theorem p81345013 : Nat.Prime 81345013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (911, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p911 (.cons p1063 .nil))))) (by decide +kernel)
private theorem p5856840937 : Nat.Prime 5856840937 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (81345013, 1)]) (.cons p2 (.cons p3 (.cons p81345013 .nil))) (by decide +kernel)
private theorem row19131 : Covered 19131 19132 :=
  one (certified_pair (j:=19131) (d:=39) p5856840859 p5856840937 (by decide +kernel))
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p743143 : Nat.Prime 743143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (211, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p587 .nil)))) (by decide +kernel)
private theorem p5857453127 : Nat.Prime 5857453127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (563, 1), (743143, 1)]) (.cons p2 (.cons p7 (.cons p563 (.cons p743143 .nil)))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p2816083 : Nat.Prime 2816083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (101, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p11264333 : Nat.Prime 11264333 :=
  certified_prime (a:=2) (f:=[(2, 2), (2816083, 1)]) (.cons p2 (.cons p2816083 .nil)) (by decide +kernel)
private theorem p292872659 : Nat.Prime 292872659 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (11264333, 1)]) (.cons p2 (.cons p13 (.cons p11264333 .nil))) (by decide +kernel)
private theorem p5857453181 : Nat.Prime 5857453181 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (5, 1), (292872659, 1)]) (.cons p2 (.cons p5 (.cons p292872659 .nil))) (by decide +kernel)
private theorem row19132 : Covered 19132 19133 :=
  one (certified_pair (j:=19132) (d:=27) p5857453127 p5857453181 (by decide +kernel))
private theorem p3218717 : Nat.Prime 3218717 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 2), (151, 1)]) (.cons p2 (.cons p73 (.cons p151 .nil))) (by decide +kernel)
private theorem p5858064941 : Nat.Prime 5858064941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (3218717, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p3218717 .nil))))) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p5858065943 : Nat.Prime 5858065943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (223, 1), (2729, 1), (4813, 1)]) (.cons p2 (.cons p223 (.cons p2729 (.cons p4813 .nil)))) (by decide +kernel)
private theorem row19133 : Covered 19133 19134 :=
  one (certified_pair (j:=19133) (d:=501) p5858064941 p5858065943 (by decide +kernel))
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p659761 : Nat.Prime 659761 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (2749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2749 .nil)))) (by decide +kernel)
private theorem p5858677681 : Nat.Prime 5858677681 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (37, 1), (659761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p659761 .nil))))) (by decide +kernel)
private theorem p14519 : Nat.Prime 14519 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (17, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p61 .nil)))) (by decide +kernel)
private theorem p5858677843 : Nat.Prime 5858677843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (109, 1), (617, 1), (14519, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p617 (.cons p14519 .nil))))) (by decide +kernel)
private theorem row19134 : Covered 19134 19135 :=
  one (certified_pair (j:=19134) (d:=81) p5858677681 p5858677843 (by decide +kernel))
private theorem p28297 : Nat.Prime 28297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p5859290009 : Nat.Prime 5859290009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (181, 1), (28297, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p181 (.cons p28297 .nil))))) (by decide +kernel)
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p13679 : Nat.Prime 13679 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (977, 1)]) (.cons p2 (.cons p7 (.cons p977 .nil))) (by decide +kernel)
private theorem p5859290219 : Nat.Prime 5859290219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (61, 1), (3511, 1), (13679, 1)]) (.cons p2 (.cons p61 (.cons p3511 (.cons p13679 .nil)))) (by decide +kernel)
private theorem row19135 : Covered 19135 19136 :=
  one (certified_pair (j:=19135) (d:=105) p5859290009 p5859290219 (by decide +kernel))
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p24621439 : Nat.Prime 24621439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1823, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p1823 (.cons p2251 .nil)))) (by decide +kernel)
private theorem p5859902483 : Nat.Prime 5859902483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (24621439, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p24621439 .nil)))) (by decide +kernel)
private theorem p2023447 : Nat.Prime 2023447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p401 .nil)))) (by decide +kernel)
private theorem p5859902513 : Nat.Prime 5859902513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (181, 1), (2023447, 1)]) (.cons p2 (.cons p181 (.cons p2023447 .nil))) (by decide +kernel)
private theorem row19136 : Covered 19136 19137 :=
  one (certified_pair (j:=19136) (d:=15) p5859902483 p5859902513 (by decide +kernel))
private theorem p325584151 : Nat.Prime 325584151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (269, 1), (8069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 (.cons p8069 .nil))))) (by decide +kernel)
private theorem p5860514719 : Nat.Prime 5860514719 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 2), (325584151, 1)]) (.cons p2 (.cons p3 (.cons p325584151 .nil))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p56401 : Nat.Prime 56401 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p5860515109 : Nat.Prime 5860515109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1237, 1), (56401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1237 (.cons p56401 .nil))))) (by decide +kernel)
private theorem row19137 : Covered 19137 19138 :=
  one (certified_pair (j:=19137) (d:=195) p5860514719 p5860515109 (by decide +kernel))
private theorem p2930563613 : Nat.Prime 2930563613 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (281, 1), (26879, 1)]) (.cons p2 (.cons p97 (.cons p281 (.cons p26879 .nil)))) (by decide +kernel)
private theorem p5861127227 : Nat.Prime 5861127227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2930563613, 1)]) (.cons p2 (.cons p2930563613 .nil)) (by decide +kernel)
private theorem p1773949 : Nat.Prime 1773949 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (89, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p151 .nil))))) (by decide +kernel)
private theorem p5861127497 : Nat.Prime 5861127497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (59, 1), (1773949, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p1773949 .nil)))) (by decide +kernel)
private theorem row19138 : Covered 19138 19139 :=
  one (certified_pair (j:=19138) (d:=135) p5861127227 p5861127497 (by decide +kernel))
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p3762349 : Nat.Prime 3762349 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (157, 1), (1997, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p1997 .nil)))) (by decide +kernel)
private theorem p5861739743 : Nat.Prime 5861739743 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (19, 1), (41, 1), (3762349, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p3762349 .nil)))) (by decide +kernel)
private theorem p113161 : Nat.Prime 113161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p41869571 : Nat.Prime 41869571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (113161, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p113161 .nil)))) (by decide +kernel)
private theorem p5861739941 : Nat.Prime 5861739941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41869571, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41869571 .nil)))) (by decide +kernel)
private theorem row19139 : Covered 19139 19140 :=
  one (certified_pair (j:=19139) (d:=99) p5861739743 p5861739941 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p16703 : Nat.Prime 16703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1193, 1)]) (.cons p2 (.cons p7 (.cons p1193 .nil))) (by decide +kernel)
private theorem p5862352129 : Nat.Prime 5862352129 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 8), (3, 1), (457, 1), (16703, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p16703 .nil)))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p5862352579 : Nat.Prime 5862352579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (2207, 1), (8353, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p2207 (.cons p8353 .nil))))) (by decide +kernel)
private theorem row19140 : Covered 19140 19141 :=
  one (certified_pair (j:=19140) (d:=225) p5862352129 p5862352579 (by decide +kernel))
private theorem p1465741117 : Nat.Prime 1465741117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 2), (173, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 (.cons p1601 .nil))))) (by decide +kernel)
private theorem p5862964469 : Nat.Prime 5862964469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1465741117, 1)]) (.cons p2 (.cons p1465741117 .nil)) (by decide +kernel)
private theorem p127867 : Nat.Prime 127867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p211 .nil)))) (by decide +kernel)
private theorem p767203 : Nat.Prime 767203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (127867, 1)]) (.cons p2 (.cons p3 (.cons p127867 .nil))) (by decide +kernel)
private theorem p5862965327 : Nat.Prime 5862965327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3821, 1), (767203, 1)]) (.cons p2 (.cons p3821 (.cons p767203 .nil))) (by decide +kernel)
private theorem row19141 : Covered 19141 19142 :=
  one (certified_pair (j:=19141) (d:=429) p5862964469 p5862965327 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p6779 : Nat.Prime 6779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3389, 1)]) (.cons p2 (.cons p3389 .nil)) (by decide +kernel)
private theorem p5863577399 : Nat.Prime 5863577399 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (31, 1), (1993, 1), (6779, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p1993 (.cons p6779 .nil))))) (by decide +kernel)
private theorem p26347 : Nat.Prime 26347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4391, 1)]) (.cons p2 (.cons p3 (.cons p4391 .nil))) (by decide +kernel)
private theorem p1465894387 : Nat.Prime 1465894387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (281, 1), (26347, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p281 (.cons p26347 .nil))))) (by decide +kernel)
private theorem p5863577549 : Nat.Prime 5863577549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1465894387, 1)]) (.cons p2 (.cons p1465894387 .nil)) (by decide +kernel)
private theorem row19142 : Covered 19142 19143 :=
  one (certified_pair (j:=19142) (d:=75) p5863577399 p5863577549 (by decide +kernel))
private theorem p11677 : Nat.Prime 11677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p19547299 : Nat.Prime 19547299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (31, 1), (11677, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p11677 .nil)))) (by decide +kernel)
private theorem p5864189701 : Nat.Prime 5864189701 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (19547299, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19547299 .nil)))) (by decide +kernel)
private theorem p71807 : Nat.Prime 71807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (223, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p223 .nil)))) (by decide +kernel)
private theorem p5864190463 : Nat.Prime 5864190463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (349, 1), (71807, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p349 (.cons p71807 .nil))))) (by decide +kernel)
private theorem row19143 : Covered 19143 19144 :=
  one (certified_pair (j:=19143) (d:=381) p5864189701 p5864190463 (by decide +kernel))
private theorem p11827 : Nat.Prime 11827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p47309 : Nat.Prime 47309 :=
  certified_prime (a:=2) (f:=[(2, 2), (11827, 1)]) (.cons p2 (.cons p11827 .nil)) (by decide +kernel)
private theorem p5864802113 : Nat.Prime 5864802113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (13, 1), (149, 1), (47309, 1)]) (.cons p2 (.cons p13 (.cons p149 (.cons p47309 .nil)))) (by decide +kernel)
private theorem p6046189 : Nat.Prime 6046189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (12289, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p12289 .nil)))) (by decide +kernel)
private theorem p5864803331 : Nat.Prime 5864803331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (97, 1), (6046189, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p6046189 .nil)))) (by decide +kernel)
private theorem row19144 : Covered 19144 19145 :=
  one (certified_pair (j:=19144) (d:=609) p5864802113 p5864803331 (by decide +kernel))
private theorem p5865414977 : Nat.Prime 5865414977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (137, 1), (557, 1), (1201, 1)]) (.cons p2 (.cons p137 (.cons p557 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p11071 : Nat.Prime 11071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p586541581 : Nat.Prime 586541581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (883, 1), (11071, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p883 (.cons p11071 .nil))))) (by decide +kernel)
private theorem p5865415811 : Nat.Prime 5865415811 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (586541581, 1)]) (.cons p2 (.cons p5 (.cons p586541581 .nil))) (by decide +kernel)
private theorem row19145 : Covered 19145 19146 :=
  one (certified_pair (j:=19145) (d:=417) p5865414977 p5865415811 (by decide +kernel))
private theorem p82351 : Nat.Prime 82351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8729207 : Nat.Prime 8729207 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (82351, 1)]) (.cons p2 (.cons p53 (.cons p82351 .nil))) (by decide +kernel)
private theorem p488835593 : Nat.Prime 488835593 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (8729207, 1)]) (.cons p2 (.cons p7 (.cons p8729207 .nil))) (by decide +kernel)
private theorem p5866027117 : Nat.Prime 5866027117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (488835593, 1)]) (.cons p2 (.cons p3 (.cons p488835593 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p16631 : Nat.Prime 16631 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p1663 .nil))) (by decide +kernel)
private theorem p631979 : Nat.Prime 631979 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (16631, 1)]) (.cons p2 (.cons p19 (.cons p16631 .nil))) (by decide +kernel)
private theorem p5866029079 : Nat.Prime 5866029079 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1), (631979, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p631979 .nil)))))) (by decide +kernel)
private theorem row19146 : Covered 19146 19147 :=
  one (certified_pair (j:=19146) (d:=981) p5866027117 p5866029079 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p35772197 : Nat.Prime 35772197 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (359, 1), (859, 1)]) (.cons p2 (.cons p29 (.cons p359 (.cons p859 .nil)))) (by decide +kernel)
private theorem p5866640309 : Nat.Prime 5866640309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (35772197, 1)]) (.cons p2 (.cons p41 (.cons p35772197 .nil))) (by decide +kernel)
private theorem p349913 : Nat.Prime 349913 :=
  certified_prime (a:=3) (f:=[(2, 3), (191, 1), (229, 1)]) (.cons p2 (.cons p191 (.cons p229 .nil))) (by decide +kernel)
private theorem p5866641359 : Nat.Prime 5866641359 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (83, 1), (101, 1), (349913, 1)]) (.cons p2 (.cons p83 (.cons p101 (.cons p349913 .nil)))) (by decide +kernel)
private theorem row19147 : Covered 19147 19148 :=
  one (certified_pair (j:=19147) (d:=525) p5866640309 p5866641359 (by decide +kernel))
private theorem p11383 : Nat.Prime 11383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p5867253521 : Nat.Prime 5867253521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (379, 1), (11383, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p379 (.cons p11383 .nil))))) (by decide +kernel)
private theorem p1705597 : Nat.Prime 1705597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p2933626841 : Nat.Prime 2933626841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1), (1705597, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1705597 .nil)))) (by decide +kernel)
private theorem p5867253683 : Nat.Prime 5867253683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2933626841, 1)]) (.cons p2 (.cons p2933626841 .nil)) (by decide +kernel)
private theorem row19148 : Covered 19148 19149 :=
  one (certified_pair (j:=19148) (d:=81) p5867253521 p5867253683 (by decide +kernel))
private theorem p138191 : Nat.Prime 138191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p5867866243 : Nat.Prime 5867866243 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (337, 1), (138191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p337 (.cons p138191 .nil))))) (by decide +kernel)
private theorem p152809 : Nat.Prime 152809 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (6367, 1)]) (.cons p2 (.cons p3 (.cons p6367 .nil))) (by decide +kernel)
private theorem p6112361 : Nat.Prime 6112361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (152809, 1)]) (.cons p2 (.cons p5 (.cons p152809 .nil))) (by decide +kernel)
private theorem p5867866561 : Nat.Prime 5867866561 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 6), (3, 1), (5, 1), (6112361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6112361 .nil)))) (by decide +kernel)
private theorem row19149 : Covered 19149 19150 :=
  one (certified_pair (j:=19149) (d:=159) p5867866243 p5867866561 (by decide +kernel))
private theorem p201251 : Nat.Prime 201251 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 4), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p586847917 : Nat.Prime 586847917 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 6), (201251, 1)]) (.cons p2 (.cons p3 (.cons p201251 .nil))) (by decide +kernel)
private theorem p5868479171 : Nat.Prime 5868479171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (586847917, 1)]) (.cons p2 (.cons p5 (.cons p586847917 .nil))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p89809 : Nat.Prime 89809 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p1871 .nil))) (by decide +kernel)
private theorem p5868479297 : Nat.Prime 5868479297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (1021, 1), (89809, 1)]) (.cons p2 (.cons p1021 (.cons p89809 .nil))) (by decide +kernel)
private theorem row19150 : Covered 19150 19151 :=
  one (certified_pair (j:=19150) (d:=63) p5868479171 p5868479297 (by decide +kernel))
private theorem p16567 : Nat.Prime 16567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p251 .nil)))) (by decide +kernel)
private theorem p50595619 : Nat.Prime 50595619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (509, 1), (16567, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p16567 .nil)))) (by decide +kernel)
private theorem p2934545903 : Nat.Prime 2934545903 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (50595619, 1)]) (.cons p2 (.cons p29 (.cons p50595619 .nil))) (by decide +kernel)
private theorem p5869091807 : Nat.Prime 5869091807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2934545903, 1)]) (.cons p2 (.cons p2934545903 .nil)) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p117119 : Nat.Prime 117119 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (1889, 1)]) (.cons p2 (.cons p31 (.cons p1889 .nil))) (by decide +kernel)
private theorem p234239 : Nat.Prime 234239 :=
  certified_prime (a:=11) (f:=[(2, 1), (117119, 1)]) (.cons p2 (.cons p117119 .nil)) (by decide +kernel)
private theorem p1467273097 : Nat.Prime 1467273097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (29, 1), (234239, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p234239 .nil)))) (by decide +kernel)
private theorem p5869092389 : Nat.Prime 5869092389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1467273097, 1)]) (.cons p2 (.cons p1467273097 .nil)) (by decide +kernel)
private theorem row19151 : Covered 19151 19152 :=
  one (certified_pair (j:=19151) (d:=291) p5869091807 p5869092389 (by decide +kernel))
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p93419 : Nat.Prime 93419 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (3593, 1)]) (.cons p2 (.cons p13 (.cons p3593 .nil))) (by decide +kernel)
private theorem p4110437 : Nat.Prime 4110437 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (93419, 1)]) (.cons p2 (.cons p11 (.cons p93419 .nil))) (by decide +kernel)
private theorem p5869704037 : Nat.Prime 5869704037 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (4110437, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p4110437 .nil))))) (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p144931 : Nat.Prime 144931 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (4831, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4831 .nil)))) (by decide +kernel)
private theorem p13043791 : Nat.Prime 13043791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (144931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p144931 .nil)))) (by decide +kernel)
private theorem p5869705951 : Nat.Prime 5869705951 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (13043791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13043791 .nil)))) (by decide +kernel)
private theorem row19152 : Covered 19152 19153 :=
  one (certified_pair (j:=19152) (d:=957) p5869704037 p5869705951 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p189671 : Nat.Prime 189671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (1459, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1459 .nil)))) (by decide +kernel)
private theorem p5870317451 : Nat.Prime 5870317451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (619, 1), (189671, 1)]) (.cons p2 (.cons p5 (.cons p619 (.cons p189671 .nil)))) (by decide +kernel)
private theorem p7487651 : Nat.Prime 7487651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (23, 1), (383, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p383 .nil))))) (by decide +kernel)
private theorem p733789799 : Nat.Prime 733789799 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (7487651, 1)]) (.cons p2 (.cons p7 (.cons p7487651 .nil))) (by decide +kernel)
private theorem p5870318393 : Nat.Prime 5870318393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (733789799, 1)]) (.cons p2 (.cons p733789799 .nil)) (by decide +kernel)
private theorem row19153 : Covered 19153 19154 :=
  one (certified_pair (j:=19153) (d:=471) p5870317451 p5870318393 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1467732709 : Nat.Prime 1467732709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (659, 1), (4759, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p659 (.cons p4759 .nil))))) (by decide +kernel)
private theorem p5870930837 : Nat.Prime 5870930837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1467732709, 1)]) (.cons p2 (.cons p1467732709 .nil)) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p850613 : Nat.Prime 850613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (1787, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1787 .nil)))) (by decide +kernel)
private theorem p5870930927 : Nat.Prime 5870930927 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (29, 1), (850613, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p29 (.cons p850613 .nil))))) (by decide +kernel)
private theorem row19154 : Covered 19154 19155 :=
  one (certified_pair (j:=19154) (d:=45) p5870930837 p5870930927 (by decide +kernel))
private theorem p309289 : Nat.Prime 309289 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (7, 2), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p5871542377 : Nat.Prime 5871542377 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (113, 1), (309289, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p309289 .nil))))) (by decide +kernel)
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p65239393 : Nat.Prime 65239393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (127, 1), (5351, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p5351 .nil)))) (by decide +kernel)
private theorem p5871545371 : Nat.Prime 5871545371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (65239393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p65239393 .nil)))) (by decide +kernel)
private theorem row19155 : Covered 19155 19156 :=
  one (certified_pair (j:=19155) (d:=1497) p5871542377 p5871545371 (by decide +kernel))
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p10181 : Nat.Prime 10181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p509 .nil))) (by decide +kernel)
private theorem p5872156457 : Nat.Prime 5872156457 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (17, 1), (4241, 1), (10181, 1)]) (.cons p2 (.cons p17 (.cons p4241 (.cons p10181 .nil)))) (by decide +kernel)
private theorem p16971553 : Nat.Prime 16971553 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (13, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1511 .nil)))) (by decide +kernel)
private theorem p5872157339 : Nat.Prime 5872157339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (173, 1), (16971553, 1)]) (.cons p2 (.cons p173 (.cons p16971553 .nil))) (by decide +kernel)
private theorem row19156 : Covered 19156 19157 :=
  one (certified_pair (j:=19156) (d:=441) p5872156457 p5872157339 (by decide +kernel))
private theorem p325181 : Nat.Prime 325181 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (71, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p229 .nil)))) (by decide +kernel)
private theorem p83896699 : Nat.Prime 83896699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (325181, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p325181 .nil)))) (by decide +kernel)
private theorem p5872768931 : Nat.Prime 5872768931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (83896699, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83896699 .nil)))) (by decide +kernel)
private theorem p18133 : Nat.Prime 18133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p5872770977 : Nat.Prime 5872770977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (29, 1), (349, 1), (18133, 1)]) (.cons p2 (.cons p29 (.cons p349 (.cons p18133 .nil)))) (by decide +kernel)
private theorem row19157 : Covered 19157 19158 :=
  one (certified_pair (j:=19157) (d:=1023) p5872768931 p5872770977 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p20231 : Nat.Prime 20231 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (7, 1), (17, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p978897167 : Nat.Prime 978897167 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1861, 1), (20231, 1)]) (.cons p2 (.cons p13 (.cons p1861 (.cons p20231 .nil)))) (by decide +kernel)
private theorem p5873383003 : Nat.Prime 5873383003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (978897167, 1)]) (.cons p2 (.cons p3 (.cons p978897167 .nil))) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p16314953 : Nat.Prime 16314953 :=
  certified_prime (a:=3) (f:=[(2, 3), (1277, 1), (1597, 1)]) (.cons p2 (.cons p1277 (.cons p1597 .nil))) (by decide +kernel)
private theorem p5873383081 : Nat.Prime 5873383081 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (16314953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16314953 .nil)))) (by decide +kernel)
private theorem row19158 : Covered 19158 19159 :=
  one (certified_pair (j:=19158) (d:=39) p5873383003 p5873383081 (by decide +kernel))
private theorem p24971 : Nat.Prime 24971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p227 .nil)))) (by decide +kernel)
private theorem p49943 : Nat.Prime 49943 :=
  certified_prime (a:=5) (f:=[(2, 1), (24971, 1)]) (.cons p2 (.cons p24971 .nil)) (by decide +kernel)
private theorem p5873996003 : Nat.Prime 5873996003 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (31, 1), (271, 1), (49943, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p271 (.cons p49943 .nil))))) (by decide +kernel)
private theorem p15797 : Nat.Prime 15797 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (359, 1)]) (.cons p2 (.cons p11 (.cons p359 .nil))) (by decide +kernel)
private theorem p221159 : Nat.Prime 221159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (15797, 1)]) (.cons p2 (.cons p7 (.cons p15797 .nil))) (by decide +kernel)
private theorem p442319 : Nat.Prime 442319 :=
  certified_prime (a:=11) (f:=[(2, 1), (221159, 1)]) (.cons p2 (.cons p221159 .nil)) (by decide +kernel)
private theorem p5873996321 : Nat.Prime 5873996321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (83, 1), (442319, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p442319 .nil)))) (by decide +kernel)
private theorem row19159 : Covered 19159 19160 :=
  one (certified_pair (j:=19159) (d:=159) p5873996003 p5873996321 (by decide +kernel))
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p22013 : Nat.Prime 22013 :=
  certified_prime (a:=2) (f:=[(2, 2), (5503, 1)]) (.cons p2 (.cons p5503 .nil)) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p26687 : Nat.Prime 26687 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1213, 1)]) (.cons p2 (.cons p11 (.cons p1213 .nil))) (by decide +kernel)
private theorem p5874609311 : Nat.Prime 5874609311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (22013, 1), (26687, 1)]) (.cons p2 (.cons p5 (.cons p22013 (.cons p26687 .nil)))) (by decide +kernel)
private theorem p5874609317 : Nat.Prime 5874609317 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (19, 2), (2017, 2)]) (.cons p2 (.cons p19 (.cons p2017 .nil))) (by decide +kernel)
private theorem row19160 : Covered 19160 19161 :=
  one (certified_pair (j:=19160) (d:=3) p5874609311 p5874609317 (by decide +kernel))
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p51537029 : Nat.Prime 51537029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3313, 1), (3889, 1)]) (.cons p2 (.cons p3313 (.cons p3889 .nil))) (by decide +kernel)
private theorem p5875221307 : Nat.Prime 5875221307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (51537029, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p51537029 .nil)))) (by decide +kernel)
private theorem p43777 : Nat.Prime 43777 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p81600329 : Nat.Prime 81600329 :=
  certified_prime (a:=3) (f:=[(2, 3), (233, 1), (43777, 1)]) (.cons p2 (.cons p233 (.cons p43777 .nil))) (by decide +kernel)
private theorem p5875223689 : Nat.Prime 5875223689 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (81600329, 1)]) (.cons p2 (.cons p3 (.cons p81600329 .nil))) (by decide +kernel)
private theorem row19161 : Covered 19161 19162 :=
  one (certified_pair (j:=19161) (d:=1191) p5875221307 p5875223689 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p27211 : Nat.Prime 27211 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p907 .nil)))) (by decide +kernel)
private theorem p183619829 : Nat.Prime 183619829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (241, 1), (27211, 1)]) (.cons p2 (.cons p7 (.cons p241 (.cons p27211 .nil)))) (by decide +kernel)
private theorem p5875834529 : Nat.Prime 5875834529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (183619829, 1)]) (.cons p2 (.cons p183619829 .nil)) (by decide +kernel)
private theorem p4951 : Nat.Prime 4951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p593399 : Nat.Prime 593399 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (29, 1), (787, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p787 .nil)))) (by decide +kernel)
private theorem p5875836899 : Nat.Prime 5875836899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4951, 1), (593399, 1)]) (.cons p2 (.cons p4951 (.cons p593399 .nil))) (by decide +kernel)
private theorem row19162 : Covered 19162 19163 :=
  one (certified_pair (j:=19162) (d:=1185) p5875834529 p5875836899 (by decide +kernel))
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8573 : Nat.Prime 8573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2143, 1)]) (.cons p2 (.cons p2143 .nil)) (by decide +kernel)
private theorem p34273 : Nat.Prime 34273 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5876448581 : Nat.Prime 5876448581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (8573, 1), (34273, 1)]) (.cons p2 (.cons p5 (.cons p8573 (.cons p34273 .nil)))) (by decide +kernel)
private theorem p94781441 : Nat.Prime 94781441 :=
  certified_prime (a:=3) (f:=[(2, 14), (5, 1), (13, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p89 .nil)))) (by decide +kernel)
private theorem p5876449343 : Nat.Prime 5876449343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (94781441, 1)]) (.cons p2 (.cons p31 (.cons p94781441 .nil))) (by decide +kernel)
private theorem row19163 : Covered 19163 19164 :=
  one (certified_pair (j:=19163) (d:=381) p5876448581 p5876449343 (by decide +kernel))
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p5877061321 : Nat.Prime 5877061321 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (1013, 1), (3719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1013 (.cons p3719 .nil)))))) (by decide +kernel)
private theorem p54499 : Nat.Prime 54499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p293 .nil)))) (by decide +kernel)
private theorem p5877063163 : Nat.Prime 5877063163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (1997, 1), (54499, 1)]) (.cons p2 (.cons p3 (.cons p1997 (.cons p54499 .nil)))) (by decide +kernel)
private theorem row19164 : Covered 19164 19165 :=
  one (certified_pair (j:=19164) (d:=921) p5877061321 p5877063163 (by decide +kernel))
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p5877675341 : Nat.Prime 5877675341 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (29, 1), (1877, 1), (5399, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1877 (.cons p5399 .nil))))) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p2494769 : Nat.Prime 2494769 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (3803, 1)]) (.cons p2 (.cons p41 (.cons p3803 .nil))) (by decide +kernel)
private theorem p2938837883 : Nat.Prime 2938837883 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (31, 1), (2494769, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p2494769 .nil)))) (by decide +kernel)
private theorem p5877675767 : Nat.Prime 5877675767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2938837883, 1)]) (.cons p2 (.cons p2938837883 .nil)) (by decide +kernel)
private theorem row19165 : Covered 19165 19166 :=
  one (certified_pair (j:=19165) (d:=213) p5877675341 p5877675767 (by decide +kernel))
private theorem p35411377 : Nat.Prime 35411377 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 2), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p5878288583 : Nat.Prime 5878288583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (35411377, 1)]) (.cons p2 (.cons p83 (.cons p35411377 .nil))) (by decide +kernel)
private theorem p310889 : Nat.Prime 310889 :=
  certified_prime (a:=3) (f:=[(2, 3), (38861, 1)]) (.cons p2 (.cons p38861 .nil)) (by decide +kernel)
private theorem p5878289213 : Nat.Prime 5878289213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (163, 1), (310889, 1)]) (.cons p2 (.cons p29 (.cons p163 (.cons p310889 .nil)))) (by decide +kernel)
private theorem row19166 : Covered 19166 19167 :=
  one (certified_pair (j:=19166) (d:=315) p5878288583 p5878289213 (by decide +kernel))
private theorem p5878902241 : Nat.Prime 5878902241 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 5), (3, 4), (5, 1), (71, 1), (6389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p6389 .nil))))) (by decide +kernel)
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p34807 : Nat.Prime 34807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5801, 1)]) (.cons p2 (.cons p3 (.cons p5801 .nil))) (by decide +kernel)
private theorem p979817051 : Nat.Prime 979817051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (563, 1), (34807, 1)]) (.cons p2 (.cons p5 (.cons p563 (.cons p34807 .nil)))) (by decide +kernel)
private theorem p5878902307 : Nat.Prime 5878902307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (979817051, 1)]) (.cons p2 (.cons p3 (.cons p979817051 .nil))) (by decide +kernel)
private theorem row19167 : Covered 19167 19168 :=
  one (certified_pair (j:=19167) (d:=33) p5878902241 p5878902307 (by decide +kernel))
private theorem p38333 : Nat.Prime 38333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 2)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p5879515541 : Nat.Prime 5879515541 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7669, 1), (38333, 1)]) (.cons p2 (.cons p5 (.cons p7669 (.cons p38333 .nil)))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p386963 : Nat.Prime 386963 :=
  certified_prime (a:=2) (f:=[(2, 1), (163, 1), (1187, 1)]) (.cons p2 (.cons p163 (.cons p1187 .nil))) (by decide +kernel)
private theorem p5879515823 : Nat.Prime 5879515823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (71, 1), (107, 1), (386963, 1)]) (.cons p2 (.cons p71 (.cons p107 (.cons p386963 .nil)))) (by decide +kernel)
private theorem row19168 : Covered 19168 19169 :=
  one (certified_pair (j:=19168) (d:=141) p5879515541 p5879515823 (by decide +kernel))
private theorem p1360511 : Nat.Prime 1360511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (53, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 (.cons p151 .nil))))) (by decide +kernel)
private theorem p5880128543 : Nat.Prime 5880128543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2161, 1), (1360511, 1)]) (.cons p2 (.cons p2161 (.cons p1360511 .nil))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p11299 : Nat.Prime 11299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p45197 : Nat.Prime 45197 :=
  certified_prime (a:=2) (f:=[(2, 2), (11299, 1)]) (.cons p2 (.cons p11299 .nil)) (by decide +kernel)
private theorem p5880129701 : Nat.Prime 5880129701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (1301, 1), (45197, 1)]) (.cons p2 (.cons p5 (.cons p1301 (.cons p45197 .nil)))) (by decide +kernel)
private theorem row19169 : Covered 19169 19170 :=
  one (certified_pair (j:=19169) (d:=579) p5880128543 p5880129701 (by decide +kernel))
private theorem p384061 : Nat.Prime 384061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p173 .nil))))) (by decide +kernel)
private theorem p33797369 : Nat.Prime 33797369 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (384061, 1)]) (.cons p2 (.cons p11 (.cons p384061 .nil))) (by decide +kernel)
private theorem p5880742207 : Nat.Prime 5880742207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (33797369, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p33797369 .nil)))) (by decide +kernel)
private theorem p14001769 : Nat.Prime 14001769 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 3), (11, 1), (71, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 (.cons p83 .nil))))) (by decide +kernel)
private theorem p5880742981 : Nat.Prime 5880742981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (14001769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p14001769 .nil))))) (by decide +kernel)
private theorem row19170 : Covered 19170 19171 :=
  one (certified_pair (j:=19170) (d:=387) p5880742207 p5880742981 (by decide +kernel))
private theorem p13463 : Nat.Prime 13463 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (127, 1)]) (.cons p2 (.cons p53 (.cons p127 .nil))) (by decide +kernel)
private theorem p350039 : Nat.Prime 350039 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (13463, 1)]) (.cons p2 (.cons p13 (.cons p13463 .nil))) (by decide +kernel)
private theorem p5881355279 : Nat.Prime 5881355279 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (31, 1), (271, 1), (350039, 1)]) (.cons p2 (.cons p31 (.cons p271 (.cons p350039 .nil)))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p48271 : Nat.Prime 48271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1609 .nil)))) (by decide +kernel)
private theorem p482711 : Nat.Prime 482711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (48271, 1)]) (.cons p2 (.cons p5 (.cons p48271 .nil))) (by decide +kernel)
private theorem p965423 : Nat.Prime 965423 :=
  certified_prime (a:=5) (f:=[(2, 1), (482711, 1)]) (.cons p2 (.cons p482711 .nil)) (by decide +kernel)
private theorem p5881356917 : Nat.Prime 5881356917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1523, 1), (965423, 1)]) (.cons p2 (.cons p1523 (.cons p965423 .nil))) (by decide +kernel)
private theorem row19171 : Covered 19171 19172 :=
  one (certified_pair (j:=19171) (d:=819) p5881355279 p5881356917 (by decide +kernel))
private theorem p256877 : Nat.Prime 256877 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (431, 1)]) (.cons p2 (.cons p149 (.cons p431 .nil))) (by decide +kernel)
private theorem p5881969547 : Nat.Prime 5881969547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (107, 2), (256877, 1)]) (.cons p2 (.cons p107 (.cons p256877 .nil))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1215283 : Nat.Prime 1215283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (3433, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p3433 .nil)))) (by decide +kernel)
private theorem p5881969721 : Nat.Prime 5881969721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 2), (1215283, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1215283 .nil)))) (by decide +kernel)
private theorem row19172 : Covered 19172 19173 :=
  one (certified_pair (j:=19172) (d:=87) p5881969547 p5881969721 (by decide +kernel))
private theorem p5882582941 : Nat.Prime 5882582941 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (31, 1), (211, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p31 (.cons p211 (.cons p1153 .nil))))))) (by decide +kernel)
private theorem p41243 : Nat.Prime 41243 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1213, 1)]) (.cons p2 (.cons p17 (.cons p1213 .nil))) (by decide +kernel)
private theorem p494917 : Nat.Prime 494917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41243, 1)]) (.cons p2 (.cons p3 (.cons p41243 .nil))) (by decide +kernel)
private theorem p5882583463 : Nat.Prime 5882583463 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (283, 1), (494917, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 (.cons p494917 .nil))))) (by decide +kernel)
private theorem row19173 : Covered 19173 19174 :=
  one (certified_pair (j:=19173) (d:=261) p5882582941 p5882583463 (by decide +kernel))
private theorem p1544957 : Nat.Prime 1544957 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (23, 1), (2399, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p2399 .nil)))) (by decide +kernel)
private theorem p12359657 : Nat.Prime 12359657 :=
  certified_prime (a:=3) (f:=[(2, 3), (1544957, 1)]) (.cons p2 (.cons p1544957 .nil)) (by decide +kernel)
private theorem p5883196733 : Nat.Prime 5883196733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (12359657, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p12359657 .nil)))) (by decide +kernel)
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p1772047 : Nat.Prime 1772047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (5791, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5791 .nil)))) (by decide +kernel)
private theorem p7088189 : Nat.Prime 7088189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1772047, 1)]) (.cons p2 (.cons p1772047 .nil)) (by decide +kernel)
private theorem p5883196871 : Nat.Prime 5883196871 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (83, 1), (7088189, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p7088189 .nil)))) (by decide +kernel)
private theorem row19174 : Covered 19174 19175 :=
  one (certified_pair (j:=19174) (d:=69) p5883196733 p5883196871 (by decide +kernel))
private theorem p172001 : Nat.Prime 172001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p5883810209 : Nat.Prime 5883810209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (1069, 1), (172001, 1)]) (.cons p2 (.cons p1069 (.cons p172001 .nil))) (by decide +kernel)
private theorem p85201 : Nat.Prime 85201 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p5883810659 : Nat.Prime 5883810659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (43, 1), (73, 1), (85201, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p73 (.cons p85201 .nil))))) (by decide +kernel)
private theorem row19175 : Covered 19175 19176 :=
  one (certified_pair (j:=19175) (d:=225) p5883810209 p5883810659 (by decide +kernel))
private theorem p5884423777 : Nat.Prime 5884423777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (11, 1), (23, 1), (83, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p83 (.cons p139 .nil))))))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p2672309 : Nat.Prime 2672309 :=
  certified_prime (a:=2) (f:=[(2, 2), (643, 1), (1039, 1)]) (.cons p2 (.cons p643 (.cons p1039 .nil))) (by decide +kernel)
private theorem p5884424419 : Nat.Prime 5884424419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (367, 1), (2672309, 1)]) (.cons p2 (.cons p3 (.cons p367 (.cons p2672309 .nil)))) (by decide +kernel)
private theorem row19176 : Covered 19176 19177 :=
  one (certified_pair (j:=19176) (d:=321) p5884423777 p5884424419 (by decide +kernel))
private theorem p5885037629 : Nat.Prime 5885037629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 2), (29, 1), (349, 1), (503, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p349 (.cons p503 .nil))))) (by decide +kernel)
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p33062011 : Nat.Prime 33062011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (431, 1), (2557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p431 (.cons p2557 .nil))))) (by decide +kernel)
private theorem p5885037959 : Nat.Prime 5885037959 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (89, 1), (33062011, 1)]) (.cons p2 (.cons p89 (.cons p33062011 .nil))) (by decide +kernel)
private theorem row19177 : Covered 19177 19178 :=
  one (certified_pair (j:=19177) (d:=165) p5885037629 p5885037959 (by decide +kernel))
private theorem p515381 : Nat.Prime 515381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p353 .nil)))) (by decide +kernel)
private theorem p5885651021 : Nat.Prime 5885651021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (571, 1), (515381, 1)]) (.cons p2 (.cons p5 (.cons p571 (.cons p515381 .nil)))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p34469 : Nat.Prime 34469 :=
  certified_prime (a:=10) (f:=[(2, 2), (7, 1), (1231, 1)]) (.cons p2 (.cons p7 (.cons p1231 .nil))) (by decide +kernel)
private theorem p4412033 : Nat.Prime 4412033 :=
  certified_prime (a:=3) (f:=[(2, 7), (34469, 1)]) (.cons p2 (.cons p34469 .nil)) (by decide +kernel)
private theorem p5885652023 : Nat.Prime 5885652023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (29, 1), (4412033, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p4412033 .nil)))) (by decide +kernel)
private theorem row19178 : Covered 19178 19179 :=
  one (certified_pair (j:=19178) (d:=501) p5885651021 p5885652023 (by decide +kernel))
private theorem p49052209 : Nat.Prime 49052209 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (17, 1), (47, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p1279 .nil))))) (by decide +kernel)
private theorem p490522091 : Nat.Prime 490522091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (49052209, 1)]) (.cons p2 (.cons p5 (.cons p49052209 .nil))) (by decide +kernel)
private theorem p5886265093 : Nat.Prime 5886265093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (490522091, 1)]) (.cons p2 (.cons p3 (.cons p490522091 .nil))) (by decide +kernel)
private theorem p11541697 : Nat.Prime 11541697 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (47, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1279 .nil)))) (by decide +kernel)
private theorem p5886265471 : Nat.Prime 5886265471 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (11541697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p11541697 .nil))))) (by decide +kernel)
private theorem row19179 : Covered 19179 19180 :=
  one (certified_pair (j:=19179) (d:=189) p5886265093 p5886265471 (by decide +kernel))
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p5886878801 : Nat.Prime 5886878801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (11, 1), (271, 1), (4937, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p271 (.cons p4937 .nil))))) (by decide +kernel)
private theorem p2943439673 : Nat.Prime 2943439673 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (59, 1), (277, 1), (479, 1)]) (.cons p2 (.cons p47 (.cons p59 (.cons p277 (.cons p479 .nil))))) (by decide +kernel)
private theorem p5886879347 : Nat.Prime 5886879347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2943439673, 1)]) (.cons p2 (.cons p2943439673 .nil)) (by decide +kernel)
private theorem row19180 : Covered 19180 19181 :=
  one (certified_pair (j:=19180) (d:=273) p5886878801 p5886879347 (by decide +kernel))
private theorem p210267601 : Nat.Prime 210267601 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (137, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p1279 .nil))))) (by decide +kernel)
private theorem p5887492829 : Nat.Prime 5887492829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (210267601, 1)]) (.cons p2 (.cons p7 (.cons p210267601 .nil))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p7109 : Nat.Prime 7109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1777, 1)]) (.cons p2 (.cons p1777 .nil)) (by decide +kernel)
private theorem p56873 : Nat.Prime 56873 :=
  certified_prime (a:=3) (f:=[(2, 3), (7109, 1)]) (.cons p2 (.cons p7109 .nil)) (by decide +kernel)
private theorem p1471873241 : Nat.Prime 1471873241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (647, 1), (56873, 1)]) (.cons p2 (.cons p5 (.cons p647 (.cons p56873 .nil)))) (by decide +kernel)
private theorem p2943746483 : Nat.Prime 2943746483 :=
  certified_prime (a:=2) (f:=[(2, 1), (1471873241, 1)]) (.cons p2 (.cons p1471873241 .nil)) (by decide +kernel)
private theorem p5887492967 : Nat.Prime 5887492967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2943746483, 1)]) (.cons p2 (.cons p2943746483 .nil)) (by decide +kernel)
private theorem row19181 : Covered 19181 19182 :=
  one (certified_pair (j:=19181) (d:=69) p5887492829 p5887492967 (by decide +kernel))
private theorem p327117041 : Nat.Prime 327117041 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (23, 1), (139, 1), (1279, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p139 (.cons p1279 .nil))))) (by decide +kernel)
private theorem p5888106739 : Nat.Prime 5888106739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (327117041, 1)]) (.cons p2 (.cons p3 (.cons p327117041 .nil))) (by decide +kernel)
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p5888106769 : Nat.Prime 5888106769 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (31, 1), (727, 1), (5443, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p727 (.cons p5443 .nil))))) (by decide +kernel)
private theorem row19182 : Covered 19182 19183 :=
  one (certified_pair (j:=19182) (d:=15) p5888106739 p5888106769 (by decide +kernel))
private theorem p87797 : Nat.Prime 87797 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (467, 1)]) (.cons p2 (.cons p47 (.cons p467 .nil))) (by decide +kernel)
private theorem p736090049 : Nat.Prime 736090049 :=
  certified_prime (a:=3) (f:=[(2, 6), (131, 1), (87797, 1)]) (.cons p2 (.cons p131 (.cons p87797 .nil))) (by decide +kernel)
private theorem p5888720393 : Nat.Prime 5888720393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (736090049, 1)]) (.cons p2 (.cons p736090049 .nil)) (by decide +kernel)
private theorem p29723 : Nat.Prime 29723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p45297853 : Nat.Prime 45297853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (127, 1), (29723, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p29723 .nil)))) (by decide +kernel)
private theorem p5888720891 : Nat.Prime 5888720891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (45297853, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p45297853 .nil)))) (by decide +kernel)
private theorem row19183 : Covered 19183 19184 :=
  one (certified_pair (j:=19183) (d:=249) p5888720393 p5888720891 (by decide +kernel))
private theorem p20719 : Nat.Prime 20719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1151, 1)]) (.cons p2 (.cons p3 (.cons p1151 .nil))) (by decide +kernel)
private theorem p35531 : Nat.Prime 35531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p5889334313 : Nat.Prime 5889334313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (20719, 1), (35531, 1)]) (.cons p2 (.cons p20719 (.cons p35531 .nil))) (by decide +kernel)
private theorem p30996499 : Nat.Prime 30996499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (401, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p401 (.cons p991 .nil))))) (by decide +kernel)
private theorem p5889334811 : Nat.Prime 5889334811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (30996499, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p30996499 .nil)))) (by decide +kernel)
private theorem row19184 : Covered 19184 19185 :=
  one (certified_pair (j:=19184) (d:=249) p5889334313 p5889334811 (by decide +kernel))
private theorem p21611 : Nat.Prime 21611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2161, 1)]) (.cons p2 (.cons p5 (.cons p2161 .nil))) (by decide +kernel)
private theorem p57744593 : Nat.Prime 57744593 :=
  certified_prime (a:=3) (f:=[(2, 4), (167, 1), (21611, 1)]) (.cons p2 (.cons p167 (.cons p21611 .nil))) (by decide +kernel)
private theorem p5889948487 : Nat.Prime 5889948487 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (57744593, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p57744593 .nil)))) (by decide +kernel)
private theorem p452377 : Nat.Prime 452377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (61, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p103 .nil)))) (by decide +kernel)
private theorem p5889948541 : Nat.Prime 5889948541 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (31, 1), (452377, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p452377 .nil)))))) (by decide +kernel)
private theorem row19185 : Covered 19185 19186 :=
  one (certified_pair (j:=19185) (d:=27) p5889948487 p5889948541 (by decide +kernel))
private theorem p284129 : Nat.Prime 284129 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (683, 1)]) (.cons p2 (.cons p13 (.cons p683 .nil))) (by decide +kernel)
private theorem p5890562429 : Nat.Prime 5890562429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (71, 1), (73, 1), (284129, 1)]) (.cons p2 (.cons p71 (.cons p73 (.cons p284129 .nil)))) (by decide +kernel)
private theorem p29327 : Nat.Prime 29327 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5890562567 : Nat.Prime 5890562567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (14347, 1), (29327, 1)]) (.cons p2 (.cons p7 (.cons p14347 (.cons p29327 .nil)))) (by decide +kernel)
private theorem row19186 : Covered 19186 19187 :=
  one (certified_pair (j:=19186) (d:=69) p5890562429 p5890562567 (by decide +kernel))
private theorem p2599813 : Nat.Prime 2599813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (257, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p281 .nil)))) (by decide +kernel)
private theorem p5891176259 : Nat.Prime 5891176259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (103, 1), (2599813, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p2599813 .nil)))) (by decide +kernel)
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p92049637 : Nat.Prime 92049637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (37, 1), (4231, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p4231 .nil))))) (by decide +kernel)
private theorem p5891176769 : Nat.Prime 5891176769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (92049637, 1)]) (.cons p2 (.cons p92049637 .nil)) (by decide +kernel)
private theorem row19187 : Covered 19187 19188 :=
  one (certified_pair (j:=19187) (d:=255) p5891176259 p5891176769 (by decide +kernel))
private theorem p21613 : Nat.Prime 21613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1801, 1)]) (.cons p2 (.cons p3 (.cons p1801 .nil))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p22717 : Nat.Prime 22717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (631, 1)]) (.cons p2 (.cons p3 (.cons p631 .nil))) (by decide +kernel)
private theorem p5891790253 : Nat.Prime 5891790253 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (21613, 1), (22717, 1)]) (.cons p2 (.cons p3 (.cons p21613 (.cons p22717 .nil)))) (by decide +kernel)
private theorem p5891790871 : Nat.Prime 5891790871 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 2), (31, 1), (71, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p71 (.cons p607 .nil))))))) (by decide +kernel)
private theorem row19188 : Covered 19188 19189 :=
  one (certified_pair (j:=19188) (d:=309) p5891790253 p5891790871 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p324901 : Nat.Prime 324901 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 2), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5892404537 : Nat.Prime 5892404537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (2267, 1), (324901, 1)]) (.cons p2 (.cons p2267 (.cons p324901 .nil))) (by decide +kernel)
private theorem p232607 : Nat.Prime 232607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (97, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1395643 : Nat.Prime 1395643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (232607, 1)]) (.cons p2 (.cons p3 (.cons p232607 .nil))) (by decide +kernel)
private theorem p5892404747 : Nat.Prime 5892404747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2111, 1), (1395643, 1)]) (.cons p2 (.cons p2111 (.cons p1395643 .nil))) (by decide +kernel)
private theorem row19189 : Covered 19189 19190 :=
  one (certified_pair (j:=19189) (d:=105) p5892404537 p5892404747 (by decide +kernel))
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7963 : Nat.Prime 7963 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p5893018151 : Nat.Prime 5893018151 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (19, 2), (41, 1), (7963, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p41 (.cons p7963 .nil))))) (by decide +kernel)
private theorem p123007 : Nat.Prime 123007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p83 .nil))))) (by decide +kernel)
private theorem p5893019357 : Nat.Prime 5893019357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (59, 1), (123007, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p59 (.cons p123007 .nil))))) (by decide +kernel)
private theorem row19190 : Covered 19190 19191 :=
  one (certified_pair (j:=19190) (d:=603) p5893018151 p5893019357 (by decide +kernel))
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5893632637 : Nat.Prime 5893632637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (359, 1), (577, 1), (2371, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p577 (.cons p2371 .nil))))) (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p5893633159 : Nat.Prime 5893633159 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (277, 1), (7561, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p277 (.cons p7561 .nil)))))) (by decide +kernel)
private theorem row19191 : Covered 19191 19192 :=
  one (certified_pair (j:=19191) (d:=261) p5893632637 p5893633159 (by decide +kernel))
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p16657 : Nat.Prime 16657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p5894246021 : Nat.Prime 5894246021 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (1361, 1), (16657, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1361 (.cons p16657 .nil))))) (by decide +kernel)
private theorem p1111283 : Nat.Prime 1111283 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1), (937, 1)]) (.cons p2 (.cons p593 (.cons p937 .nil))) (by decide +kernel)
private theorem p2222567 : Nat.Prime 2222567 :=
  certified_prime (a:=5) (f:=[(2, 1), (1111283, 1)]) (.cons p2 (.cons p1111283 .nil)) (by decide +kernel)
private theorem p13335403 : Nat.Prime 13335403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2222567, 1)]) (.cons p2 (.cons p3 (.cons p2222567 .nil))) (by decide +kernel)
private theorem p5894248127 : Nat.Prime 5894248127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (13335403, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p13335403 .nil)))) (by decide +kernel)
private theorem row19192 : Covered 19192 19193 :=
  one (certified_pair (j:=19192) (d:=1053) p5894246021 p5894248127 (by decide +kernel))
private theorem p11742751 : Nat.Prime 11742751 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 3), (17, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p307 .nil))))) (by decide +kernel)
private theorem p5894861003 : Nat.Prime 5894861003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (251, 1), (11742751, 1)]) (.cons p2 (.cons p251 (.cons p11742751 .nil))) (by decide +kernel)
private theorem p21053077 : Nat.Prime 21053077 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (349, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p349 (.cons p457 .nil))))) (by decide +kernel)
private theorem p5894861561 : Nat.Prime 5894861561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (21053077, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p21053077 .nil)))) (by decide +kernel)
private theorem row19193 : Covered 19193 19194 :=
  one (certified_pair (j:=19193) (d:=279) p5894861003 p5894861561 (by decide +kernel))
private theorem p5895475153 : Nat.Prime 5895475153 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (17, 2), (109, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p109 (.cons p557 .nil)))))) (by decide +kernel)
private theorem p5895475891 : Nat.Prime 5895475891 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (83, 1), (103, 1), (127, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p103 (.cons p127 (.cons p181 .nil))))))) (by decide +kernel)
private theorem row19194 : Covered 19194 19195 :=
  one (certified_pair (j:=19194) (d:=369) p5895475153 p5895475891 (by decide +kernel))
private theorem p22504159 : Nat.Prime 22504159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (251, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p251 (.cons p293 .nil))))) (by decide +kernel)
private theorem p5896089659 : Nat.Prime 5896089659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (131, 1), (22504159, 1)]) (.cons p2 (.cons p131 (.cons p22504159 .nil))) (by decide +kernel)
private theorem p158633 : Nat.Prime 158633 :=
  certified_prime (a:=3) (f:=[(2, 3), (79, 1), (251, 1)]) (.cons p2 (.cons p79 (.cons p251 .nil))) (by decide +kernel)
private theorem p317267 : Nat.Prime 317267 :=
  certified_prime (a:=2) (f:=[(2, 1), (158633, 1)]) (.cons p2 (.cons p158633 .nil)) (by decide +kernel)
private theorem p5896089929 : Nat.Prime 5896089929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (101, 1), (317267, 1)]) (.cons p2 (.cons p23 (.cons p101 (.cons p317267 .nil)))) (by decide +kernel)
private theorem row19195 : Covered 19195 19196 :=
  one (certified_pair (j:=19195) (d:=135) p5896089659 p5896089929 (by decide +kernel))
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p46067999 : Nat.Prime 46067999 :=
  certified_prime (a:=17) (f:=[(2, 1), (3079, 1), (7481, 1)]) (.cons p2 (.cons p3079 (.cons p7481 .nil))) (by decide +kernel)
private theorem p5896703873 : Nat.Prime 5896703873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (46067999, 1)]) (.cons p2 (.cons p46067999 .nil)) (by decide +kernel)
private theorem p29629 : Nat.Prime 29629 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (823, 1)]) (.cons p2 (.cons p3 (.cons p823 .nil))) (by decide +kernel)
private theorem p5896704323 : Nat.Prime 5896704323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (151, 1), (659, 1), (29629, 1)]) (.cons p2 (.cons p151 (.cons p659 (.cons p29629 .nil)))) (by decide +kernel)
private theorem row19196 : Covered 19196 19197 :=
  one (certified_pair (j:=19196) (d:=225) p5896703873 p5896704323 (by decide +kernel))
private theorem p109209599 : Nat.Prime 109209599 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (67, 1), (191, 1), (251, 1)]) (.cons p2 (.cons p17 (.cons p67 (.cons p191 (.cons p251 .nil))))) (by decide +kernel)
private theorem p5897318347 : Nat.Prime 5897318347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (109209599, 1)]) (.cons p2 (.cons p3 (.cons p109209599 .nil))) (by decide +kernel)
private theorem p49144321 : Nat.Prime 49144321 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 5), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5897318521 : Nat.Prime 5897318521 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (49144321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p49144321 .nil)))) (by decide +kernel)
private theorem row19197 : Covered 19197 19198 :=
  one (certified_pair (j:=19197) (d:=87) p5897318347 p5897318521 (by decide +kernel))
private theorem p4243117 : Nat.Prime 4243117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (347, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p5897932631 : Nat.Prime 5897932631 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (139, 1), (4243117, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p4243117 .nil)))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p65393 : Nat.Prime 65393 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (67, 1)]) (.cons p2 (.cons p61 (.cons p67 .nil))) (by decide +kernel)
private theorem p784717 : Nat.Prime 784717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (65393, 1)]) (.cons p2 (.cons p3 (.cons p65393 .nil))) (by decide +kernel)
private theorem p5897932973 : Nat.Prime 5897932973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1879, 1), (784717, 1)]) (.cons p2 (.cons p1879 (.cons p784717 .nil))) (by decide +kernel)
private theorem row19198 : Covered 19198 19199 :=
  one (certified_pair (j:=19198) (d:=171) p5897932631 p5897932973 (by decide +kernel))
private theorem p9239 : Nat.Prime 9239 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p31 (.cons p149 .nil))) (by decide +kernel)
private theorem p294927359 : Nat.Prime 294927359 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (1451, 1), (9239, 1)]) (.cons p2 (.cons p11 (.cons p1451 (.cons p9239 .nil)))) (by decide +kernel)
private theorem p5898547181 : Nat.Prime 5898547181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (294927359, 1)]) (.cons p2 (.cons p5 (.cons p294927359 .nil))) (by decide +kernel)
private theorem p122953 : Nat.Prime 122953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p109 .nil)))) (by decide +kernel)
private theorem p5898547223 : Nat.Prime 5898547223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 2), (83, 1), (122953, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p122953 .nil)))) (by decide +kernel)
private theorem row19199 : Covered 19199 19200 :=
  one (certified_pair (j:=19199) (d:=21) p5898547181 p5898547223 (by decide +kernel))
private theorem p2635907 : Nat.Prime 2635907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (13, 1), (2069, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2069 .nil)))) (by decide +kernel)
private theorem p5899159867 : Nat.Prime 5899159867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (373, 1), (2635907, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p2635907 .nil)))) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p252101 : Nat.Prime 252101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (2521, 1)]) (.cons p2 (.cons p5 (.cons p2521 .nil))) (by decide +kernel)
private theorem p5899163401 : Nat.Prime 5899163401 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 2), (5, 2), (13, 1), (252101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p252101 .nil))))) (by decide +kernel)
private theorem row19200 : Covered 19200 19201 :=
  one (certified_pair (j:=19200) (d:=1767) p5899159867 p5899163401 (by decide +kernel))
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p24113 : Nat.Prime 24113 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p184367999 : Nat.Prime 184367999 :=
  certified_prime (a:=7) (f:=[(2, 1), (3823, 1), (24113, 1)]) (.cons p2 (.cons p3823 (.cons p24113 .nil))) (by decide +kernel)
private theorem p5899775969 : Nat.Prime 5899775969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (184367999, 1)]) (.cons p2 (.cons p184367999 .nil)) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p11839 : Nat.Prime 11839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p1973 .nil))) (by decide +kernel)
private theorem p5899776227 : Nat.Prime 5899776227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (101, 1), (2467, 1), (11839, 1)]) (.cons p2 (.cons p101 (.cons p2467 (.cons p11839 .nil)))) (by decide +kernel)
private theorem row19201 : Covered 19201 19202 :=
  one (certified_pair (j:=19201) (d:=129) p5899775969 p5899776227 (by decide +kernel))
private theorem p33941 : Nat.Prime 33941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1697, 1)]) (.cons p2 (.cons p5 (.cons p1697 .nil))) (by decide +kernel)
private theorem p67883 : Nat.Prime 67883 :=
  certified_prime (a:=2) (f:=[(2, 1), (33941, 1)]) (.cons p2 (.cons p33941 .nil)) (by decide +kernel)
private theorem p295019519 : Nat.Prime 295019519 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (53, 1), (67883, 1)]) (.cons p2 (.cons p41 (.cons p53 (.cons p67883 .nil)))) (by decide +kernel)
private theorem p5900390381 : Nat.Prime 5900390381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (295019519, 1)]) (.cons p2 (.cons p5 (.cons p295019519 .nil))) (by decide +kernel)
private theorem p10061 : Nat.Prime 10061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p20123 : Nat.Prime 20123 :=
  certified_prime (a:=2) (f:=[(2, 1), (10061, 1)]) (.cons p2 (.cons p10061 .nil)) (by decide +kernel)
private theorem p1126889 : Nat.Prime 1126889 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (20123, 1)]) (.cons p2 (.cons p7 (.cons p20123 .nil))) (by decide +kernel)
private theorem p2950195403 : Nat.Prime 2950195403 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (1126889, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p1126889 .nil))))) (by decide +kernel)
private theorem p5900390807 : Nat.Prime 5900390807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2950195403, 1)]) (.cons p2 (.cons p2950195403 .nil)) (by decide +kernel)
private theorem row19202 : Covered 19202 19203 :=
  one (certified_pair (j:=19202) (d:=213) p5900390381 p5900390807 (by decide +kernel))
private theorem p6703 : Nat.Prime 6703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p26813 : Nat.Prime 26813 :=
  certified_prime (a:=2) (f:=[(2, 2), (6703, 1)]) (.cons p2 (.cons p6703 .nil)) (by decide +kernel)
private theorem p5901005041 : Nat.Prime 5901005041 :=
  certified_prime_with_fuel (fuel:=33) (a:=51) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (131, 1), (26813, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 (.cons p26813 .nil)))))) (by decide +kernel)
private theorem p46649 : Nat.Prime 46649 :=
  certified_prime (a:=15) (f:=[(2, 3), (7, 3), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p5901005203 : Nat.Prime 5901005203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (727, 1), (46649, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p727 (.cons p46649 .nil))))) (by decide +kernel)
private theorem row19203 : Covered 19203 19204 :=
  one (certified_pair (j:=19203) (d:=81) p5901005041 p5901005203 (by decide +kernel))
private theorem p105386051 : Nat.Prime 105386051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1), (31, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p883 .nil)))))) (by decide +kernel)
private theorem p5901618857 : Nat.Prime 5901618857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (105386051, 1)]) (.cons p2 (.cons p7 (.cons p105386051 .nil))) (by decide +kernel)
private theorem p4657 : Nat.Prime 4657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p158407 : Nat.Prime 158407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1553 .nil)))) (by decide +kernel)
private theorem p633629 : Nat.Prime 633629 :=
  certified_prime (a:=2) (f:=[(2, 2), (158407, 1)]) (.cons p2 (.cons p158407 .nil)) (by decide +kernel)
private theorem p5901620507 : Nat.Prime 5901620507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4657, 1), (633629, 1)]) (.cons p2 (.cons p4657 (.cons p633629 .nil))) (by decide +kernel)
private theorem row19204 : Covered 19204 19205 :=
  one (certified_pair (j:=19204) (d:=825) p5901618857 p5901620507 (by decide +kernel))
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p590223421 : Nat.Prime 590223421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (1523, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1523 (.cons p2153 .nil))))) (by decide +kernel)
private theorem p5902234211 : Nat.Prime 5902234211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (590223421, 1)]) (.cons p2 (.cons p5 (.cons p590223421 .nil))) (by decide +kernel)
private theorem p112261 : Nat.Prime 112261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p5902234337 : Nat.Prime 5902234337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (31, 1), (53, 1), (112261, 1)]) (.cons p2 (.cons p31 (.cons p53 (.cons p112261 .nil)))) (by decide +kernel)
private theorem row19205 : Covered 19205 19206 :=
  one (certified_pair (j:=19205) (d:=63) p5902234211 p5902234337 (by decide +kernel))
private theorem p163968017 : Nat.Prime 163968017 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (173, 1), (1601, 1)]) (.cons p2 (.cons p37 (.cons p173 (.cons p1601 .nil)))) (by decide +kernel)
private theorem p983808103 : Nat.Prime 983808103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (163968017, 1)]) (.cons p2 (.cons p3 (.cons p163968017 .nil))) (by decide +kernel)
private theorem p5902848619 : Nat.Prime 5902848619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (983808103, 1)]) (.cons p2 (.cons p3 (.cons p983808103 .nil))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p28871 : Nat.Prime 28871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2887, 1)]) (.cons p2 (.cons p5 (.cons p2887 .nil))) (by decide +kernel)
private theorem p5902849177 : Nat.Prime 5902849177 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (1217, 1), (28871, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1217 (.cons p28871 .nil))))) (by decide +kernel)
private theorem row19206 : Covered 19206 19207 :=
  one (certified_pair (j:=19206) (d:=279) p5902848619 p5902849177 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5903463011 : Nat.Prime 5903463011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (29, 1), (919, 1), (1303, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 (.cons p919 (.cons p1303 .nil)))))) (by decide +kernel)
private theorem p8021011 : Nat.Prime 8021011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p1601 .nil))))) (by decide +kernel)
private theorem p5903464097 : Nat.Prime 5903464097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (23, 1), (8021011, 1)]) (.cons p2 (.cons p23 (.cons p8021011 .nil))) (by decide +kernel)
private theorem row19207 : Covered 19207 19208 :=
  one (certified_pair (j:=19207) (d:=543) p5903463011 p5903464097 (by decide +kernel))
private theorem p4093 : Nat.Prime 4093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p777671 : Nat.Prime 777671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (4093, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p4093 .nil)))) (by decide +kernel)
private theorem p5904078233 : Nat.Prime 5904078233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (73, 1), (777671, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p777671 .nil)))) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p13999 : Nat.Prime 13999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p2333 .nil))) (by decide +kernel)
private theorem p5904078251 : Nat.Prime 5904078251 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (241, 1), (13999, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p241 (.cons p13999 .nil))))) (by decide +kernel)
private theorem row19208 : Covered 19208 19209 :=
  one (certified_pair (j:=19208) (d:=9) p5904078233 p5904078251 (by decide +kernel))
private theorem p8297 : Nat.Prime 8297 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p61 .nil))) (by decide +kernel)
private theorem p5904692803 : Nat.Prime 5904692803 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (23, 1), (191, 1), (8297, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p191 (.cons p8297 .nil))))) (by decide +kernel)
private theorem p10867 : Nat.Prime 10867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p1811 .nil))) (by decide +kernel)
private theorem p5904693121 : Nat.Prime 5904693121 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 7), (3, 1), (5, 1), (283, 1), (10867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 (.cons p10867 .nil))))) (by decide +kernel)
private theorem row19209 : Covered 19209 19210 :=
  one (certified_pair (j:=19209) (d:=159) p5904692803 p5904693121 (by decide +kernel))
private theorem p17389 : Nat.Prime 17389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2086681 : Nat.Prime 2086681 :=
  certified_prime (a:=61) (f:=[(2, 3), (3, 1), (5, 1), (17389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17389 .nil)))) (by decide +kernel)
private theorem p5905307231 : Nat.Prime 5905307231 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (283, 1), (2086681, 1)]) (.cons p2 (.cons p5 (.cons p283 (.cons p2086681 .nil)))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p21767 : Nat.Prime 21767 :=
  certified_prime (a:=5) (f:=[(2, 1), (10883, 1)]) (.cons p2 (.cons p10883 .nil)) (by decide +kernel)
private theorem p783613 : Nat.Prime 783613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (21767, 1)]) (.cons p2 (.cons p3 (.cons p21767 .nil))) (by decide +kernel)
private theorem p9403357 : Nat.Prime 9403357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (783613, 1)]) (.cons p2 (.cons p3 (.cons p783613 .nil))) (by decide +kernel)
private theorem p5905308197 : Nat.Prime 5905308197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (157, 1), (9403357, 1)]) (.cons p2 (.cons p157 (.cons p9403357 .nil))) (by decide +kernel)
private theorem row19210 : Covered 19210 19211 :=
  one (certified_pair (j:=19210) (d:=483) p5905307231 p5905308197 (by decide +kernel))
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p41590999 : Nat.Prime 41590999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (541, 1), (4271, 1)]) (.cons p2 (.cons p3 (.cons p541 (.cons p4271 .nil)))) (by decide +kernel)
private theorem p5905921859 : Nat.Prime 5905921859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 1), (41590999, 1)]) (.cons p2 (.cons p71 (.cons p41590999 .nil))) (by decide +kernel)
private theorem p5905923137 : Nat.Prime 5905923137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (53, 1), (71, 1), (137, 1), (179, 1)]) (.cons p2 (.cons p53 (.cons p71 (.cons p137 (.cons p179 .nil))))) (by decide +kernel)
private theorem row19211 : Covered 19211 19212 :=
  one (certified_pair (j:=19211) (d:=639) p5905921859 p5905923137 (by decide +kernel))
private theorem p13469 : Nat.Prime 13469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1724033 : Nat.Prime 1724033 :=
  certified_prime (a:=3) (f:=[(2, 7), (13469, 1)]) (.cons p2 (.cons p13469 .nil)) (by decide +kernel)
private theorem p5906537059 : Nat.Prime 5906537059 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (571, 1), (1724033, 1)]) (.cons p2 (.cons p3 (.cons p571 (.cons p1724033 .nil)))) (by decide +kernel)
private theorem p20508811 : Nat.Prime 20508811 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (61, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 (.cons p1601 .nil)))))) (by decide +kernel)
private theorem p5906537569 : Nat.Prime 5906537569 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 5), (3, 2), (20508811, 1)]) (.cons p2 (.cons p3 (.cons p20508811 .nil))) (by decide +kernel)
private theorem row19212 : Covered 19212 19213 :=
  one (certified_pair (j:=19212) (d:=255) p5906537059 p5906537569 (by decide +kernel))
private theorem p13185607 : Nat.Prime 13185607 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 3), (43, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p149 .nil))))) (by decide +kernel)
private theorem p5907151937 : Nat.Prime 5907151937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (13185607, 1)]) (.cons p2 (.cons p7 (.cons p13185607 .nil))) (by decide +kernel)
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p96953 : Nat.Prime 96953 :=
  certified_prime (a:=3) (f:=[(2, 3), (12119, 1)]) (.cons p2 (.cons p12119 .nil)) (by decide +kernel)
private theorem p2953576193 : Nat.Prime 2953576193 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 1), (17, 1), (96953, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p96953 .nil)))) (by decide +kernel)
private theorem p5907152387 : Nat.Prime 5907152387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2953576193, 1)]) (.cons p2 (.cons p2953576193 .nil)) (by decide +kernel)
private theorem row19213 : Covered 19213 19214 :=
  one (certified_pair (j:=19213) (d:=225) p5907151937 p5907152387 (by decide +kernel))
private theorem p5907766901 : Nat.Prime 5907766901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (17, 2), (19, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p19 (.cons p29 (.cons p53 .nil))))))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p2707501 : Nat.Prime 2707501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 4), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5907767183 : Nat.Prime 5907767183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1091, 1), (2707501, 1)]) (.cons p2 (.cons p1091 (.cons p2707501 .nil))) (by decide +kernel)
private theorem row19214 : Covered 19214 19215 :=
  one (certified_pair (j:=19214) (d:=141) p5907766901 p5907767183 (by decide +kernel))
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p1641217 : Nat.Prime 1641217 :=
  certified_prime (a:=10) (f:=[(2, 8), (3, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p2137 .nil))) (by decide +kernel)
private theorem p9847303 : Nat.Prime 9847303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1641217, 1)]) (.cons p2 (.cons p3 (.cons p1641217 .nil))) (by decide +kernel)
private theorem p98473031 : Nat.Prime 98473031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (9847303, 1)]) (.cons p2 (.cons p5 (.cons p9847303 .nil))) (by decide +kernel)
private theorem p5908381861 : Nat.Prime 5908381861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (98473031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p98473031 .nil)))) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p46891921 : Nat.Prime 46891921 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (61, 1), (3203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p3203 .nil))))) (by decide +kernel)
private theorem p5908382047 : Nat.Prime 5908382047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (46891921, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p46891921 .nil)))) (by decide +kernel)
private theorem row19215 : Covered 19215 19216 :=
  one (certified_pair (j:=19215) (d:=93) p5908381861 p5908382047 (by decide +kernel))
private theorem p105517801 : Nat.Prime 105517801 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (5, 2), (31, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p61 .nil))))) (by decide +kernel)
private theorem p2954498429 : Nat.Prime 2954498429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (105517801, 1)]) (.cons p2 (.cons p7 (.cons p105517801 .nil))) (by decide +kernel)
private theorem p5908996859 : Nat.Prime 5908996859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2954498429, 1)]) (.cons p2 (.cons p2954498429 .nil)) (by decide +kernel)
private theorem p19211 : Nat.Prime 19211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p113 .nil)))) (by decide +kernel)
private theorem p8299153 : Nat.Prime 8299153 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 3), (19211, 1)]) (.cons p2 (.cons p3 (.cons p19211 .nil))) (by decide +kernel)
private theorem p5908996937 : Nat.Prime 5908996937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (89, 1), (8299153, 1)]) (.cons p2 (.cons p89 (.cons p8299153 .nil))) (by decide +kernel)
private theorem row19216 : Covered 19216 19217 :=
  one (certified_pair (j:=19216) (d:=39) p5908996859 p5908996937 (by decide +kernel))
private theorem p37549 : Nat.Prime 37549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p5909611817 : Nat.Prime 5909611817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (103, 1), (191, 1), (37549, 1)]) (.cons p2 (.cons p103 (.cons p191 (.cons p37549 .nil)))) (by decide +kernel)
private theorem p24623383 : Nat.Prime 24623383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (61, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p1373 .nil))))) (by decide +kernel)
private theorem p590961193 : Nat.Prime 590961193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (24623383, 1)]) (.cons p2 (.cons p3 (.cons p24623383 .nil))) (by decide +kernel)
private theorem p5909611931 : Nat.Prime 5909611931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (590961193, 1)]) (.cons p2 (.cons p5 (.cons p590961193 .nil))) (by decide +kernel)
private theorem row19217 : Covered 19217 19218 :=
  one (certified_pair (j:=19217) (d:=57) p5909611817 p5909611931 (by decide +kernel))
private theorem p83833 : Nat.Prime 83833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p499 .nil)))) (by decide +kernel)
private theorem p5910226501 : Nat.Prime 5910226501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (47, 1), (83833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p83833 .nil))))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p26053 : Nat.Prime 26053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p5910227263 : Nat.Prime 5910227263 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (4201, 1), (26053, 1)]) (.cons p2 (.cons p3 (.cons p4201 (.cons p26053 .nil)))) (by decide +kernel)
private theorem row19218 : Covered 19218 19219 :=
  one (certified_pair (j:=19218) (d:=381) p5910226501 p5910227263 (by decide +kernel))
private theorem p21803 : Nat.Prime 21803 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (991, 1)]) (.cons p2 (.cons p11 (.cons p991 .nil))) (by decide +kernel)
private theorem p43607 : Nat.Prime 43607 :=
  certified_prime (a:=5) (f:=[(2, 1), (21803, 1)]) (.cons p2 (.cons p21803 .nil)) (by decide +kernel)
private theorem p5910841637 : Nat.Prime 5910841637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (47, 1), (103, 1), (43607, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p103 (.cons p43607 .nil))))) (by decide +kernel)
private theorem p20441 : Nat.Prime 20441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p24097 : Nat.Prime 24097 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p144583 : Nat.Prime 144583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (24097, 1)]) (.cons p2 (.cons p3 (.cons p24097 .nil))) (by decide +kernel)
private theorem p5910842207 : Nat.Prime 5910842207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (20441, 1), (144583, 1)]) (.cons p2 (.cons p20441 (.cons p144583 .nil))) (by decide +kernel)
private theorem row19219 : Covered 19219 19220 :=
  one (certified_pair (j:=19219) (d:=285) p5910841637 p5910842207 (by decide +kernel))
private theorem p9179281 : Nat.Prime 9179281 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (11, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p422246927 : Nat.Prime 422246927 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (9179281, 1)]) (.cons p2 (.cons p23 (.cons p9179281 .nil))) (by decide +kernel)
private theorem p5911456979 : Nat.Prime 5911456979 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (422246927, 1)]) (.cons p2 (.cons p7 (.cons p422246927 .nil))) (by decide +kernel)
private theorem p369466063 : Nat.Prime 369466063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (149, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p149 (.cons p1373 .nil)))))) (by decide +kernel)
private theorem p5911457009 : Nat.Prime 5911457009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (369466063, 1)]) (.cons p2 (.cons p369466063 .nil)) (by decide +kernel)
private theorem row19220 : Covered 19220 19221 :=
  one (certified_pair (j:=19220) (d:=15) p5911456979 p5911457009 (by decide +kernel))
private theorem p18859 : Nat.Prime 18859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p449 .nil)))) (by decide +kernel)
private theorem p3168313 : Nat.Prime 3168313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (18859, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p18859 .nil)))) (by decide +kernel)
private theorem p5912072059 : Nat.Prime 5912072059 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (311, 1), (3168313, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p3168313 .nil)))) (by decide +kernel)
private theorem p82112113 : Nat.Prime 82112113 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (43, 1), (89, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p89 (.cons p149 .nil))))) (by decide +kernel)
private theorem p5912072137 : Nat.Prime 5912072137 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (82112113, 1)]) (.cons p2 (.cons p3 (.cons p82112113 .nil))) (by decide +kernel)
private theorem row19221 : Covered 19221 19222 :=
  one (certified_pair (j:=19221) (d:=39) p5912072059 p5912072137 (by decide +kernel))
private theorem p73908587 : Nat.Prime 73908587 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (277, 1), (1879, 1)]) (.cons p2 (.cons p71 (.cons p277 (.cons p1879 .nil)))) (by decide +kernel)
private theorem p5912686961 : Nat.Prime 5912686961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (73908587, 1)]) (.cons p2 (.cons p5 (.cons p73908587 .nil))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p24432593 : Nat.Prime 24432593 :=
  certified_prime (a:=3) (f:=[(2, 4), (673, 1), (2269, 1)]) (.cons p2 (.cons p673 (.cons p2269 .nil))) (by decide +kernel)
private theorem p5912687507 : Nat.Prime 5912687507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 2), (24432593, 1)]) (.cons p2 (.cons p11 (.cons p24432593 .nil))) (by decide +kernel)
private theorem row19222 : Covered 19222 19223 :=
  one (certified_pair (j:=19222) (d:=273) p5912686961 p5912687507 (by decide +kernel))
private theorem p1643497 : Nat.Prime 1643497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (47, 2)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p5913302207 : Nat.Prime 5913302207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (257, 1), (1643497, 1)]) (.cons p2 (.cons p7 (.cons p257 (.cons p1643497 .nil)))) (by decide +kernel)
private theorem p7309 : Nat.Prime 7309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5913302597 : Nat.Prime 5913302597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (223, 1), (907, 1), (7309, 1)]) (.cons p2 (.cons p223 (.cons p907 (.cons p7309 .nil)))) (by decide +kernel)
private theorem row19223 : Covered 19223 19224 :=
  one (certified_pair (j:=19223) (d:=195) p5913302207 p5913302597 (by decide +kernel))
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p70439 : Nat.Prime 70439 :=
  certified_prime (a:=13) (f:=[(2, 1), (41, 1), (859, 1)]) (.cons p2 (.cons p41 (.cons p859 .nil))) (by decide +kernel)
private theorem p5913917563 : Nat.Prime 5913917563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1999, 1), (70439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1999 (.cons p70439 .nil))))) (by decide +kernel)
private theorem p162649 : Nat.Prime 162649 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 4), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p5913917641 : Nat.Prime 5913917641 :=
  certified_prime_with_fuel (fuel:=33) (a:=34) (f:=[(2, 3), (3, 2), (5, 1), (101, 1), (162649, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p162649 .nil))))) (by decide +kernel)
private theorem row19224 : Covered 19224 19225 :=
  one (certified_pair (j:=19224) (d:=39) p5913917563 p5913917641 (by decide +kernel))
private theorem p247781 : Nat.Prime 247781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (953, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p953 .nil)))) (by decide +kernel)
private theorem p5914532471 : Nat.Prime 5914532471 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (31, 1), (247781, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p247781 .nil)))))) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p10340093 : Nat.Prime 10340093 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (131, 1), (2819, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p2819 .nil)))) (by decide +kernel)
private theorem p5914533197 : Nat.Prime 5914533197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (10340093, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p10340093 .nil)))) (by decide +kernel)
private theorem row19225 : Covered 19225 19226 :=
  one (certified_pair (j:=19225) (d:=363) p5914532471 p5914533197 (by decide +kernel))
private theorem p11093 : Nat.Prime 11093 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (59, 1)]) (.cons p2 (.cons p47 (.cons p59 .nil))) (by decide +kernel)
private theorem p1397719 : Nat.Prime 1397719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (11093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11093 .nil)))) (by decide +kernel)
private theorem p5590877 : Nat.Prime 5590877 :=
  certified_prime (a:=2) (f:=[(2, 2), (1397719, 1)]) (.cons p2 (.cons p1397719 .nil)) (by decide +kernel)
private theorem p5915147867 : Nat.Prime 5915147867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 2), (5590877, 1)]) (.cons p2 (.cons p23 (.cons p5590877 .nil))) (by decide +kernel)
private theorem p5915148329 : Nat.Prime 5915148329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (157, 1), (251, 1), (647, 1)]) (.cons p2 (.cons p29 (.cons p157 (.cons p251 (.cons p647 .nil))))) (by decide +kernel)
private theorem row19226 : Covered 19226 19227 :=
  one (certified_pair (j:=19226) (d:=231) p5915147867 p5915148329 (by decide +kernel))
private theorem p145679 : Nat.Prime 145679 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 2), (431, 1)]) (.cons p2 (.cons p13 (.cons p431 .nil))) (by decide +kernel)
private theorem p291359 : Nat.Prime 291359 :=
  certified_prime (a:=23) (f:=[(2, 1), (145679, 1)]) (.cons p2 (.cons p145679 .nil)) (by decide +kernel)
private theorem p582719 : Nat.Prime 582719 :=
  certified_prime (a:=7) (f:=[(2, 1), (291359, 1)]) (.cons p2 (.cons p291359 .nil)) (by decide +kernel)
private theorem p5915763289 : Nat.Prime 5915763289 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 3), (47, 1), (582719, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p582719 .nil)))) (by decide +kernel)
private theorem p144569 : Nat.Prime 144569 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (1063, 1)]) (.cons p2 (.cons p17 (.cons p1063 .nil))) (by decide +kernel)
private theorem p492980291 : Nat.Prime 492980291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (31, 1), (144569, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p144569 .nil))))) (by decide +kernel)
private theorem p985960583 : Nat.Prime 985960583 :=
  certified_prime (a:=5) (f:=[(2, 1), (492980291, 1)]) (.cons p2 (.cons p492980291 .nil)) (by decide +kernel)
private theorem p5915763499 : Nat.Prime 5915763499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (985960583, 1)]) (.cons p2 (.cons p3 (.cons p985960583 .nil))) (by decide +kernel)
private theorem row19227 : Covered 19227 19228 :=
  one (certified_pair (j:=19227) (d:=105) p5915763289 p5915763499 (by decide +kernel))
private theorem p113759 : Nat.Prime 113759 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (2473, 1)]) (.cons p2 (.cons p23 (.cons p2473 .nil))) (by decide +kernel)
private theorem p15016189 : Nat.Prime 15016189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (113759, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113759 .nil)))) (by decide +kernel)
private theorem p5916378467 : Nat.Prime 5916378467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (197, 1), (15016189, 1)]) (.cons p2 (.cons p197 (.cons p15016189 .nil))) (by decide +kernel)
private theorem p25463 : Nat.Prime 25463 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (439, 1)]) (.cons p2 (.cons p29 (.cons p439 .nil))) (by decide +kernel)
private theorem p5916378977 : Nat.Prime 5916378977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (53, 1), (137, 1), (25463, 1)]) (.cons p2 (.cons p53 (.cons p137 (.cons p25463 .nil)))) (by decide +kernel)
private theorem row19228 : Covered 19228 19229 :=
  one (certified_pair (j:=19228) (d:=255) p5916378467 p5916378977 (by decide +kernel))
private theorem p63419 : Nat.Prime 63419 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (857, 1)]) (.cons p2 (.cons p37 (.cons p857 .nil))) (by decide +kernel)
private theorem p9512851 : Nat.Prime 9512851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (63419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p63419 .nil)))) (by decide +kernel)
private theorem p5916993323 : Nat.Prime 5916993323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (311, 1), (9512851, 1)]) (.cons p2 (.cons p311 (.cons p9512851 .nil))) (by decide +kernel)
private theorem p11969 : Nat.Prime 11969 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (17, 1)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p5916994841 : Nat.Prime 5916994841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (727, 1), (11969, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p727 (.cons p11969 .nil))))) (by decide +kernel)
private theorem row19229 : Covered 19229 19230 :=
  one (certified_pair (j:=19229) (d:=759) p5916993323 p5916994841 (by decide +kernel))
private theorem p247993 : Nat.Prime 247993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (10333, 1)]) (.cons p2 (.cons p3 (.cons p10333 .nil))) (by decide +kernel)
private theorem p5917608967 : Nat.Prime 5917608967 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (97, 1), (247993, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p97 (.cons p247993 .nil))))) (by decide +kernel)
private theorem p17761 : Nat.Prime 17761 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5917609981 : Nat.Prime 5917609981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (617, 1), (17761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p617 (.cons p17761 .nil))))) (by decide +kernel)
private theorem row19230 : Covered 19230 19231 :=
  one (certified_pair (j:=19230) (d:=507) p5917608967 p5917609981 (by decide +kernel))
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p5918224397 : Nat.Prime 5918224397 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (7, 1), (47, 1), (977, 1), (4603, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p977 (.cons p4603 .nil))))) (by decide +kernel)
private theorem p7253 : Nat.Prime 7253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p623759 : Nat.Prime 623759 :=
  certified_prime (a:=11) (f:=[(2, 1), (43, 1), (7253, 1)]) (.cons p2 (.cons p43 (.cons p7253 .nil))) (by decide +kernel)
private theorem p1479556349 : Nat.Prime 1479556349 :=
  certified_prime (a:=2) (f:=[(2, 2), (593, 1), (623759, 1)]) (.cons p2 (.cons p593 (.cons p623759 .nil))) (by decide +kernel)
private theorem p2959112699 : Nat.Prime 2959112699 :=
  certified_prime (a:=2) (f:=[(2, 1), (1479556349, 1)]) (.cons p2 (.cons p1479556349 .nil)) (by decide +kernel)
private theorem p5918225399 : Nat.Prime 5918225399 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2959112699, 1)]) (.cons p2 (.cons p2959112699 .nil)) (by decide +kernel)
private theorem row19231 : Covered 19231 19232 :=
  one (certified_pair (j:=19231) (d:=501) p5918224397 p5918225399 (by decide +kernel))
private theorem p17205931 : Nat.Prime 17205931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (31, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p881 .nil)))))) (by decide +kernel)
private theorem p2959420133 : Nat.Prime 2959420133 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (17205931, 1)]) (.cons p2 (.cons p43 (.cons p17205931 .nil))) (by decide +kernel)
private theorem p5918840267 : Nat.Prime 5918840267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2959420133, 1)]) (.cons p2 (.cons p2959420133 .nil)) (by decide +kernel)
private theorem p8623 : Nat.Prime 8623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p448397 : Nat.Prime 448397 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (8623, 1)]) (.cons p2 (.cons p13 (.cons p8623 .nil))) (by decide +kernel)
private theorem p147971011 : Nat.Prime 147971011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (448397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p448397 .nil))))) (by decide +kernel)
private theorem p5918840441 : Nat.Prime 5918840441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (147971011, 1)]) (.cons p2 (.cons p5 (.cons p147971011 .nil))) (by decide +kernel)
private theorem row19232 : Covered 19232 19233 :=
  one (certified_pair (j:=19232) (d:=87) p5918840267 p5918840441 (by decide +kernel))
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p5919455221 : Nat.Prime 5919455221 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (3677, 1), (3833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3677 (.cons p3833 .nil)))))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p5919456463 : Nat.Prime 5919456463 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (727, 1), (947, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p727 (.cons p947 (.cons p1433 .nil))))) (by decide +kernel)
private theorem row19233 : Covered 19233 19234 :=
  one (certified_pair (j:=19233) (d:=621) p5919455221 p5919456463 (by decide +kernel))
private theorem p911341 : Nat.Prime 911341 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (61, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p83 .nil))))) (by decide +kernel)
private theorem p5920071137 : Nat.Prime 5920071137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (29, 1), (911341, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p911341 .nil)))) (by decide +kernel)
private theorem p5920071587 : Nat.Prime 5920071587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (239, 1), (257, 1), (337, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p239 (.cons p257 (.cons p337 .nil)))))) (by decide +kernel)
private theorem row19234 : Covered 19234 19235 :=
  one (certified_pair (j:=19234) (d:=225) p5920071137 p5920071587 (by decide +kernel))
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p8093 : Nat.Prime 8093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p16187 : Nat.Prime 16187 :=
  certified_prime (a:=2) (f:=[(2, 1), (8093, 1)]) (.cons p2 (.cons p8093 .nil)) (by decide +kernel)
private theorem p5920686617 : Nat.Prime 5920686617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (3517, 1), (16187, 1)]) (.cons p2 (.cons p13 (.cons p3517 (.cons p16187 .nil)))) (by decide +kernel)
private theorem p19098991 : Nat.Prime 19098991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (17, 1), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p5920687211 : Nat.Prime 5920687211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (19098991, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p19098991 .nil)))) (by decide +kernel)
private theorem row19235 : Covered 19235 19236 :=
  one (certified_pair (j:=19235) (d:=297) p5920686617 p5920687211 (by decide +kernel))
private theorem p246720937 : Nat.Prime 246720937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 2), (53, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p53 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p5921302489 : Nat.Prime 5921302489 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (246720937, 1)]) (.cons p2 (.cons p3 (.cons p246720937 .nil))) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p52783 : Nat.Prime 52783 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p463 .nil)))) (by decide +kernel)
private theorem p5921302507 : Nat.Prime 5921302507 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2671, 1), (52783, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2671 (.cons p52783 .nil))))) (by decide +kernel)
private theorem row19236 : Covered 19236 19237 :=
  one (certified_pair (j:=19236) (d:=9) p5921302489 p5921302507 (by decide +kernel))
private theorem p76039 : Nat.Prime 76039 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (19, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p50185741 : Nat.Prime 50185741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (76039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p76039 .nil))))) (by decide +kernel)
private theorem p5921917439 : Nat.Prime 5921917439 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (59, 1), (50185741, 1)]) (.cons p2 (.cons p59 (.cons p50185741 .nil))) (by decide +kernel)
private theorem p87087041 : Nat.Prime 87087041 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (43, 1), (6329, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p6329 .nil)))) (by decide +kernel)
private theorem p5921918789 : Nat.Prime 5921918789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (87087041, 1)]) (.cons p2 (.cons p17 (.cons p87087041 .nil))) (by decide +kernel)
private theorem row19237 : Covered 19237 19238 :=
  one (certified_pair (j:=19237) (d:=675) p5921917439 p5921918789 (by decide +kernel))
private theorem p2961266741 : Nat.Prime 2961266741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (89, 1), (307, 1), (5419, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p307 (.cons p5419 .nil))))) (by decide +kernel)
private theorem p5922533483 : Nat.Prime 5922533483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2961266741, 1)]) (.cons p2 (.cons p2961266741 .nil)) (by decide +kernel)
private theorem p6437537 : Nat.Prime 6437537 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (29, 1), (991, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p991 .nil)))) (by decide +kernel)
private theorem p5922534041 : Nat.Prime 5922534041 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (23, 1), (6437537, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p6437537 .nil)))) (by decide +kernel)
private theorem row19238 : Covered 19238 19239 :=
  one (certified_pair (j:=19238) (d:=279) p5922533483 p5922534041 (by decide +kernel))
private theorem p12829 : Nat.Prime 12829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p1069 .nil))) (by decide +kernel)
private theorem p65812771 : Nat.Prime 65812771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (19, 1), (12829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p12829 .nil))))) (by decide +kernel)
private theorem p5923149391 : Nat.Prime 5923149391 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (65812771, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p65812771 .nil)))) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p37968907 : Nat.Prime 37968907 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (73, 1), (3769, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 (.cons p3769 .nil))))) (by decide +kernel)
private theorem p5923149493 : Nat.Prime 5923149493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (37968907, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37968907 .nil)))) (by decide +kernel)
private theorem row19239 : Covered 19239 19240 :=
  one (certified_pair (j:=19239) (d:=51) p5923149391 p5923149493 (by decide +kernel))
private theorem p41183 : Nat.Prime 41183 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (349, 1)]) (.cons p2 (.cons p59 (.cons p349 .nil))) (by decide +kernel)
private theorem p2553347 : Nat.Prime 2553347 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (41183, 1)]) (.cons p2 (.cons p31 (.cons p41183 .nil))) (by decide +kernel)
private theorem p296188253 : Nat.Prime 296188253 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (2553347, 1)]) (.cons p2 (.cons p29 (.cons p2553347 .nil))) (by decide +kernel)
private theorem p5923765061 : Nat.Prime 5923765061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (296188253, 1)]) (.cons p2 (.cons p5 (.cons p296188253 .nil))) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p274223 : Nat.Prime 274223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (53, 1), (199, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p199 .nil)))) (by decide +kernel)
private theorem p5923765247 : Nat.Prime 5923765247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (1543, 1), (274223, 1)]) (.cons p2 (.cons p7 (.cons p1543 (.cons p274223 .nil)))) (by decide +kernel)
private theorem row19240 : Covered 19240 19241 :=
  one (certified_pair (j:=19240) (d:=93) p5923765061 p5923765247 (by decide +kernel))
private theorem p57487 : Nat.Prime 57487 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p67 .nil))))) (by decide +kernel)
private theorem p26214073 : Nat.Prime 26214073 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (57487, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p57487 .nil)))) (by decide +kernel)
private theorem p5924380499 : Nat.Prime 5924380499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (113, 1), (26214073, 1)]) (.cons p2 (.cons p113 (.cons p26214073 .nil))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p12342461 : Nat.Prime 12342461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (37, 1), (1283, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p1283 .nil))))) (by decide +kernel)
private theorem p370273831 : Nat.Prime 370273831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (12342461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12342461 .nil)))) (by decide +kernel)
private theorem p5924381297 : Nat.Prime 5924381297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (370273831, 1)]) (.cons p2 (.cons p370273831 .nil)) (by decide +kernel)
private theorem row19241 : Covered 19241 19242 :=
  one (certified_pair (j:=19241) (d:=399) p5924380499 p5924381297 (by decide +kernel))
private theorem p290441 : Nat.Prime 290441 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (53, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p137 .nil)))) (by decide +kernel)
private theorem p5924996401 : Nat.Prime 5924996401 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 4), (3, 1), (5, 2), (17, 1), (290441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p290441 .nil))))) (by decide +kernel)
private theorem p4177 : Nat.Prime 4177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p150373 : Nat.Prime 150373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (4177, 1)]) (.cons p2 (.cons p3 (.cons p4177 .nil))) (by decide +kernel)
private theorem p5924996947 : Nat.Prime 5924996947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (199, 1), (150373, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p199 (.cons p150373 .nil))))) (by decide +kernel)
private theorem row19242 : Covered 19242 19243 :=
  one (certified_pair (j:=19242) (d:=273) p5924996401 p5924996947 (by decide +kernel))
private theorem p13907 : Nat.Prime 13907 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (409, 1)]) (.cons p2 (.cons p17 (.cons p409 .nil))) (by decide +kernel)
private theorem p945677 : Nat.Prime 945677 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (13907, 1)]) (.cons p2 (.cons p17 (.cons p13907 .nil))) (by decide +kernel)
private theorem p5925612083 : Nat.Prime 5925612083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (241, 1), (945677, 1)]) (.cons p2 (.cons p13 (.cons p241 (.cons p945677 .nil)))) (by decide +kernel)
private theorem p75659 : Nat.Prime 75659 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (181, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p181 .nil)))) (by decide +kernel)
private theorem p5925612881 : Nat.Prime 5925612881 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (89, 1), (75659, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 (.cons p75659 .nil))))) (by decide +kernel)
private theorem row19243 : Covered 19243 19244 :=
  one (certified_pair (j:=19243) (d:=399) p5925612083 p5925612881 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p734171 : Nat.Prime 734171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (73417, 1)]) (.cons p2 (.cons p5 (.cons p73417 .nil))) (by decide +kernel)
private theorem p5926228313 : Nat.Prime 5926228313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1009, 1), (734171, 1)]) (.cons p2 (.cons p1009 (.cons p734171 .nil))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p738011 : Nat.Prime 738011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p811 .nil))))) (by decide +kernel)
private theorem p5926228331 : Nat.Prime 5926228331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (73, 1), (738011, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p73 (.cons p738011 .nil))))) (by decide +kernel)
private theorem row19244 : Covered 19244 19245 :=
  one (certified_pair (j:=19244) (d:=9) p5926228313 p5926228331 (by decide +kernel))
private theorem p9343 : Nat.Prime 9343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p105727 : Nat.Prime 105727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (67, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p263 .nil)))) (by decide +kernel)
private theorem p5926844167 : Nat.Prime 5926844167 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (9343, 1), (105727, 1)]) (.cons p2 (.cons p3 (.cons p9343 (.cons p105727 .nil)))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p8980067 : Nat.Prime 8980067 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (97, 1), (1129, 1)]) (.cons p2 (.cons p41 (.cons p97 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p5926844221 : Nat.Prime 5926844221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (8980067, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p8980067 .nil))))) (by decide +kernel)
private theorem row19245 : Covered 19245 19246 :=
  one (certified_pair (j:=19245) (d:=27) p5926844167 p5926844221 (by decide +kernel))
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p975553 : Nat.Prime 975553 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (5081, 1)]) (.cons p2 (.cons p3 (.cons p5081 .nil))) (by decide +kernel)
private theorem p5927460029 : Nat.Prime 5927460029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (31, 1), (975553, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p975553 .nil)))) (by decide +kernel)
private theorem p47533 : Nat.Prime 47533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p233 .nil)))) (by decide +kernel)
private theorem p62351 : Nat.Prime 62351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (29, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5927460167 : Nat.Prime 5927460167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (47533, 1), (62351, 1)]) (.cons p2 (.cons p47533 (.cons p62351 .nil))) (by decide +kernel)
private theorem row19246 : Covered 19246 19247 :=
  one (certified_pair (j:=19246) (d:=69) p5927460029 p5927460167 (by decide +kernel))
private theorem p111581 : Nat.Prime 111581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p797 .nil)))) (by decide +kernel)
private theorem p12943397 : Nat.Prime 12943397 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (111581, 1)]) (.cons p2 (.cons p29 (.cons p111581 .nil))) (by decide +kernel)
private theorem p5928075827 : Nat.Prime 5928075827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (229, 1), (12943397, 1)]) (.cons p2 (.cons p229 (.cons p12943397 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p197077 : Nat.Prime 197077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p74100953 : Nat.Prime 74100953 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (197077, 1)]) (.cons p2 (.cons p47 (.cons p197077 .nil))) (by decide +kernel)
private theorem p5928076241 : Nat.Prime 5928076241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (74100953, 1)]) (.cons p2 (.cons p5 (.cons p74100953 .nil))) (by decide +kernel)
private theorem row19247 : Covered 19247 19248 :=
  one (certified_pair (j:=19247) (d:=207) p5928075827 p5928076241 (by decide +kernel))
private theorem p85087 : Nat.Prime 85087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p163 .nil)))) (by decide +kernel)
private theorem p5928691987 : Nat.Prime 5928691987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (79, 1), (85087, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p85087 .nil))))) (by decide +kernel)
private theorem p18413 : Nat.Prime 18413 :=
  certified_prime (a:=2) (f:=[(2, 2), (4603, 1)]) (.cons p2 (.cons p4603 .nil)) (by decide +kernel)
private theorem p9501109 : Nat.Prime 9501109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (18413, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p18413 .nil)))) (by decide +kernel)
private theorem p5928692017 : Nat.Prime 5928692017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (9501109, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p9501109 .nil)))) (by decide +kernel)
private theorem row19248 : Covered 19248 19249 :=
  one (certified_pair (j:=19248) (d:=15) p5928691987 p5928692017 (by decide +kernel))
private theorem p740423 : Nat.Prime 740423 :=
  certified_prime (a:=5) (f:=[(2, 1), (239, 1), (1549, 1)]) (.cons p2 (.cons p239 (.cons p1549 .nil))) (by decide +kernel)
private theorem p19250999 : Nat.Prime 19250999 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (740423, 1)]) (.cons p2 (.cons p13 (.cons p740423 .nil))) (by decide +kernel)
private theorem p5929307693 : Nat.Prime 5929307693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (19250999, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19250999 .nil)))) (by decide +kernel)
private theorem p19126801 : Nat.Prime 19126801 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p5929308311 : Nat.Prime 5929308311 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (19126801, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p19126801 .nil)))) (by decide +kernel)
private theorem row19249 : Covered 19249 19250 :=
  one (certified_pair (j:=19249) (d:=309) p5929307693 p5929308311 (by decide +kernel))
private theorem p193283 : Nat.Prime 193283 :=
  certified_prime (a:=2) (f:=[(2, 1), (241, 1), (401, 1)]) (.cons p2 (.cons p241 (.cons p401 .nil))) (by decide +kernel)
private theorem p5929922441 : Nat.Prime 5929922441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (59, 1), (193283, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p59 (.cons p193283 .nil))))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p7949 : Nat.Prime 7949 :=
  certified_prime (a:=2) (f:=[(2, 2), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p1732883 : Nat.Prime 1732883 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (7949, 1)]) (.cons p2 (.cons p109 (.cons p7949 .nil))) (by decide +kernel)
private theorem p5929925627 : Nat.Prime 5929925627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (59, 1), (1732883, 1)]) (.cons p2 (.cons p29 (.cons p59 (.cons p1732883 .nil)))) (by decide +kernel)
private theorem row19250 : Covered 19250 19251 :=
  one (certified_pair (j:=19250) (d:=1593) p5929922441 p5929925627 (by decide +kernel))
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p6216499 : Nat.Prime 6216499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1), (11909, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p11909 .nil)))) (by decide +kernel)
private theorem p5930540047 : Nat.Prime 5930540047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (53, 1), (6216499, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p6216499 .nil)))) (by decide +kernel)
private theorem p27409 : Nat.Prime 27409 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p571 .nil))) (by decide +kernel)
private theorem p5930540149 : Nat.Prime 5930540149 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (19, 1), (73, 1), (27409, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p73 (.cons p27409 .nil)))))) (by decide +kernel)
private theorem row19251 : Covered 19251 19252 :=
  one (certified_pair (j:=19251) (d:=51) p5930540047 p5930540149 (by decide +kernel))
private theorem p5931155969 : Nat.Prime 5931155969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 9), (71, 1), (167, 1), (977, 1)]) (.cons p2 (.cons p71 (.cons p167 (.cons p977 .nil)))) (by decide +kernel)
private theorem p689509 : Nat.Prime 689509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p179 .nil)))) (by decide +kernel)
private theorem p5931156419 : Nat.Prime 5931156419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (23, 1), (689509, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p23 (.cons p689509 .nil))))) (by decide +kernel)
private theorem row19252 : Covered 19252 19253 :=
  one (certified_pair (j:=19252) (d:=225) p5931155969 p5931156419 (by decide +kernel))
private theorem p21023 : Nat.Prime 21023 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p23 (.cons p457 .nil))) (by decide +kernel)
private theorem p882967 : Nat.Prime 882967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (21023, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p21023 .nil)))) (by decide +kernel)
private theorem p5931772307 : Nat.Prime 5931772307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3359, 1), (882967, 1)]) (.cons p2 (.cons p3359 (.cons p882967 .nil))) (by decide +kernel)
private theorem p5931772337 : Nat.Prime 5931772337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (577, 1), (4831, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p577 (.cons p4831 .nil))))) (by decide +kernel)
private theorem row19253 : Covered 19253 19254 :=
  one (certified_pair (j:=19253) (d:=15) p5931772307 p5931772337 (by decide +kernel))
private theorem p125617 : Nat.Prime 125617 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (2617, 1)]) (.cons p2 (.cons p3 (.cons p2617 .nil))) (by decide +kernel)
private theorem p5932388443 : Nat.Prime 5932388443 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (463, 1), (125617, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p463 (.cons p125617 .nil))))) (by decide +kernel)
private theorem p5932388521 : Nat.Prime 5932388521 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (101, 1), (241, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p241 (.cons p677 .nil)))))) (by decide +kernel)
private theorem row19254 : Covered 19254 19255 :=
  one (certified_pair (j:=19254) (d:=39) p5932388443 p5932388521 (by decide +kernel))
private theorem p8429 : Nat.Prime 8429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p17597 : Nat.Prime 17597 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (83, 1)]) (.cons p2 (.cons p53 (.cons p83 .nil))) (by decide +kernel)
private theorem p5933004521 : Nat.Prime 5933004521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (8429, 1), (17597, 1)]) (.cons p2 (.cons p5 (.cons p8429 (.cons p17597 .nil)))) (by decide +kernel)
private theorem p7793 : Nat.Prime 7793 :=
  certified_prime (a:=3) (f:=[(2, 4), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p155861 : Nat.Prime 155861 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (7793, 1)]) (.cons p2 (.cons p5 (.cons p7793 .nil))) (by decide +kernel)
private theorem p5933004827 : Nat.Prime 5933004827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (2719, 1), (155861, 1)]) (.cons p2 (.cons p7 (.cons p2719 (.cons p155861 .nil)))) (by decide +kernel)
private theorem row19255 : Covered 19255 19256 :=
  one (certified_pair (j:=19255) (d:=153) p5933004521 p5933004827 (by decide +kernel))
private theorem p14419 : Nat.Prime 14419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p5933620367 : Nat.Prime 5933620367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (67, 1), (83, 1), (14419, 1)]) (.cons p2 (.cons p37 (.cons p67 (.cons p83 (.cons p14419 .nil))))) (by decide +kernel)
private theorem p62383 : Nat.Prime 62383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (37, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p281 .nil)))) (by decide +kernel)
private theorem p5933621429 : Nat.Prime 5933621429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (79, 1), (62383, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p79 (.cons p62383 .nil))))) (by decide +kernel)
private theorem row19256 : Covered 19256 19257 :=
  one (certified_pair (j:=19256) (d:=531) p5933620367 p5933621429 (by decide +kernel))
private theorem p117841 : Nat.Prime 117841 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p491 .nil)))) (by decide +kernel)
private theorem p5934237079 : Nat.Prime 5934237079 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (109, 1), (117841, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p109 (.cons p117841 .nil)))))) (by decide +kernel)
private theorem p310433 : Nat.Prime 310433 :=
  certified_prime (a:=3) (f:=[(2, 5), (89, 1), (109, 1)]) (.cons p2 (.cons p89 (.cons p109 .nil))) (by decide +kernel)
private theorem p5934237229 : Nat.Prime 5934237229 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 4), (59, 1), (310433, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p310433 .nil)))) (by decide +kernel)
private theorem row19257 : Covered 19257 19258 :=
  one (certified_pair (j:=19257) (d:=75) p5934237079 p5934237229 (by decide +kernel))
private theorem p9679 : Nat.Prime 9679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p1613 .nil))) (by decide +kernel)
private theorem p5934853073 : Nat.Prime 5934853073 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (2017, 1), (9679, 1)]) (.cons p2 (.cons p19 (.cons p2017 (.cons p9679 .nil)))) (by decide +kernel)
private theorem p4269679 : Nat.Prime 4269679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (277, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 (.cons p367 .nil))))) (by decide +kernel)
private theorem p5934853811 : Nat.Prime 5934853811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (139, 1), (4269679, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p4269679 .nil)))) (by decide +kernel)
private theorem row19258 : Covered 19258 19259 :=
  one (certified_pair (j:=19258) (d:=369) p5934853073 p5934853811 (by decide +kernel))
private theorem p3407273 : Nat.Prime 3407273 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 1), (31, 1), (1249, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p1249 .nil)))) (by decide +kernel)
private theorem p5935469567 : Nat.Prime 5935469567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (67, 1), (3407273, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p3407273 .nil)))) (by decide +kernel)
private theorem p8780281 : Nat.Prime 8780281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (3851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p3851 .nil))))) (by decide +kernel)
private theorem p5935469957 : Nat.Prime 5935469957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 2), (8780281, 1)]) (.cons p2 (.cons p13 (.cons p8780281 .nil))) (by decide +kernel)
private theorem row19259 : Covered 19259 19260 :=
  one (certified_pair (j:=19259) (d:=195) p5935469567 p5935469957 (by decide +kernel))
private theorem p251231 : Nat.Prime 251231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p97 .nil))))) (by decide +kernel)
private theorem p5936086069 : Nat.Prime 5936086069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (179, 1), (251231, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 (.cons p251231 .nil))))) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p190369 : Nat.Prime 190369 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 2), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p5936086159 : Nat.Prime 5936086159 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5197, 1), (190369, 1)]) (.cons p2 (.cons p3 (.cons p5197 (.cons p190369 .nil)))) (by decide +kernel)
private theorem row19260 : Covered 19260 19261 :=
  one (certified_pair (j:=19260) (d:=45) p5936086069 p5936086159 (by decide +kernel))
private theorem p17137 : Nat.Prime 17137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5936702363 : Nat.Prime 5936702363 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (23, 1), (443, 1), (17137, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p443 (.cons p17137 .nil))))) (by decide +kernel)
private theorem p62141 : Nat.Prime 62141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p239 .nil)))) (by decide +kernel)
private theorem p106012547 : Nat.Prime 106012547 :=
  certified_prime (a:=2) (f:=[(2, 1), (853, 1), (62141, 1)]) (.cons p2 (.cons p853 (.cons p62141 .nil))) (by decide +kernel)
private theorem p5936702633 : Nat.Prime 5936702633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (106012547, 1)]) (.cons p2 (.cons p7 (.cons p106012547 .nil))) (by decide +kernel)
private theorem row19261 : Covered 19261 19262 :=
  one (certified_pair (j:=19261) (d:=135) p5936702363 p5936702633 (by decide +kernel))
private theorem p21001 : Nat.Prime 21001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2968659359 : Nat.Prime 2968659359 :=
  certified_prime (a:=21) (f:=[(2, 1), (7, 1), (23, 1), (439, 1), (21001, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p439 (.cons p21001 .nil))))) (by decide +kernel)
private theorem p5937318719 : Nat.Prime 5937318719 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (2968659359, 1)]) (.cons p2 (.cons p2968659359 .nil)) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p31663 : Nat.Prime 31663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1759, 1)]) (.cons p2 (.cons p3 (.cons p1759 .nil))) (by decide +kernel)
private theorem p5937319109 : Nat.Prime 5937319109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (181, 1), (31663, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p181 (.cons p31663 .nil))))) (by decide +kernel)
private theorem row19262 : Covered 19262 19263 :=
  one (certified_pair (j:=19262) (d:=195) p5937318719 p5937319109 (by decide +kernel))
private theorem p4649 : Nat.Prime 4649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p5937935251 : Nat.Prime 5937935251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (13, 1), (131, 1), (4649, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p131 (.cons p4649 .nil)))))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p5937935473 : Nat.Prime 5937935473 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 3), (7, 1), (877, 1), (2239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p877 (.cons p2239 .nil))))) (by decide +kernel)
private theorem row19263 : Covered 19263 19264 :=
  one (certified_pair (j:=19263) (d:=111) p5937935251 p5937935473 (by decide +kernel))
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p133241 : Nat.Prime 133241 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (3331, 1)]) (.cons p2 (.cons p5 (.cons p3331 .nil))) (by decide +kernel)
private theorem p5938551371 : Nat.Prime 5938551371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (4457, 1), (133241, 1)]) (.cons p2 (.cons p5 (.cons p4457 (.cons p133241 .nil)))) (by decide +kernel)
private theorem p1606751 : Nat.Prime 1606751 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 3), (6427, 1)]) (.cons p2 (.cons p5 (.cons p6427 .nil))) (by decide +kernel)
private theorem p9640507 : Nat.Prime 9640507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1606751, 1)]) (.cons p2 (.cons p3 (.cons p1606751 .nil))) (by decide +kernel)
private theorem p5938552313 : Nat.Prime 5938552313 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (11, 1), (9640507, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p9640507 .nil)))) (by decide +kernel)
private theorem row19264 : Covered 19264 19265 :=
  one (certified_pair (j:=19264) (d:=471) p5938551371 p5938552313 (by decide +kernel))
private theorem p1399427 : Nat.Prime 1399427 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (5261, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p5261 .nil)))) (by decide +kernel)
private theorem p5939168189 : Nat.Prime 5939168189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1061, 1), (1399427, 1)]) (.cons p2 (.cons p1061 (.cons p1399427 .nil))) (by decide +kernel)
private theorem p174681427 : Nat.Prime 174681427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 2), (131, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p131 (.cons p769 .nil))))) (by decide +kernel)
private theorem p5939168519 : Nat.Prime 5939168519 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (174681427, 1)]) (.cons p2 (.cons p17 (.cons p174681427 .nil))) (by decide +kernel)
private theorem row19265 : Covered 19265 19266 :=
  one (certified_pair (j:=19265) (d:=165) p5939168189 p5939168519 (by decide +kernel))
private theorem p7043 : Nat.Prime 7043 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (503, 1)]) (.cons p2 (.cons p7 (.cons p503 .nil))) (by decide +kernel)
private theorem p17677931 : Nat.Prime 17677931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (251, 1), (7043, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p7043 .nil)))) (by decide +kernel)
private theorem p5939784817 : Nat.Prime 5939784817 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (17677931, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17677931 .nil)))) (by decide +kernel)
private theorem p2742283 : Nat.Prime 2742283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (43, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1181 .nil)))) (by decide +kernel)
private theorem p5939784979 : Nat.Prime 5939784979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 2), (2742283, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2742283 .nil)))) (by decide +kernel)
private theorem row19266 : Covered 19266 19267 :=
  one (certified_pair (j:=19266) (d:=81) p5939784817 p5939784979 (by decide +kernel))
private theorem p7369 : Nat.Prime 7369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p5940401447 : Nat.Prime 5940401447 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (71, 1), (811, 1), (7369, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p811 (.cons p7369 .nil))))) (by decide +kernel)
private theorem p1080073 : Nat.Prime 1080073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (2143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2143 .nil)))) (by decide +kernel)
private theorem p5940401501 : Nat.Prime 5940401501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 3), (11, 1), (1080073, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1080073 .nil)))) (by decide +kernel)
private theorem row19267 : Covered 19267 19268 :=
  one (certified_pair (j:=19267) (d:=27) p5940401447 p5940401501 (by decide +kernel))
private theorem p43963 : Nat.Prime 43963 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (17, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p431 .nil)))) (by decide +kernel)
private theorem p175853 : Nat.Prime 175853 :=
  certified_prime (a:=2) (f:=[(2, 2), (43963, 1)]) (.cons p2 (.cons p43963 .nil)) (by decide +kernel)
private theorem p36225719 : Nat.Prime 36225719 :=
  certified_prime (a:=17) (f:=[(2, 1), (103, 1), (175853, 1)]) (.cons p2 (.cons p103 (.cons p175853 .nil))) (by decide +kernel)
private theorem p5941017917 : Nat.Prime 5941017917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (36225719, 1)]) (.cons p2 (.cons p41 (.cons p36225719 .nil))) (by decide +kernel)
private theorem p33376507 : Nat.Prime 33376507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (433, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p433 (.cons p443 .nil))))) (by decide +kernel)
private theorem p5941018247 : Nat.Prime 5941018247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (89, 1), (33376507, 1)]) (.cons p2 (.cons p89 (.cons p33376507 .nil))) (by decide +kernel)
private theorem row19268 : Covered 19268 19269 :=
  one (certified_pair (j:=19268) (d:=165) p5941017917 p5941018247 (by decide +kernel))
private theorem p30649 : Nat.Prime 30649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1277, 1)]) (.cons p2 (.cons p3 (.cons p1277 .nil))) (by decide +kernel)
private theorem p306491 : Nat.Prime 306491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (30649, 1)]) (.cons p2 (.cons p5 (.cons p30649 .nil))) (by decide +kernel)
private theorem p5941634527 : Nat.Prime 5941634527 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (359, 1), (306491, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p306491 .nil)))) (by decide +kernel)
private theorem p5941634917 : Nat.Prime 5941634917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (229, 1), (499, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 (.cons p499 (.cons p619 .nil)))))) (by decide +kernel)
private theorem row19269 : Covered 19269 19270 :=
  one (certified_pair (j:=19269) (d:=195) p5941634527 p5941634917 (by decide +kernel))
private theorem p268637 : Nat.Prime 268637 :=
  certified_prime (a:=2) (f:=[(2, 2), (239, 1), (281, 1)]) (.cons p2 (.cons p239 (.cons p281 .nil))) (by decide +kernel)
private theorem p37609181 : Nat.Prime 37609181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (268637, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p268637 .nil)))) (by decide +kernel)
private theorem p5942250599 : Nat.Prime 5942250599 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (79, 1), (37609181, 1)]) (.cons p2 (.cons p79 (.cons p37609181 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5942252189 : Nat.Prime 5942252189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (191, 1), (2459, 1), (3163, 1)]) (.cons p2 (.cons p191 (.cons p2459 (.cons p3163 .nil)))) (by decide +kernel)
private theorem row19270 : Covered 19270 19271 :=
  one (certified_pair (j:=19270) (d:=795) p5942250599 p5942252189 (by decide +kernel))
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p5942868059 : Nat.Prime 5942868059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (53, 1), (1627, 1), (2027, 1)]) (.cons p2 (.cons p17 (.cons p53 (.cons p1627 (.cons p2027 .nil))))) (by decide +kernel)
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p266353 : Nat.Prime 266353 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (31, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p179 .nil)))) (by decide +kernel)
private theorem p5942868137 : Nat.Prime 5942868137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (2789, 1), (266353, 1)]) (.cons p2 (.cons p2789 (.cons p266353 .nil))) (by decide +kernel)
private theorem row19271 : Covered 19271 19272 :=
  one (certified_pair (j:=19271) (d:=39) p5942868059 p5942868137 (by decide +kernel))
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p3696197 : Nat.Prime 3696197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (101, 1), (1307, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p1307 .nil)))) (by decide +kernel)
private theorem p5943484777 : Nat.Prime 5943484777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (67, 1), (3696197, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p3696197 .nil)))) (by decide +kernel)
private theorem p449243 : Nat.Prime 449243 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (73, 1), (181, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p181 .nil)))) (by decide +kernel)
private theorem p5943484891 : Nat.Prime 5943484891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (7, 2), (449243, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p449243 .nil))))) (by decide +kernel)
private theorem row19272 : Covered 19272 19273 :=
  one (certified_pair (j:=19272) (d:=57) p5943484777 p5943484891 (by decide +kernel))
private theorem p5944101311 : Nat.Prime 5944101311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (67, 1), (331, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p331 (.cons p547 .nil)))))) (by decide +kernel)
private theorem p40357 : Nat.Prime 40357 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (19, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p59 .nil)))) (by decide +kernel)
private theorem p78211867 : Nat.Prime 78211867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (40357, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p40357 .nil))))) (by decide +kernel)
private theorem p5944101893 : Nat.Prime 5944101893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (78211867, 1)]) (.cons p2 (.cons p19 (.cons p78211867 .nil))) (by decide +kernel)
private theorem row19273 : Covered 19273 19274 :=
  one (certified_pair (j:=19273) (d:=291) p5944101311 p5944101893 (by decide +kernel))
private theorem p32308249 : Nat.Prime 32308249 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 2), (83, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p331 .nil))))) (by decide +kernel)
private theorem p5944717817 : Nat.Prime 5944717817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (32308249, 1)]) (.cons p2 (.cons p23 (.cons p32308249 .nil))) (by decide +kernel)
private theorem p6041381 : Nat.Prime 6041381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (6427, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p6427 .nil)))) (by decide +kernel)
private theorem p72496573 : Nat.Prime 72496573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (6041381, 1)]) (.cons p2 (.cons p3 (.cons p6041381 .nil))) (by decide +kernel)
private theorem p5944718987 : Nat.Prime 5944718987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (72496573, 1)]) (.cons p2 (.cons p41 (.cons p72496573 .nil))) (by decide +kernel)
private theorem row19274 : Covered 19274 19275 :=
  one (certified_pair (j:=19274) (d:=585) p5944717817 p5944718987 (by decide +kernel))
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p70777799 : Nat.Prime 70777799 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (157, 1), (2477, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p157 (.cons p2477 .nil))))) (by decide +kernel)
private theorem p5945335117 : Nat.Prime 5945335117 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (70777799, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p70777799 .nil)))) (by decide +kernel)
private theorem p5945335351 : Nat.Prime 5945335351 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (73, 1), (163, 1), (3331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p163 (.cons p3331 .nil)))))) (by decide +kernel)
private theorem row19275 : Covered 19275 19276 :=
  one (certified_pair (j:=19275) (d:=117) p5945335117 p5945335351 (by decide +kernel))
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p5945951849 : Nat.Prime 5945951849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (139, 1), (1117, 1), (4787, 1)]) (.cons p2 (.cons p139 (.cons p1117 (.cons p4787 .nil)))) (by decide +kernel)
private theorem p407257 : Nat.Prime 407257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (71, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p239 .nil)))) (by decide +kernel)
private theorem p40725701 : Nat.Prime 40725701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (407257, 1)]) (.cons p2 (.cons p5 (.cons p407257 .nil))) (by decide +kernel)
private theorem p5945952347 : Nat.Prime 5945952347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (73, 1), (40725701, 1)]) (.cons p2 (.cons p73 (.cons p40725701 .nil))) (by decide +kernel)
private theorem row19276 : Covered 19276 19277 :=
  one (certified_pair (j:=19276) (d:=249) p5945951849 p5945952347 (by decide +kernel))
private theorem p7573 : Nat.Prime 7573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p631 .nil))) (by decide +kernel)
private theorem p863323 : Nat.Prime 863323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (7573, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p7573 .nil)))) (by decide +kernel)
private theorem p1486642207 : Nat.Prime 1486642207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (863323, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p863323 .nil))))) (by decide +kernel)
private theorem p5946568829 : Nat.Prime 5946568829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1486642207, 1)]) (.cons p2 (.cons p1486642207 .nil)) (by decide +kernel)
private theorem p9127 : Nat.Prime 9127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p69146153 : Nat.Prime 69146153 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1), (9127, 1)]) (.cons p2 (.cons p947 (.cons p9127 .nil))) (by decide +kernel)
private theorem p5946569159 : Nat.Prime 5946569159 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (43, 1), (69146153, 1)]) (.cons p2 (.cons p43 (.cons p69146153 .nil))) (by decide +kernel)
private theorem row19277 : Covered 19277 19278 :=
  one (certified_pair (j:=19277) (d:=165) p5946568829 p5946569159 (by decide +kernel))
private theorem p106787 : Nat.Prime 106787 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (499, 1)]) (.cons p2 (.cons p107 (.cons p499 .nil))) (by decide +kernel)
private theorem p1495019 : Nat.Prime 1495019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (106787, 1)]) (.cons p2 (.cons p7 (.cons p106787 .nil))) (by decide +kernel)
private theorem p5947185583 : Nat.Prime 5947185583 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (17, 1), (1495019, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p1495019 .nil))))) (by decide +kernel)
private theorem p926353 : Nat.Prime 926353 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p919 .nil)))) (by decide +kernel)
private theorem p5947186261 : Nat.Prime 5947186261 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (107, 1), (926353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p926353 .nil))))) (by decide +kernel)
private theorem row19278 : Covered 19278 19279 :=
  one (certified_pair (j:=19278) (d:=339) p5947185583 p5947186261 (by decide +kernel))
private theorem p26297 : Nat.Prime 26297 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (173, 1)]) (.cons p2 (.cons p19 (.cons p173 .nil))) (by decide +kernel)
private theorem p5947802867 : Nat.Prime 5947802867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (26297, 1), (113089, 1)]) (.cons p2 (.cons p26297 (.cons p113089 .nil))) (by decide +kernel)
private theorem p727471 : Nat.Prime 727471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (59, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p137 .nil))))) (by decide +kernel)
private theorem p5947802897 : Nat.Prime 5947802897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (73, 1), (727471, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p727471 .nil)))) (by decide +kernel)
private theorem row19279 : Covered 19279 19280 :=
  one (certified_pair (j:=19279) (d:=15) p5947802867 p5947802897 (by decide +kernel))
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p18427 : Nat.Prime 18427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p83 .nil)))) (by decide +kernel)
private theorem p5948419871 : Nat.Prime 5948419871 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (1699, 1), (18427, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1699 (.cons p18427 .nil))))) (by decide +kernel)
private theorem p5948419877 : Nat.Prime 5948419877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 4), (787, 2)]) (.cons p2 (.cons p7 (.cons p787 .nil))) (by decide +kernel)
private theorem row19280 : Covered 19280 19281 :=
  one (certified_pair (j:=19280) (d:=3) p5948419871 p5948419877 (by decide +kernel))
private theorem p35617 : Nat.Prime 35617 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p5949036277 : Nat.Prime 5949036277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (449, 1), (35617, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p449 (.cons p35617 .nil))))) (by decide +kernel)
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3188123 : Nat.Prime 3188123 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (9901, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p9901 .nil)))) (by decide +kernel)
private theorem p5949037519 : Nat.Prime 5949037519 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (311, 1), (3188123, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p3188123 .nil)))) (by decide +kernel)
private theorem row19281 : Covered 19281 19282 :=
  one (certified_pair (j:=19281) (d:=621) p5949036277 p5949037519 (by decide +kernel))
private theorem p3276241 : Nat.Prime 3276241 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (17, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p5949653657 : Nat.Prime 5949653657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (227, 1), (3276241, 1)]) (.cons p2 (.cons p227 (.cons p3276241 .nil))) (by decide +kernel)
private theorem p23798617 : Nat.Prime 23798617 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (883, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p883 (.cons p1123 .nil)))) (by decide +kernel)
private theorem p5949654251 : Nat.Prime 5949654251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (23798617, 1)]) (.cons p2 (.cons p5 (.cons p23798617 .nil))) (by decide +kernel)
private theorem row19282 : Covered 19282 19283 :=
  one (certified_pair (j:=19282) (d:=297) p5949653657 p5949654251 (by decide +kernel))
private theorem p12967 : Nat.Prime 12967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p5950271027 : Nat.Prime 5950271027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (73, 1), (449, 1), (12967, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p449 (.cons p12967 .nil))))) (by decide +kernel)
private theorem p2928283 : Nat.Prime 2928283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (113, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p617 .nil))))) (by decide +kernel)
private theorem p5950271057 : Nat.Prime 5950271057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (127, 1), (2928283, 1)]) (.cons p2 (.cons p127 (.cons p2928283 .nil))) (by decide +kernel)
private theorem row19283 : Covered 19283 19284 :=
  one (certified_pair (j:=19283) (d:=15) p5950271027 p5950271057 (by decide +kernel))
private theorem p130057 : Nat.Prime 130057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (5419, 1)]) (.cons p2 (.cons p3 (.cons p5419 .nil))) (by decide +kernel)
private theorem p5950888093 : Nat.Prime 5950888093 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (31, 1), (41, 1), (130057, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p130057 .nil))))) (by decide +kernel)
private theorem p534671 : Nat.Prime 534671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (127, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p421 .nil)))) (by decide +kernel)
private theorem p5950888231 : Nat.Prime 5950888231 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (53, 1), (534671, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 (.cons p534671 .nil)))))) (by decide +kernel)
private theorem row19284 : Covered 19284 19285 :=
  one (certified_pair (j:=19284) (d:=69) p5950888093 p5950888231 (by decide +kernel))
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p392269 : Nat.Prime 392269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (97, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p337 .nil)))) (by decide +kernel)
private theorem p5951505269 : Nat.Prime 5951505269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3793, 1), (392269, 1)]) (.cons p2 (.cons p3793 (.cons p392269 .nil))) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p518153 : Nat.Prime 518153 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1), (271, 1)]) (.cons p2 (.cons p239 (.cons p271 .nil))) (by decide +kernel)
private theorem p5951505359 : Nat.Prime 5951505359 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5743, 1), (518153, 1)]) (.cons p2 (.cons p5743 (.cons p518153 .nil))) (by decide +kernel)
private theorem row19285 : Covered 19285 19286 :=
  one (certified_pair (j:=19285) (d:=45) p5951505269 p5951505359 (by decide +kernel))
private theorem p5952122177 : Nat.Prime 5952122177 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (7, 1), (11, 1), (13, 1), (53, 1), (1753, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p53 (.cons p1753 .nil)))))) (by decide +kernel)
private theorem p5952122819 : Nat.Prime 5952122819 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (19, 1), (67, 1), (167, 1), (13999, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p167 (.cons p13999 .nil))))) (by decide +kernel)
private theorem row19286 : Covered 19286 19287 :=
  one (certified_pair (j:=19286) (d:=321) p5952122177 p5952122819 (by decide +kernel))
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5952739651 : Nat.Prime 5952739651 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (13, 1), (97, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p97 (.cons p2861 .nil))))))) (by decide +kernel)
private theorem p50087 : Nat.Prime 50087 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (317, 1)]) (.cons p2 (.cons p79 (.cons p317 .nil))) (by decide +kernel)
private theorem p5952739777 : Nat.Prime 5952739777 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 6), (3, 1), (619, 1), (50087, 1)]) (.cons p2 (.cons p3 (.cons p619 (.cons p50087 .nil)))) (by decide +kernel)
private theorem row19287 : Covered 19287 19288 :=
  one (certified_pair (j:=19287) (d:=63) p5952739651 p5952739777 (by decide +kernel))
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p10159 : Nat.Prime 10159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p1693 .nil))) (by decide +kernel)
private theorem p5953356863 : Nat.Prime 5953356863 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (113, 1), (2593, 1), (10159, 1)]) (.cons p2 (.cons p113 (.cons p2593 (.cons p10159 .nil)))) (by decide +kernel)
private theorem p22171 : Nat.Prime 22171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p739 .nil)))) (by decide +kernel)
private theorem p42523979 : Nat.Prime 42523979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (137, 1), (22171, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p22171 .nil)))) (by decide +kernel)
private theorem p5953357061 : Nat.Prime 5953357061 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 2), (5, 1), (7, 1), (42523979, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p42523979 .nil)))) (by decide +kernel)
private theorem row19288 : Covered 19288 19289 :=
  one (certified_pair (j:=19288) (d:=99) p5953356863 p5953357061 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p201107 : Nat.Prime 201107 :=
  certified_prime (a:=2) (f:=[(2, 1), (193, 1), (521, 1)]) (.cons p2 (.cons p193 (.cons p521 .nil))) (by decide +kernel)
private theorem p5953973843 : Nat.Prime 5953973843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (113, 1), (131, 1), (201107, 1)]) (.cons p2 (.cons p113 (.cons p131 (.cons p201107 .nil)))) (by decide +kernel)
private theorem p15377 : Nat.Prime 15377 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 2)]) (.cons p2 (.cons p31 .nil)) (by decide +kernel)
private theorem p37212341 : Nat.Prime 37212341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (15377, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p15377 .nil)))) (by decide +kernel)
private theorem p74424683 : Nat.Prime 74424683 :=
  certified_prime (a:=2) (f:=[(2, 1), (37212341, 1)]) (.cons p2 (.cons p37212341 .nil)) (by decide +kernel)
private theorem p5953974641 : Nat.Prime 5953974641 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (74424683, 1)]) (.cons p2 (.cons p5 (.cons p74424683 .nil))) (by decide +kernel)
private theorem row19289 : Covered 19289 19290 :=
  one (certified_pair (j:=19289) (d:=399) p5953973843 p5953974641 (by decide +kernel))
private theorem p58378343 : Nat.Prime 58378343 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (41, 1), (61, 1), (1061, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p61 (.cons p1061 .nil))))) (by decide +kernel)
private theorem p5954590987 : Nat.Prime 5954590987 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (17, 1), (58378343, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p58378343 .nil)))) (by decide +kernel)
private theorem p5954592121 : Nat.Prime 5954592121 :=
  certified_prime_with_fuel (fuel:=33) (a:=41) (f:=[(2, 3), (3, 1), (5, 1), (163, 1), (293, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p293 (.cons p1039 .nil)))))) (by decide +kernel)
private theorem row19290 : Covered 19290 19291 :=
  one (certified_pair (j:=19290) (d:=567) p5954590987 p5954592121 (by decide +kernel))
private theorem p12791 : Nat.Prime 12791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1279, 1)]) (.cons p2 (.cons p5 (.cons p1279 .nil))) (by decide +kernel)
private theorem p5955208199 : Nat.Prime 5955208199 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (271, 1), (859, 1), (12791, 1)]) (.cons p2 (.cons p271 (.cons p859 (.cons p12791 .nil)))) (by decide +kernel)
private theorem p5955209597 : Nat.Prime 5955209597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (1933, 1), (5791, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1933 (.cons p5791 .nil))))) (by decide +kernel)
private theorem row19291 : Covered 19291 19292 :=
  one (certified_pair (j:=19291) (d:=699) p5955208199 p5955209597 (by decide +kernel))
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p372239113 : Nat.Prime 372239113 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (919, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p919 (.cons p2411 .nil))))) (by decide +kernel)
private theorem p5955825809 : Nat.Prime 5955825809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (372239113, 1)]) (.cons p2 (.cons p372239113 .nil)) (by decide +kernel)
private theorem p1425521 : Nat.Prime 1425521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (103, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p173 .nil)))) (by decide +kernel)
private theorem p5955826739 : Nat.Prime 5955826739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2089, 1), (1425521, 1)]) (.cons p2 (.cons p2089 (.cons p1425521 .nil))) (by decide +kernel)
private theorem row19292 : Covered 19292 19293 :=
  one (certified_pair (j:=19292) (d:=465) p5955825809 p5955826739 (by decide +kernel))
private theorem p9311 : Nat.Prime 9311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p558661 : Nat.Prime 558661 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (9311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9311 .nil)))) (by decide +kernel)
private theorem p5956443583 : Nat.Prime 5956443583 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1777, 1), (558661, 1)]) (.cons p2 (.cons p3 (.cons p1777 (.cons p558661 .nil)))) (by decide +kernel)
private theorem p14182009 : Nat.Prime 14182009 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (643, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p643 (.cons p919 .nil)))) (by decide +kernel)
private theorem p5956443781 : Nat.Prime 5956443781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (14182009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p14182009 .nil))))) (by decide +kernel)
private theorem row19293 : Covered 19293 19294 :=
  one (certified_pair (j:=19293) (d:=99) p5956443583 p5956443781 (by decide +kernel))
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p9547 : Nat.Prime 9547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2978530343 : Nat.Prime 2978530343 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (3319, 1), (9547, 1)]) (.cons p2 (.cons p47 (.cons p3319 (.cons p9547 .nil)))) (by decide +kernel)
private theorem p5957060687 : Nat.Prime 5957060687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2978530343, 1)]) (.cons p2 (.cons p2978530343 .nil)) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p12113 : Nat.Prime 12113 :=
  certified_prime (a:=3) (f:=[(2, 4), (757, 1)]) (.cons p2 (.cons p757 .nil)) (by decide +kernel)
private theorem p72679 : Nat.Prime 72679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (12113, 1)]) (.cons p2 (.cons p3 (.cons p12113 .nil))) (by decide +kernel)
private theorem p5957061557 : Nat.Prime 5957061557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (661, 1), (72679, 1)]) (.cons p2 (.cons p31 (.cons p661 (.cons p72679 .nil)))) (by decide +kernel)
private theorem row19294 : Covered 19294 19295 :=
  one (certified_pair (j:=19294) (d:=435) p5957060687 p5957061557 (by decide +kernel))
private theorem p481001 : Nat.Prime 481001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (13, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5957678387 : Nat.Prime 5957678387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (563, 1), (481001, 1)]) (.cons p2 (.cons p11 (.cons p563 (.cons p481001 .nil)))) (by decide +kernel)
private theorem p513593 : Nat.Prime 513593 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (1493, 1)]) (.cons p2 (.cons p43 (.cons p1493 .nil))) (by decide +kernel)
private theorem p5957678801 : Nat.Prime 5957678801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (29, 1), (513593, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p513593 .nil)))) (by decide +kernel)
private theorem row19295 : Covered 19295 19296 :=
  one (certified_pair (j:=19295) (d:=207) p5957678387 p5957678801 (by decide +kernel))
private theorem p92791 : Nat.Prime 92791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p993049283 : Nat.Prime 993049283 :=
  certified_prime (a:=2) (f:=[(2, 1), (5351, 1), (92791, 1)]) (.cons p2 (.cons p5351 (.cons p92791 .nil))) (by decide +kernel)
private theorem p5958295699 : Nat.Prime 5958295699 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (993049283, 1)]) (.cons p2 (.cons p3 (.cons p993049283 .nil))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p14503 : Nat.Prime 14503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p5958296497 : Nat.Prime 5958296497 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 4), (317, 1), (14503, 1)]) (.cons p2 (.cons p3 (.cons p317 (.cons p14503 .nil)))) (by decide +kernel)
private theorem row19296 : Covered 19296 19297 :=
  one (certified_pair (j:=19296) (d:=399) p5958295699 p5958296497 (by decide +kernel))
private theorem p7741 : Nat.Prime 7741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p8951 : Nat.Prime 8951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p5958913427 : Nat.Prime 5958913427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (7741, 1), (8951, 1)]) (.cons p2 (.cons p43 (.cons p7741 (.cons p8951 .nil)))) (by decide +kernel)
private theorem p6771493 : Nat.Prime 6771493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (13, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p5958913841 : Nat.Prime 5958913841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (6771493, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6771493 .nil)))) (by decide +kernel)
private theorem row19297 : Covered 19297 19298 :=
  one (certified_pair (j:=19297) (d:=207) p5958913427 p5958913841 (by decide +kernel))
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p18269 : Nat.Prime 18269 :=
  certified_prime (a:=2) (f:=[(2, 2), (4567, 1)]) (.cons p2 (.cons p4567 .nil)) (by decide +kernel)
private theorem p32621 : Nat.Prime 32621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p5959530491 : Nat.Prime 5959530491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (18269, 1), (32621, 1)]) (.cons p2 (.cons p5 (.cons p18269 (.cons p32621 .nil)))) (by decide +kernel)
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p705437 : Nat.Prime 705437 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (5689, 1)]) (.cons p2 (.cons p31 (.cons p5689 .nil))) (by decide +kernel)
private theorem p46558843 : Nat.Prime 46558843 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (705437, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p705437 .nil)))) (by decide +kernel)
private theorem p744941489 : Nat.Prime 744941489 :=
  certified_prime (a:=3) (f:=[(2, 4), (46558843, 1)]) (.cons p2 (.cons p46558843 .nil)) (by decide +kernel)
private theorem p5959531913 : Nat.Prime 5959531913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (744941489, 1)]) (.cons p2 (.cons p744941489 .nil)) (by decide +kernel)
private theorem row19298 : Covered 19298 19299 :=
  one (certified_pair (j:=19298) (d:=711) p5959530491 p5959531913 (by decide +kernel))
private theorem p2217317 : Nat.Prime 2217317 :=
  certified_prime (a:=2) (f:=[(2, 2), (467, 1), (1187, 1)]) (.cons p2 (.cons p467 (.cons p1187 .nil))) (by decide +kernel)
private theorem p17738537 : Nat.Prime 17738537 :=
  certified_prime (a:=3) (f:=[(2, 3), (2217317, 1)]) (.cons p2 (.cons p2217317 .nil)) (by decide +kernel)
private theorem p5960148433 : Nat.Prime 5960148433 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (17738537, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17738537 .nil)))) (by decide +kernel)
private theorem p11686567 : Nat.Prime 11686567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (83, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 (.cons p757 .nil))))) (by decide +kernel)
private theorem p5960149171 : Nat.Prime 5960149171 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (11686567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p11686567 .nil))))) (by decide +kernel)
private theorem row19299 : Covered 19299 19300 :=
  one (certified_pair (j:=19299) (d:=369) p5960148433 p5960149171 (by decide +kernel))
private theorem p879169 : Nat.Prime 879169 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (19, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p241 .nil)))) (by decide +kernel)
private theorem p596076583 : Nat.Prime 596076583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (113, 1), (879169, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p879169 .nil)))) (by decide +kernel)
private theorem p5960765831 : Nat.Prime 5960765831 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (596076583, 1)]) (.cons p2 (.cons p5 (.cons p596076583 .nil))) (by decide +kernel)
private theorem p20023 : Nat.Prime 20023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p71 .nil)))) (by decide +kernel)
private theorem p212884537 : Nat.Prime 212884537 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (443, 1), (20023, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p20023 .nil)))) (by decide +kernel)
private theorem p5960767037 : Nat.Prime 5960767037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (212884537, 1)]) (.cons p2 (.cons p7 (.cons p212884537 .nil))) (by decide +kernel)
private theorem row19300 : Covered 19300 19301 :=
  one (certified_pair (j:=19300) (d:=603) p5960765831 p5960767037 (by decide +kernel))
private theorem p14983 : Nat.Prime 14983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p227 .nil)))) (by decide +kernel)
private theorem p89899 : Nat.Prime 89899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (14983, 1)]) (.cons p2 (.cons p3 (.cons p14983 .nil))) (by decide +kernel)
private theorem p4854547 : Nat.Prime 4854547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (89899, 1)]) (.cons p2 (.cons p3 (.cons p89899 .nil))) (by decide +kernel)
private theorem p5961383717 : Nat.Prime 5961383717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (307, 1), (4854547, 1)]) (.cons p2 (.cons p307 (.cons p4854547 .nil))) (by decide +kernel)
private theorem p14683213 : Nat.Prime 14683213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (59, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p59 (.cons p223 .nil))))) (by decide +kernel)
private theorem p5961384479 : Nat.Prime 5961384479 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (14683213, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p14683213 .nil)))) (by decide +kernel)
private theorem row19301 : Covered 19301 19302 :=
  one (certified_pair (j:=19301) (d:=381) p5961383717 p5961384479 (by decide +kernel))
private theorem p9647251 : Nat.Prime 9647251 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 3), (19, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p677 .nil))))) (by decide +kernel)
private theorem p5962001119 : Nat.Prime 5962001119 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (9647251, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p9647251 .nil)))) (by decide +kernel)
private theorem p6737 : Nat.Prime 6737 :=
  certified_prime (a:=3) (f:=[(2, 4), (421, 1)]) (.cons p2 (.cons p421 .nil)) (by decide +kernel)
private theorem p5962002469 : Nat.Prime 5962002469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (2543, 1), (6737, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2543 (.cons p6737 .nil))))) (by decide +kernel)
private theorem row19302 : Covered 19302 19303 :=
  one (certified_pair (j:=19302) (d:=675) p5962001119 p5962002469 (by decide +kernel))
private theorem p5962619231 : Nat.Prime 5962619231 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (389, 1), (821, 1), (1867, 1)]) (.cons p2 (.cons p5 (.cons p389 (.cons p821 (.cons p1867 .nil))))) (by decide +kernel)
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p228593 : Nat.Prime 228593 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5962619813 : Nat.Prime 5962619813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (6521, 1), (228593, 1)]) (.cons p2 (.cons p6521 (.cons p228593 .nil))) (by decide +kernel)
private theorem row19303 : Covered 19303 19304 :=
  one (certified_pair (j:=19303) (d:=291) p5962619231 p5962619813 (by decide +kernel))
private theorem p298161841 : Nat.Prime 298161841 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (41, 1), (157, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p157 (.cons p193 .nil)))))) (by decide +kernel)
private theorem p2981618411 : Nat.Prime 2981618411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (298161841, 1)]) (.cons p2 (.cons p5 (.cons p298161841 .nil))) (by decide +kernel)
private theorem p5963236823 : Nat.Prime 5963236823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2981618411, 1)]) (.cons p2 (.cons p2981618411 .nil)) (by decide +kernel)
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p5963237741 : Nat.Prime 5963237741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (191, 1), (389, 1), (4013, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p389 (.cons p4013 .nil))))) (by decide +kernel)
private theorem row19304 : Covered 19304 19305 :=
  one (certified_pair (j:=19304) (d:=459) p5963236823 p5963237741 (by decide +kernel))
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p4969879 : Nat.Prime 4969879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (131, 1), (6323, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p6323 .nil)))) (by decide +kernel)
private theorem p5963854801 : Nat.Prime 5963854801 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 1), (5, 2), (4969879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4969879 .nil)))) (by decide +kernel)
private theorem p4751 : Nat.Prime 4751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p5615683 : Nat.Prime 5615683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (197, 1), (4751, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p4751 .nil)))) (by decide +kernel)
private theorem p5963855347 : Nat.Prime 5963855347 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (59, 1), (5615683, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p5615683 .nil)))) (by decide +kernel)
private theorem row19305 : Covered 19305 19306 :=
  one (certified_pair (j:=19305) (d:=273) p5963854801 p5963855347 (by decide +kernel))
private theorem p9791 : Nat.Prime 9791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p19583 : Nat.Prime 19583 :=
  certified_prime (a:=5) (f:=[(2, 1), (9791, 1)]) (.cons p2 (.cons p9791 .nil)) (by decide +kernel)
private theorem p152287 : Nat.Prime 152287 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p5964472643 : Nat.Prime 5964472643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19583, 1), (152287, 1)]) (.cons p2 (.cons p19583 (.cons p152287 .nil))) (by decide +kernel)
private theorem p292147 : Nat.Prime 292147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p73 .nil))))) (by decide +kernel)
private theorem p5964473153 : Nat.Prime 5964473153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (11, 1), (29, 1), (292147, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p292147 .nil)))) (by decide +kernel)
private theorem row19306 : Covered 19306 19307 :=
  one (certified_pair (j:=19306) (d:=255) p5964472643 p5964473153 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p229426553 : Nat.Prime 229426553 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (631, 1), (967, 1)]) (.cons p2 (.cons p47 (.cons p631 (.cons p967 .nil)))) (by decide +kernel)
private theorem p5965090379 : Nat.Prime 5965090379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (229426553, 1)]) (.cons p2 (.cons p13 (.cons p229426553 .nil))) (by decide +kernel)
private theorem p10501921 : Nat.Prime 10501921 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 3), (5, 1), (11, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p17 .nil)))))) (by decide +kernel)
private theorem p5965091129 : Nat.Prime 5965091129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (71, 1), (10501921, 1)]) (.cons p2 (.cons p71 (.cons p10501921 .nil))) (by decide +kernel)
private theorem row19307 : Covered 19307 19308 :=
  one (certified_pair (j:=19307) (d:=375) p5965090379 p5965091129 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2915791 : Nat.Prime 2915791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (83, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p1171 .nil))))) (by decide +kernel)
private theorem p5965708387 : Nat.Prime 5965708387 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (2915791, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p2915791 .nil))))) (by decide +kernel)
private theorem p4397 : Nat.Prime 4397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p5965708897 : Nat.Prime 5965708897 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 5), (3, 2), (7, 1), (673, 1), (4397, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p673 (.cons p4397 .nil))))) (by decide +kernel)
private theorem row19308 : Covered 19308 19309 :=
  one (certified_pair (j:=19308) (d:=255) p5965708387 p5965708897 (by decide +kernel))
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p152311 : Nat.Prime 152311 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (5077, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5077 .nil)))) (by decide +kernel)
private theorem p5966326493 : Nat.Prime 5966326493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (1399, 1), (152311, 1)]) (.cons p2 (.cons p7 (.cons p1399 (.cons p152311 .nil)))) (by decide +kernel)
private theorem p10259 : Nat.Prime 10259 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (223, 1)]) (.cons p2 (.cons p23 (.cons p223 .nil))) (by decide +kernel)
private theorem p5966326631 : Nat.Prime 5966326631 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (311, 1), (10259, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p311 (.cons p10259 .nil)))))) (by decide +kernel)
private theorem row19309 : Covered 19309 19310 :=
  one (certified_pair (j:=19309) (d:=69) p5966326493 p5966326631 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p372934021 : Nat.Prime 372934021 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (1609, 1), (3863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1609 (.cons p3863 .nil))))) (by decide +kernel)
private theorem p5966944337 : Nat.Prime 5966944337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (372934021, 1)]) (.cons p2 (.cons p372934021 .nil)) (by decide +kernel)
private theorem p5966944691 : Nat.Prime 5966944691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (47, 1), (151, 1), (12011, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p151 (.cons p12011 .nil)))))) (by decide +kernel)
private theorem row19310 : Covered 19310 19311 :=
  one (certified_pair (j:=19310) (d:=177) p5966944337 p5966944691 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p5967562243 : Nat.Prime 5967562243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (53, 1), (277, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p53 (.cons p277 (.cons p1831 .nil)))))) (by decide +kernel)
private theorem p5967562753 : Nat.Prime 5967562753 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 11), (3, 2), (569, 2)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem row19311 : Covered 19311 19312 :=
  one (certified_pair (j:=19311) (d:=255) p5967562243 p5967562753 (by decide +kernel))
private theorem p55609 : Nat.Prime 55609 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 .nil)))) (by decide +kernel)
private theorem p2984090159 : Nat.Prime 2984090159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (3833, 1), (55609, 1)]) (.cons p2 (.cons p7 (.cons p3833 (.cons p55609 .nil)))) (by decide +kernel)
private theorem p5968180319 : Nat.Prime 5968180319 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (2984090159, 1)]) (.cons p2 (.cons p2984090159 .nil)) (by decide +kernel)
private theorem p52153 : Nat.Prime 52153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p53 .nil)))) (by decide +kernel)
private theorem p5968180709 : Nat.Prime 5968180709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (67, 1), (52153, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p67 (.cons p52153 .nil))))) (by decide +kernel)
private theorem row19312 : Covered 19312 19313 :=
  one (certified_pair (j:=19312) (d:=195) p5968180319 p5968180709 (by decide +kernel))
private theorem p423019 : Nat.Prime 423019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (71, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p331 .nil)))) (by decide +kernel)
private theorem p5968798091 : Nat.Prime 5968798091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (83, 1), (423019, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p83 (.cons p423019 .nil))))) (by decide +kernel)
private theorem p1501207 : Nat.Prime 1501207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p1153 .nil))))) (by decide +kernel)
private theorem p5968799033 : Nat.Prime 5968799033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (71, 1), (1501207, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p1501207 .nil)))) (by decide +kernel)
private theorem row19313 : Covered 19313 19314 :=
  one (certified_pair (j:=19313) (d:=471) p5968798091 p5968799033 (by decide +kernel))
private theorem p354689 : Nat.Prime 354689 :=
  certified_prime (a:=3) (f:=[(2, 7), (17, 1), (163, 1)]) (.cons p2 (.cons p17 (.cons p163 .nil))) (by decide +kernel)
private theorem p5969415871 : Nat.Prime 5969415871 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (17, 1), (354689, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p354689 .nil)))))) (by decide +kernel)
private theorem p54581 : Nat.Prime 54581 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (2729, 1)]) (.cons p2 (.cons p5 (.cons p2729 .nil))) (by decide +kernel)
private theorem p2292403 : Nat.Prime 2292403 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (54581, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p54581 .nil)))) (by decide +kernel)
private theorem p5969417413 : Nat.Prime 5969417413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (31, 1), (2292403, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p2292403 .nil))))) (by decide +kernel)
private theorem row19314 : Covered 19314 19315 :=
  one (certified_pair (j:=19314) (d:=771) p5969415871 p5969417413 (by decide +kernel))
private theorem p8741 : Nat.Prime 8741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p48145429 : Nat.Prime 48145429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (17, 1), (8741, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p8741 .nil)))) (by decide +kernel)
private theorem p5970033197 : Nat.Prime 5970033197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (48145429, 1)]) (.cons p2 (.cons p31 (.cons p48145429 .nil))) (by decide +kernel)
private theorem p8677 : Nat.Prime 8677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p9829 : Nat.Prime 9829 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5970036311 : Nat.Prime 5970036311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (8677, 1), (9829, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p8677 (.cons p9829 .nil))))) (by decide +kernel)
private theorem row19315 : Covered 19315 19316 :=
  one (certified_pair (j:=19315) (d:=1557) p5970033197 p5970036311 (by decide +kernel))
private theorem p38977 : Nat.Prime 38977 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5970652769 : Nat.Prime 5970652769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (4787, 1), (38977, 1)]) (.cons p2 (.cons p4787 (.cons p38977 .nil))) (by decide +kernel)
private theorem p12413 : Nat.Prime 12413 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (107, 1)]) (.cons p2 (.cons p29 (.cons p107 .nil))) (by decide +kernel)
private theorem p229640501 : Nat.Prime 229640501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (37, 1), (12413, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p12413 .nil)))) (by decide +kernel)
private theorem p5970653027 : Nat.Prime 5970653027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (229640501, 1)]) (.cons p2 (.cons p13 (.cons p229640501 .nil))) (by decide +kernel)
private theorem row19316 : Covered 19316 19317 :=
  one (certified_pair (j:=19316) (d:=129) p5970652769 p5970653027 (by decide +kernel))
private theorem p5971270969 : Nat.Prime 5971270969 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 3), (13, 1), (61, 1), (71, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p71 (.cons p491 .nil)))))) (by decide +kernel)
private theorem p17497 : Nat.Prime 17497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 7)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5971271179 : Nat.Prime 5971271179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (2473, 1), (17497, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2473 (.cons p17497 .nil))))) (by decide +kernel)
private theorem row19317 : Covered 19317 19318 :=
  one (certified_pair (j:=19317) (d:=105) p5971270969 p5971271179 (by decide +kernel))
private theorem p1241557 : Nat.Prime 1241557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (157, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p659 .nil)))) (by decide +kernel)
private theorem p5971889171 : Nat.Prime 5971889171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (37, 1), (1241557, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p1241557 .nil))))) (by decide +kernel)
private theorem p5971889393 : Nat.Prime 5971889393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (37, 1), (73, 1), (1039, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 (.cons p73 (.cons p1039 .nil)))))) (by decide +kernel)
private theorem row19318 : Covered 19318 19319 :=
  one (certified_pair (j:=19318) (d:=111) p5971889171 p5971889393 (by decide +kernel))
private theorem p14627 : Nat.Prime 14627 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (103, 1)]) (.cons p2 (.cons p71 (.cons p103 .nil))) (by decide +kernel)
private theorem p643589 : Nat.Prime 643589 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (14627, 1)]) (.cons p2 (.cons p11 (.cons p14627 .nil))) (by decide +kernel)
private theorem p5148713 : Nat.Prime 5148713 :=
  certified_prime (a:=3) (f:=[(2, 3), (643589, 1)]) (.cons p2 (.cons p643589 .nil)) (by decide +kernel)
private theorem p5972507081 : Nat.Prime 5972507081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (5148713, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p5148713 .nil)))) (by decide +kernel)
private theorem p69447767 : Nat.Prime 69447767 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (137, 1), (2243, 1)]) (.cons p2 (.cons p113 (.cons p137 (.cons p2243 .nil)))) (by decide +kernel)
private theorem p5972507963 : Nat.Prime 5972507963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (69447767, 1)]) (.cons p2 (.cons p43 (.cons p69447767 .nil))) (by decide +kernel)
private theorem row19319 : Covered 19319 19320 :=
  one (certified_pair (j:=19319) (d:=441) p5972507081 p5972507963 (by decide +kernel))
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5973125269 : Nat.Prime 5973125269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (2377, 1), (19037, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2377 (.cons p19037 .nil))))) (by decide +kernel)
private theorem p10429 : Nat.Prime 10429 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5973126319 : Nat.Prime 5973126319 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (47, 1), (677, 1), (10429, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p677 (.cons p10429 .nil))))) (by decide +kernel)
private theorem row19320 : Covered 19320 19321 :=
  one (certified_pair (j:=19320) (d:=525) p5973125269 p5973126319 (by decide +kernel))
private theorem p5973744059 : Nat.Prime 5973744059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (149, 1), (659, 1), (1601, 1)]) (.cons p2 (.cons p19 (.cons p149 (.cons p659 (.cons p1601 .nil))))) (by decide +kernel)
private theorem p443419 : Nat.Prime 443419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (263, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p281 .nil)))) (by decide +kernel)
private theorem p1773677 : Nat.Prime 1773677 :=
  certified_prime (a:=2) (f:=[(2, 2), (443419, 1)]) (.cons p2 (.cons p443419 .nil)) (by decide +kernel)
private theorem p5973744137 : Nat.Prime 5973744137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (421, 1), (1773677, 1)]) (.cons p2 (.cons p421 (.cons p1773677 .nil))) (by decide +kernel)
private theorem row19321 : Covered 19321 19322 :=
  one (certified_pair (j:=19321) (d:=39) p5973744059 p5973744137 (by decide +kernel))
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p2214367 : Nat.Prime 2214367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (4793, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p4793 .nil))))) (by decide +kernel)
private theorem p5974362167 : Nat.Prime 5974362167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (71, 1), (2214367, 1)]) (.cons p2 (.cons p19 (.cons p71 (.cons p2214367 .nil)))) (by decide +kernel)
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p5974362701 : Nat.Prime 5974362701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (23, 1), (47, 1), (3251, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p47 (.cons p3251 .nil)))))) (by decide +kernel)
private theorem row19322 : Covered 19322 19323 :=
  one (certified_pair (j:=19322) (d:=267) p5974362167 p5974362701 (by decide +kernel))
private theorem p5974980541 : Nat.Prime 5974980541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (1361, 1), (3851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1361 (.cons p3851 .nil)))))) (by decide +kernel)
private theorem p2376683 : Nat.Prime 2376683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 2), (23, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p61 .nil))))) (by decide +kernel)
private theorem p5974981063 : Nat.Prime 5974981063 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (419, 1), (2376683, 1)]) (.cons p2 (.cons p3 (.cons p419 (.cons p2376683 .nil)))) (by decide +kernel)
private theorem row19323 : Covered 19323 19324 :=
  one (certified_pair (j:=19323) (d:=261) p5974980541 p5974981063 (by decide +kernel))
private theorem p20981 : Nat.Prime 20981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1049, 1)]) (.cons p2 (.cons p5 (.cons p1049 .nil))) (by decide +kernel)
private theorem p5975598611 : Nat.Prime 5975598611 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (19, 1), (1499, 1), (20981, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1499 (.cons p20981 .nil))))) (by decide +kernel)
private theorem p332569 : Nat.Prime 332569 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (31, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p149 .nil)))) (by decide +kernel)
private theorem p5975599793 : Nat.Prime 5975599793 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (1123, 1), (332569, 1)]) (.cons p2 (.cons p1123 (.cons p332569 .nil))) (by decide +kernel)
private theorem row19324 : Covered 19324 19325 :=
  one (certified_pair (j:=19324) (d:=591) p5975598611 p5975599793 (by decide +kernel))
private theorem p17681117 : Nat.Prime 17681117 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (193, 1), (619, 1)]) (.cons p2 (.cons p37 (.cons p193 (.cons p619 .nil)))) (by decide +kernel)
private theorem p5976217547 : Nat.Prime 5976217547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 2), (17681117, 1)]) (.cons p2 (.cons p13 (.cons p17681117 .nil))) (by decide +kernel)
private theorem p4789 : Nat.Prime 4789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p19157 : Nat.Prime 19157 :=
  certified_prime (a:=2) (f:=[(2, 2), (4789, 1)]) (.cons p2 (.cons p4789 .nil)) (by decide +kernel)
private theorem p5976217721 : Nat.Prime 5976217721 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (709, 1), (19157, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p709 (.cons p19157 .nil))))) (by decide +kernel)
private theorem row19325 : Covered 19325 19326 :=
  one (certified_pair (j:=19325) (d:=87) p5976217547 p5976217721 (by decide +kernel))
private theorem p467671 : Nat.Prime 467671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p14030131 : Nat.Prime 14030131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (467671, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p467671 .nil)))) (by decide +kernel)
private theorem p5976835807 : Nat.Prime 5976835807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (71, 1), (14030131, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p14030131 .nil)))) (by decide +kernel)
private theorem p86201 : Nat.Prime 86201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (431, 1)]) (.cons p2 (.cons p5 (.cons p431 .nil))) (by decide +kernel)
private theorem p1551619 : Nat.Prime 1551619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (86201, 1)]) (.cons p2 (.cons p3 (.cons p86201 .nil))) (by decide +kernel)
private theorem p5976836389 : Nat.Prime 5976836389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (107, 1), (1551619, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p1551619 .nil)))) (by decide +kernel)
private theorem row19326 : Covered 19326 19327 :=
  one (certified_pair (j:=19326) (d:=291) p5976835807 p5976836389 (by decide +kernel))
private theorem p185267 : Nat.Prime 185267 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (5449, 1)]) (.cons p2 (.cons p17 (.cons p5449 .nil))) (by decide +kernel)
private theorem p5977454489 : Nat.Prime 5977454489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (37, 1), (109, 1), (185267, 1)]) (.cons p2 (.cons p37 (.cons p109 (.cons p185267 .nil)))) (by decide +kernel)
private theorem p77797 : Nat.Prime 77797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p5977454699 : Nat.Prime 5977454699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (937, 1), (77797, 1)]) (.cons p2 (.cons p41 (.cons p937 (.cons p77797 .nil)))) (by decide +kernel)
private theorem row19327 : Covered 19327 19328 :=
  one (certified_pair (j:=19327) (d:=105) p5977454489 p5977454699 (by decide +kernel))
private theorem p2772761 : Nat.Prime 2772761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (103, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p673 .nil)))) (by decide +kernel)
private theorem p5978072717 : Nat.Prime 5978072717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (2772761, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2772761 .nil)))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p177739 : Nat.Prime 177739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (2693, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2693 .nil)))) (by decide +kernel)
private theorem p5978073527 : Nat.Prime 5978073527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (67, 1), (251, 1), (177739, 1)]) (.cons p2 (.cons p67 (.cons p251 (.cons p177739 .nil)))) (by decide +kernel)
private theorem row19328 : Covered 19328 19329 :=
  one (certified_pair (j:=19328) (d:=405) p5978072717 p5978073527 (by decide +kernel))
private theorem p20411 : Nat.Prime 20411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p157 .nil)))) (by decide +kernel)
private theorem p40823 : Nat.Prime 40823 :=
  certified_prime (a:=5) (f:=[(2, 1), (20411, 1)]) (.cons p2 (.cons p20411 .nil)) (by decide +kernel)
private theorem p5978691643 : Nat.Prime 5978691643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (317, 1), (40823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p317 (.cons p40823 .nil)))))) (by decide +kernel)
private theorem p13513 : Nat.Prime 13513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p563 .nil))) (by decide +kernel)
private theorem p5978691721 : Nat.Prime 5978691721 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (1229, 1), (13513, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1229 (.cons p13513 .nil))))) (by decide +kernel)
private theorem row19329 : Covered 19329 19330 :=
  one (certified_pair (j:=19329) (d:=39) p5978691643 p5978691721 (by decide +kernel))
private theorem p27901 : Nat.Prime 27901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p446417 : Nat.Prime 446417 :=
  certified_prime (a:=3) (f:=[(2, 4), (27901, 1)]) (.cons p2 (.cons p27901 .nil)) (by decide +kernel)
private theorem p5979309299 : Nat.Prime 5979309299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (181, 1), (446417, 1)]) (.cons p2 (.cons p37 (.cons p181 (.cons p446417 .nil)))) (by decide +kernel)
private theorem p5979311249 : Nat.Prime 5979311249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (31, 2), (97, 1), (211, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p97 (.cons p211 .nil))))) (by decide +kernel)
private theorem row19330 : Covered 19330 19331 :=
  one (certified_pair (j:=19330) (d:=975) p5979309299 p5979311249 (by decide +kernel))
private theorem p5979928817 : Nat.Prime 5979928817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (43, 1), (47, 1), (101, 1), (1831, 1)]) (.cons p2 (.cons p43 (.cons p47 (.cons p101 (.cons p1831 .nil))))) (by decide +kernel)
private theorem p7187 : Nat.Prime 7187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3593, 1)]) (.cons p2 (.cons p3593 .nil)) (by decide +kernel)
private theorem p2989964489 : Nat.Prime 2989964489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (19, 1), (23, 1), (7187, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p23 (.cons p7187 .nil)))))) (by decide +kernel)
private theorem p5979928979 : Nat.Prime 5979928979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2989964489, 1)]) (.cons p2 (.cons p2989964489 .nil)) (by decide +kernel)
private theorem row19331 : Covered 19331 19332 :=
  one (certified_pair (j:=19331) (d:=81) p5979928817 p5979928979 (by decide +kernel))
private theorem p2708581 : Nat.Prime 2708581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (6449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6449 .nil))))) (by decide +kernel)
private theorem p43337297 : Nat.Prime 43337297 :=
  certified_prime (a:=3) (f:=[(2, 4), (2708581, 1)]) (.cons p2 (.cons p2708581 .nil)) (by decide +kernel)
private theorem p5980546987 : Nat.Prime 5980546987 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (43337297, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p43337297 .nil)))) (by decide +kernel)
private theorem p22259 : Nat.Prime 22259 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (359, 1)]) (.cons p2 (.cons p31 (.cons p359 .nil))) (by decide +kernel)
private theorem p5980548121 : Nat.Prime 5980548121 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (2239, 1), (22259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2239 (.cons p22259 .nil))))) (by decide +kernel)
private theorem row19332 : Covered 19332 19333 :=
  one (certified_pair (j:=19332) (d:=567) p5980546987 p5980548121 (by decide +kernel))
private theorem p299058311 : Nat.Prime 299058311 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (157, 1), (239, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p239 (.cons p797 .nil))))) (by decide +kernel)
private theorem p5981166221 : Nat.Prime 5981166221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (299058311, 1)]) (.cons p2 (.cons p5 (.cons p299058311 .nil))) (by decide +kernel)
private theorem p7457 : Nat.Prime 7457 :=
  certified_prime (a:=3) (f:=[(2, 5), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p134227 : Nat.Prime 134227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7457, 1)]) (.cons p2 (.cons p3 (.cons p7457 .nil))) (by decide +kernel)
private theorem p536909 : Nat.Prime 536909 :=
  certified_prime (a:=2) (f:=[(2, 2), (134227, 1)]) (.cons p2 (.cons p134227 .nil)) (by decide +kernel)
private theorem p2990583131 : Nat.Prime 2990583131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (557, 1), (536909, 1)]) (.cons p2 (.cons p5 (.cons p557 (.cons p536909 .nil)))) (by decide +kernel)
private theorem p5981166263 : Nat.Prime 5981166263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2990583131, 1)]) (.cons p2 (.cons p2990583131 .nil)) (by decide +kernel)
private theorem row19333 : Covered 19333 19334 :=
  one (certified_pair (j:=19333) (d:=21) p5981166221 p5981166263 (by decide +kernel))
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p5981784791 : Nat.Prime 5981784791 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (41, 1), (67, 1), (71, 1), (3067, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p67 (.cons p71 (.cons p3067 .nil)))))) (by decide +kernel)
private theorem p969181 : Nat.Prime 969181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p557 .nil))))) (by decide +kernel)
private theorem p5981785133 : Nat.Prime 5981785133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1543, 1), (969181, 1)]) (.cons p2 (.cons p1543 (.cons p969181 .nil))) (by decide +kernel)
private theorem row19334 : Covered 19334 19335 :=
  one (certified_pair (j:=19334) (d:=171) p5981784791 p5981785133 (by decide +kernel))
private theorem p64871 : Nat.Prime 64871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (499, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p499 .nil)))) (by decide +kernel)
private theorem p5982403621 : Nat.Prime 5982403621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (53, 1), (64871, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p53 (.cons p64871 .nil)))))) (by decide +kernel)
private theorem p587201 : Nat.Prime 587201 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p332355767 : Nat.Prime 332355767 :=
  certified_prime (a:=5) (f:=[(2, 1), (283, 1), (587201, 1)]) (.cons p2 (.cons p283 (.cons p587201 .nil))) (by decide +kernel)
private theorem p5982403807 : Nat.Prime 5982403807 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (332355767, 1)]) (.cons p2 (.cons p3 (.cons p332355767 .nil))) (by decide +kernel)
private theorem row19335 : Covered 19335 19336 :=
  one (certified_pair (j:=19335) (d:=93) p5982403621 p5982403807 (by decide +kernel))
private theorem p5399839 : Nat.Prime 5399839 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (19, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p277 .nil)))) (by decide +kernel)
private theorem p5983021613 : Nat.Prime 5983021613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (277, 1), (5399839, 1)]) (.cons p2 (.cons p277 (.cons p5399839 .nil))) (by decide +kernel)
private theorem p15259 : Nat.Prime 15259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p2543 .nil))) (by decide +kernel)
private theorem p5983023383 : Nat.Prime 5983023383 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (4001, 1), (15259, 1)]) (.cons p2 (.cons p7 (.cons p4001 (.cons p15259 .nil)))) (by decide +kernel)
private theorem row19336 : Covered 19336 19337 :=
  one (certified_pair (j:=19336) (d:=885) p5983021613 p5983023383 (by decide +kernel))
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p30137 : Nat.Prime 30137 :=
  certified_prime (a:=3) (f:=[(2, 3), (3767, 1)]) (.cons p2 (.cons p3767 .nil)) (by decide +kernel)
private theorem p5983641077 : Nat.Prime 5983641077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (1013, 1), (30137, 1)]) (.cons p2 (.cons p7 (.cons p1013 (.cons p30137 .nil)))) (by decide +kernel)
private theorem p629857 : Nat.Prime 629857 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 9)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p119672831 : Nat.Prime 119672831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (629857, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p629857 .nil)))) (by decide +kernel)
private theorem p5983641551 : Nat.Prime 5983641551 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (5, 2), (119672831, 1)]) (.cons p2 (.cons p5 (.cons p119672831 .nil))) (by decide +kernel)
private theorem row19337 : Covered 19337 19338 :=
  one (certified_pair (j:=19337) (d:=237) p5983641077 p5983641551 (by decide +kernel))
private theorem p16301 : Nat.Prime 16301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p5984260111 : Nat.Prime 5984260111 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (4079, 1), (16301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4079 (.cons p16301 .nil))))) (by decide +kernel)
private theorem p2298103 : Nat.Prime 2298103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (607, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p607 (.cons p631 .nil)))) (by decide +kernel)
private theorem p5984260213 : Nat.Prime 5984260213 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (31, 1), (2298103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p2298103 .nil))))) (by decide +kernel)
private theorem row19338 : Covered 19338 19339 :=
  one (certified_pair (j:=19338) (d:=51) p5984260111 p5984260213 (by decide +kernel))
private theorem p22307 : Nat.Prime 22307 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (587, 1)]) (.cons p2 (.cons p19 (.cons p587 .nil))) (by decide +kernel)
private theorem p1496219719 : Nat.Prime 1496219719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1597, 1), (22307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1597 (.cons p22307 .nil))))) (by decide +kernel)
private theorem p5984878877 : Nat.Prime 5984878877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1496219719, 1)]) (.cons p2 (.cons p1496219719 .nil)) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1629869 : Nat.Prime 1629869 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1), (1471, 1)]) (.cons p2 (.cons p277 (.cons p1471 .nil))) (by decide +kernel)
private theorem p29337643 : Nat.Prime 29337643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1629869, 1)]) (.cons p2 (.cons p3 (.cons p1629869 .nil))) (by decide +kernel)
private theorem p176025859 : Nat.Prime 176025859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29337643, 1)]) (.cons p2 (.cons p3 (.cons p29337643 .nil))) (by decide +kernel)
private theorem p5984879207 : Nat.Prime 5984879207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (176025859, 1)]) (.cons p2 (.cons p17 (.cons p176025859 .nil))) (by decide +kernel)
private theorem row19339 : Covered 19339 19340 :=
  one (certified_pair (j:=19339) (d:=165) p5984878877 p5984879207 (by decide +kernel))
private theorem p6563 : Nat.Prime 6563 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p193 .nil))) (by decide +kernel)
private theorem p157513 : Nat.Prime 157513 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (6563, 1)]) (.cons p2 (.cons p3 (.cons p6563 .nil))) (by decide +kernel)
private theorem p1575131 : Nat.Prime 1575131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157513, 1)]) (.cons p2 (.cons p5 (.cons p157513 .nil))) (by decide +kernel)
private theorem p5985497801 : Nat.Prime 5985497801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (19, 1), (1575131, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1575131 .nil)))) (by decide +kernel)
private theorem p5985498107 : Nat.Prime 5985498107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (251, 1), (1087, 1), (1567, 1)]) (.cons p2 (.cons p7 (.cons p251 (.cons p1087 (.cons p1567 .nil))))) (by decide +kernel)
private theorem row19340 : Covered 19340 19341 :=
  one (certified_pair (j:=19340) (d:=153) p5985497801 p5985498107 (by decide +kernel))
private theorem p997686097 : Nat.Prime 997686097 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (11, 1), (293, 1), (6449, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p293 (.cons p6449 .nil))))) (by decide +kernel)
private theorem p5986116583 : Nat.Prime 5986116583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (997686097, 1)]) (.cons p2 (.cons p3 (.cons p997686097 .nil))) (by decide +kernel)
private theorem p10613683 : Nat.Prime 10613683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (479, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p479 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p5986117213 : Nat.Prime 5986117213 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (47, 1), (10613683, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p10613683 .nil)))) (by decide +kernel)
private theorem row19341 : Covered 19341 19342 :=
  one (certified_pair (j:=19341) (d:=315) p5986116583 p5986117213 (by decide +kernel))
private theorem p5563 : Nat.Prime 5563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p456167 : Nat.Prime 456167 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (5563, 1)]) (.cons p2 (.cons p41 (.cons p5563 .nil))) (by decide +kernel)
private theorem p5986735709 : Nat.Prime 5986735709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (193, 1), (456167, 1)]) (.cons p2 (.cons p17 (.cons p193 (.cons p456167 .nil)))) (by decide +kernel)
private theorem p5986736039 : Nat.Prime 5986736039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (251, 1), (1451, 1), (8219, 1)]) (.cons p2 (.cons p251 (.cons p1451 (.cons p8219 .nil)))) (by decide +kernel)
private theorem row19342 : Covered 19342 19343 :=
  one (certified_pair (j:=19342) (d:=165) p5986735709 p5986736039 (by decide +kernel))
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p5987354693 : Nat.Prime 5987354693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (59, 1), (709, 1), (3253, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p709 (.cons p3253 .nil))))) (by decide +kernel)
private theorem p6172531 : Nat.Prime 6172531 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (13, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p19 .nil))))))) (by decide +kernel)
private theorem p5987355071 : Nat.Prime 5987355071 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (97, 1), (6172531, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p6172531 .nil)))) (by decide +kernel)
private theorem row19343 : Covered 19343 19344 :=
  one (certified_pair (j:=19343) (d:=189) p5987354693 p5987355071 (by decide +kernel))
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5987973883 : Nat.Prime 5987973883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (661, 1), (4733, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p661 (.cons p4733 .nil)))))) (by decide +kernel)
private theorem p147197 : Nat.Prime 147197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (751, 1)]) (.cons p2 (.cons p7 (.cons p751 .nil))) (by decide +kernel)
private theorem p5987973961 : Nat.Prime 5987973961 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (113, 1), (147197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p147197 .nil))))) (by decide +kernel)
private theorem row19344 : Covered 19344 19345 :=
  one (certified_pair (j:=19344) (d:=39) p5987973883 p5987973961 (by decide +kernel))
private theorem p9445729 : Nat.Prime 9445729 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (61, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p5988592187 : Nat.Prime 5988592187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (317, 1), (9445729, 1)]) (.cons p2 (.cons p317 (.cons p9445729 .nil))) (by decide +kernel)
private theorem p15277 : Nat.Prime 15277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p611081 : Nat.Prime 611081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (15277, 1)]) (.cons p2 (.cons p5 (.cons p15277 .nil))) (by decide +kernel)
private theorem p5988593801 : Nat.Prime 5988593801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (7, 2), (611081, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p611081 .nil)))) (by decide +kernel)
private theorem row19345 : Covered 19345 19346 :=
  one (certified_pair (j:=19345) (d:=807) p5988592187 p5988593801 (by decide +kernel))
private theorem p6451 : Nat.Prime 6451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p374325727 : Nat.Prime 374325727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (509, 1), (6451, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p509 (.cons p6451 .nil))))) (by decide +kernel)
private theorem p5989211633 : Nat.Prime 5989211633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (374325727, 1)]) (.cons p2 (.cons p374325727 .nil)) (by decide +kernel)
private theorem p10810853 : Nat.Prime 10810853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (67, 1), (107, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p67 (.cons p107 .nil))))) (by decide +kernel)
private theorem p5989212563 : Nat.Prime 5989212563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (277, 1), (10810853, 1)]) (.cons p2 (.cons p277 (.cons p10810853 .nil))) (by decide +kernel)
private theorem row19346 : Covered 19346 19347 :=
  one (certified_pair (j:=19346) (d:=465) p5989211633 p5989212563 (by decide +kernel))
private theorem p52542379 : Nat.Prime 52542379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (97, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p1433 .nil))))) (by decide +kernel)
private theorem p5989831207 : Nat.Prime 5989831207 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (52542379, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p52542379 .nil)))) (by decide +kernel)
private theorem p5989831261 : Nat.Prime 5989831261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (101, 1), (337, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 (.cons p337 (.cons p419 .nil))))))) (by decide +kernel)
private theorem row19347 : Covered 19347 19348 :=
  one (certified_pair (j:=19347) (d:=27) p5989831207 p5989831261 (by decide +kernel))
private theorem p88721 : Nat.Prime 88721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p1109 .nil))) (by decide +kernel)
private theorem p709769 : Nat.Prime 709769 :=
  certified_prime (a:=3) (f:=[(2, 3), (88721, 1)]) (.cons p2 (.cons p88721 .nil)) (by decide +kernel)
private theorem p299522519 : Nat.Prime 299522519 :=
  certified_prime (a:=7) (f:=[(2, 1), (211, 1), (709769, 1)]) (.cons p2 (.cons p211 (.cons p709769 .nil))) (by decide +kernel)
private theorem p5990450381 : Nat.Prime 5990450381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (299522519, 1)]) (.cons p2 (.cons p5 (.cons p299522519 .nil))) (by decide +kernel)
private theorem p4615139 : Nat.Prime 4615139 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (61, 1), (181, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p61 (.cons p181 .nil))))) (by decide +kernel)
private theorem p5990450423 : Nat.Prime 5990450423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (59, 1), (4615139, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p4615139 .nil)))) (by decide +kernel)
private theorem row19348 : Covered 19348 19349 :=
  one (certified_pair (j:=19348) (d:=21) p5990450381 p5990450423 (by decide +kernel))
private theorem p272321341 : Nat.Prime 272321341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (83, 1), (149, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p149 (.cons p367 .nil)))))) (by decide +kernel)
private theorem p5991069503 : Nat.Prime 5991069503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (272321341, 1)]) (.cons p2 (.cons p11 (.cons p272321341 .nil))) (by decide +kernel)
private theorem p38903 : Nat.Prime 38903 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (367, 1)]) (.cons p2 (.cons p53 (.cons p367 .nil))) (by decide +kernel)
private theorem p778061 : Nat.Prime 778061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (38903, 1)]) (.cons p2 (.cons p5 (.cons p38903 .nil))) (by decide +kernel)
private theorem p5991069701 : Nat.Prime 5991069701 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (778061, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p778061 .nil))))) (by decide +kernel)
private theorem row19349 : Covered 19349 19350 :=
  one (certified_pair (j:=19349) (d:=99) p5991069503 p5991069701 (by decide +kernel))
private theorem p5991687367 : Nat.Prime 5991687367 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1), (103, 2), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p103 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p52147 : Nat.Prime 52147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2897, 1)]) (.cons p2 (.cons p3 (.cons p2897 .nil))) (by decide +kernel)
private theorem p5991690301 : Nat.Prime 5991690301 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (383, 1), (52147, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 (.cons p52147 .nil))))) (by decide +kernel)
private theorem row19350 : Covered 19350 19351 :=
  one (certified_pair (j:=19350) (d:=1467) p5991687367 p5991690301 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p53502749 : Nat.Prime 53502749 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (691, 1), (1489, 1)]) (.cons p2 (.cons p13 (.cons p691 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p749038487 : Nat.Prime 749038487 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (53502749, 1)]) (.cons p2 (.cons p7 (.cons p53502749 .nil))) (by decide +kernel)
private theorem p5992307897 : Nat.Prime 5992307897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (749038487, 1)]) (.cons p2 (.cons p749038487 .nil)) (by decide +kernel)
private theorem p17713 : Nat.Prime 17713 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p15056051 : Nat.Prime 15056051 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 2), (17, 1), (17713, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p17713 .nil)))) (by decide +kernel)
private theorem p5992308299 : Nat.Prime 5992308299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (199, 1), (15056051, 1)]) (.cons p2 (.cons p199 (.cons p15056051 .nil))) (by decide +kernel)
private theorem row19351 : Covered 19351 19352 :=
  one (certified_pair (j:=19351) (d:=201) p5992307897 p5992308299 (by decide +kernel))
private theorem p5992927121 : Nat.Prime 5992927121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (227, 1), (331, 1), (997, 1)]) (.cons p2 (.cons p5 (.cons p227 (.cons p331 (.cons p997 .nil))))) (by decide +kernel)
private theorem p306763 : Nat.Prime 306763 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (29, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p43 .nil))))) (by decide +kernel)
private theorem p1227053 : Nat.Prime 1227053 :=
  certified_prime (a:=2) (f:=[(2, 2), (306763, 1)]) (.cons p2 (.cons p306763 .nil)) (by decide +kernel)
private theorem p7362319 : Nat.Prime 7362319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1227053, 1)]) (.cons p2 (.cons p3 (.cons p1227053 .nil))) (by decide +kernel)
private theorem p5992927667 : Nat.Prime 5992927667 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (37, 1), (7362319, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p7362319 .nil)))) (by decide +kernel)
private theorem row19352 : Covered 19352 19353 :=
  one (certified_pair (j:=19352) (d:=273) p5992927121 p5992927667 (by decide +kernel))
private theorem p22063 : Nat.Prime 22063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3677, 1)]) (.cons p2 (.cons p3 (.cons p3677 .nil))) (by decide +kernel)
private theorem p30270437 : Nat.Prime 30270437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (22063, 1)]) (.cons p2 (.cons p7 (.cons p22063 .nil))) (by decide +kernel)
private theorem p5993546527 : Nat.Prime 5993546527 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (30270437, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p30270437 .nil)))) (by decide +kernel)
private theorem p5993546917 : Nat.Prime 5993546917 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (43, 1), (223, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p223 (.cons p1063 .nil)))))) (by decide +kernel)
private theorem row19353 : Covered 19353 19354 :=
  one (certified_pair (j:=19353) (d:=195) p5993546527 p5993546917 (by decide +kernel))
private theorem p777857 : Nat.Prime 777857 :=
  certified_prime (a:=3) (f:=[(2, 7), (59, 1), (103, 1)]) (.cons p2 (.cons p59 (.cons p103 .nil))) (by decide +kernel)
private theorem p5994166043 : Nat.Prime 5994166043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3853, 1), (777857, 1)]) (.cons p2 (.cons p3853 (.cons p777857 .nil))) (by decide +kernel)
private theorem p149854153 : Nat.Prime 149854153 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (79, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p1613 .nil))))) (by decide +kernel)
private theorem p5994166121 : Nat.Prime 5994166121 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (149854153, 1)]) (.cons p2 (.cons p5 (.cons p149854153 .nil))) (by decide +kernel)
private theorem row19354 : Covered 19354 19355 :=
  one (certified_pair (j:=19354) (d:=39) p5994166043 p5994166121 (by decide +kernel))
private theorem p13633 : Nat.Prime 13633 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p5994784559 : Nat.Prime 5994784559 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (7, 3), (641, 1), (13633, 1)]) (.cons p2 (.cons p7 (.cons p641 (.cons p13633 .nil)))) (by decide +kernel)
private theorem p14221 : Nat.Prime 14221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p654167 : Nat.Prime 654167 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (14221, 1)]) (.cons p2 (.cons p23 (.cons p14221 .nil))) (by decide +kernel)
private theorem p5994786389 : Nat.Prime 5994786389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (79, 1), (654167, 1)]) (.cons p2 (.cons p29 (.cons p79 (.cons p654167 .nil)))) (by decide +kernel)
private theorem row19355 : Covered 19355 19356 :=
  one (certified_pair (j:=19355) (d:=915) p5994784559 p5994786389 (by decide +kernel))
private theorem p999234101 : Nat.Prime 999234101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (47, 1), (433, 1), (491, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p433 (.cons p491 .nil))))) (by decide +kernel)
private theorem p5995404607 : Nat.Prime 5995404607 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (999234101, 1)]) (.cons p2 (.cons p3 (.cons p999234101 .nil))) (by decide +kernel)
private theorem p18504337 : Nat.Prime 18504337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (239, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p5995405189 : Nat.Prime 5995405189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (18504337, 1)]) (.cons p2 (.cons p3 (.cons p18504337 .nil))) (by decide +kernel)
private theorem row19356 : Covered 19356 19357 :=
  one (certified_pair (j:=19356) (d:=291) p5995404607 p5995405189 (by decide +kernel))
private theorem p13789 : Nat.Prime 13789 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p386093 : Nat.Prime 386093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13789, 1)]) (.cons p2 (.cons p7 (.cons p13789 .nil))) (by decide +kernel)
private theorem p5996024291 : Nat.Prime 5996024291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (1553, 1), (386093, 1)]) (.cons p2 (.cons p5 (.cons p1553 (.cons p386093 .nil)))) (by decide +kernel)
private theorem p67939 : Nat.Prime 67939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p187375763 : Nat.Prime 187375763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (197, 1), (67939, 1)]) (.cons p2 (.cons p7 (.cons p197 (.cons p67939 .nil)))) (by decide +kernel)
private theorem p5996024417 : Nat.Prime 5996024417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (187375763, 1)]) (.cons p2 (.cons p187375763 .nil)) (by decide +kernel)
private theorem row19357 : Covered 19357 19358 :=
  one (certified_pair (j:=19357) (d:=63) p5996024291 p5996024417 (by decide +kernel))
private theorem p332851 : Nat.Prime 332851 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p317 .nil))))) (by decide +kernel)
private theorem p5996643617 : Nat.Prime 5996643617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (563, 1), (332851, 1)]) (.cons p2 (.cons p563 (.cons p332851 .nil))) (by decide +kernel)
private theorem p243647 : Nat.Prime 243647 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (9371, 1)]) (.cons p2 (.cons p13 (.cons p9371 .nil))) (by decide +kernel)
private theorem p1461883 : Nat.Prime 1461883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (243647, 1)]) (.cons p2 (.cons p3 (.cons p243647 .nil))) (by decide +kernel)
private theorem p5996644067 : Nat.Prime 5996644067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (293, 1), (1461883, 1)]) (.cons p2 (.cons p7 (.cons p293 (.cons p1461883 .nil)))) (by decide +kernel)
private theorem row19358 : Covered 19358 19359 :=
  one (certified_pair (j:=19358) (d:=225) p5996643617 p5996644067 (by decide +kernel))
private theorem p5997262681 : Nat.Prime 5997262681 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 3), (3, 4), (5, 1), (59, 1), (137, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p137 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p23057 : Nat.Prime 23057 :=
  certified_prime (a:=5) (f:=[(2, 4), (11, 1), (131, 1)]) (.cons p2 (.cons p11 (.cons p131 .nil))) (by decide +kernel)
private theorem p5997264043 : Nat.Prime 5997264043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (563, 1), (23057, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p563 (.cons p23057 .nil)))))) (by decide +kernel)
private theorem row19359 : Covered 19359 19360 :=
  one (certified_pair (j:=19359) (d:=681) p5997262681 p5997264043 (by decide +kernel))
private theorem p266099 : Nat.Prime 266099 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (83, 1), (229, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p229 .nil)))) (by decide +kernel)
private theorem p532199 : Nat.Prime 532199 :=
  certified_prime (a:=13) (f:=[(2, 1), (266099, 1)]) (.cons p2 (.cons p266099 .nil)) (by decide +kernel)
private theorem p5997882731 : Nat.Prime 5997882731 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (23, 1), (532199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p532199 .nil))))) (by decide +kernel)
private theorem p31231 : Nat.Prime 31231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p347 .nil)))) (by decide +kernel)
private theorem p187387 : Nat.Prime 187387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31231, 1)]) (.cons p2 (.cons p3 (.cons p31231 .nil))) (by decide +kernel)
private theorem p5997883097 : Nat.Prime 5997883097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (4001, 1), (187387, 1)]) (.cons p2 (.cons p4001 (.cons p187387 .nil))) (by decide +kernel)
private theorem row19360 : Covered 19360 19361 :=
  one (certified_pair (j:=19360) (d:=183) p5997882731 p5997883097 (by decide +kernel))
private theorem p30853 : Nat.Prime 30853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (857, 1)]) (.cons p2 (.cons p3 (.cons p857 .nil))) (by decide +kernel)
private theorem p5998501967 : Nat.Prime 5998501967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41, 1), (2371, 1), (30853, 1)]) (.cons p2 (.cons p41 (.cons p2371 (.cons p30853 .nil)))) (by decide +kernel)
private theorem p157177 : Nat.Prime 157177 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (37, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 .nil)))) (by decide +kernel)
private theorem p5998503029 : Nat.Prime 5998503029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (47, 1), (157177, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p47 (.cons p157177 .nil))))) (by decide +kernel)
private theorem row19361 : Covered 19361 19362 :=
  one (certified_pair (j:=19361) (d:=531) p5998501967 p5998503029 (by decide +kernel))
private theorem p62971 : Nat.Prime 62971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p5999121229 : Nat.Prime 5999121229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (467, 1), (62971, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p467 (.cons p62971 .nil))))) (by decide +kernel)
private theorem p5999122999 : Nat.Prime 5999122999 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (2531, 1), (11971, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2531 (.cons p11971 .nil))))) (by decide +kernel)
private theorem row19362 : Covered 19362 19363 :=
  one (certified_pair (j:=19362) (d:=885) p5999121229 p5999122999 (by decide +kernel))
private theorem p15077 : Nat.Prime 15077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3769, 1)]) (.cons p2 (.cons p3769 .nil)) (by decide +kernel)
private theorem p5999741381 : Nat.Prime 5999741381 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (101, 1), (197, 1), (15077, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p197 (.cons p15077 .nil))))) (by decide +kernel)
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p5999742143 : Nat.Prime 5999742143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (163, 1), (199, 1), (4021, 1)]) (.cons p2 (.cons p23 (.cons p163 (.cons p199 (.cons p4021 .nil))))) (by decide +kernel)
private theorem row19363 : Covered 19363 19364 :=
  one (certified_pair (j:=19363) (d:=381) p5999741381 p5999742143 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p6000360917 : Nat.Prime 6000360917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (227, 1), (701, 1), (857, 1)]) (.cons p2 (.cons p11 (.cons p227 (.cons p701 (.cons p857 .nil))))) (by decide +kernel)
private theorem p15359 : Nat.Prime 15359 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (1097, 1)]) (.cons p2 (.cons p7 (.cons p1097 .nil))) (by decide +kernel)
private theorem p6000361967 : Nat.Prime 6000361967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (229, 1), (853, 1), (15359, 1)]) (.cons p2 (.cons p229 (.cons p853 (.cons p15359 .nil)))) (by decide +kernel)
private theorem row19364 : Covered 19364 19365 :=
  one (certified_pair (j:=19364) (d:=525) p6000360917 p6000361967 (by decide +kernel))
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p6961 : Nat.Prime 6961 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p6000980647 : Nat.Prime 6000980647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (6247, 1), (6961, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p6247 (.cons p6961 .nil))))) (by decide +kernel)
private theorem p6000981661 : Nat.Prime 6000981661 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (19, 1), (101, 1), (5791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p101 (.cons p5791 .nil)))))) (by decide +kernel)
private theorem row19365 : Covered 19365 19366 :=
  one (certified_pair (j:=19365) (d:=507) p6000980647 p6000981661 (by decide +kernel))
private theorem p11173 : Nat.Prime 11173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3932897 : Nat.Prime 3932897 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (11173, 1)]) (.cons p2 (.cons p11 (.cons p11173 .nil))) (by decide +kernel)
private theorem p6001600823 : Nat.Prime 6001600823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (109, 1), (3932897, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p3932897 .nil)))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6001600973 : Nat.Prime 6001600973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (313, 1), (1051, 1), (4561, 1)]) (.cons p2 (.cons p313 (.cons p1051 (.cons p4561 .nil)))) (by decide +kernel)
private theorem row19366 : Covered 19366 19367 :=
  one (certified_pair (j:=19366) (d:=75) p6001600823 p6001600973 (by decide +kernel))
private theorem p10718251 : Nat.Prime 10718251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (31, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p461 .nil))))) (by decide +kernel)
private theorem p107182511 : Nat.Prime 107182511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (10718251, 1)]) (.cons p2 (.cons p5 (.cons p10718251 .nil))) (by decide +kernel)
private theorem p214365023 : Nat.Prime 214365023 :=
  certified_prime (a:=5) (f:=[(2, 1), (107182511, 1)]) (.cons p2 (.cons p107182511 .nil)) (by decide +kernel)
private theorem p428730047 : Nat.Prime 428730047 :=
  certified_prime (a:=5) (f:=[(2, 1), (214365023, 1)]) (.cons p2 (.cons p214365023 .nil)) (by decide +kernel)
private theorem p6002220659 : Nat.Prime 6002220659 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (428730047, 1)]) (.cons p2 (.cons p7 (.cons p428730047 .nil))) (by decide +kernel)
private theorem p19744147 : Nat.Prime 19744147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (311, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p3527 .nil)))) (by decide +kernel)
private theorem p6002220689 : Nat.Prime 6002220689 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (19744147, 1)]) (.cons p2 (.cons p19 (.cons p19744147 .nil))) (by decide +kernel)
private theorem row19367 : Covered 19367 19368 :=
  one (certified_pair (j:=19367) (d:=15) p6002220659 p6002220689 (by decide +kernel))
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p42323 : Nat.Prime 42323 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3023, 1)]) (.cons p2 (.cons p7 (.cons p3023 .nil))) (by decide +kernel)
private theorem p6002840383 : Nat.Prime 6002840383 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (307, 1), (42323, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p307 (.cons p42323 .nil)))))) (by decide +kernel)
private theorem p9095213 : Nat.Prime 9095213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (29, 1), (487, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p29 (.cons p487 .nil))))) (by decide +kernel)
private theorem p6002840581 : Nat.Prime 6002840581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (9095213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p9095213 .nil))))) (by decide +kernel)
private theorem row19368 : Covered 19368 19369 :=
  one (certified_pair (j:=19368) (d:=99) p6002840383 p6002840581 (by decide +kernel))
private theorem p21347 : Nat.Prime 21347 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (821, 1)]) (.cons p2 (.cons p13 (.cons p821 .nil))) (by decide +kernel)
private theorem p214409269 : Nat.Prime 214409269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (31, 1), (21347, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p21347 .nil)))) (by decide +kernel)
private theorem p6003459533 : Nat.Prime 6003459533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (214409269, 1)]) (.cons p2 (.cons p7 (.cons p214409269 .nil))) (by decide +kernel)
private theorem p11177 : Nat.Prime 11177 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (127, 1)]) (.cons p2 (.cons p11 (.cons p127 .nil))) (by decide +kernel)
private theorem p89417 : Nat.Prime 89417 :=
  certified_prime (a:=3) (f:=[(2, 3), (11177, 1)]) (.cons p2 (.cons p11177 .nil)) (by decide +kernel)
private theorem p1609507 : Nat.Prime 1609507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (89417, 1)]) (.cons p2 (.cons p3 (.cons p89417 .nil))) (by decide +kernel)
private theorem p6003461111 : Nat.Prime 6003461111 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (373, 1), (1609507, 1)]) (.cons p2 (.cons p5 (.cons p373 (.cons p1609507 .nil)))) (by decide +kernel)
private theorem row19369 : Covered 19369 19370 :=
  one (certified_pair (j:=19369) (d:=789) p6003459533 p6003461111 (by decide +kernel))
private theorem p57203 : Nat.Prime 57203 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (773, 1)]) (.cons p2 (.cons p37 (.cons p773 .nil))) (by decide +kernel)
private theorem p114407 : Nat.Prime 114407 :=
  certified_prime (a:=5) (f:=[(2, 1), (57203, 1)]) (.cons p2 (.cons p57203 .nil)) (by decide +kernel)
private theorem p75050993 : Nat.Prime 75050993 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (114407, 1)]) (.cons p2 (.cons p41 (.cons p114407 .nil))) (by decide +kernel)
private theorem p6004079441 : Nat.Prime 6004079441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (75050993, 1)]) (.cons p2 (.cons p5 (.cons p75050993 .nil))) (by decide +kernel)
private theorem p27701 : Nat.Prime 27701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (277, 1)]) (.cons p2 (.cons p5 (.cons p277 .nil))) (by decide +kernel)
private theorem p6004080947 : Nat.Prime 6004080947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (37, 1), (101, 1), (27701, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p101 (.cons p27701 .nil))))) (by decide +kernel)
private theorem row19370 : Covered 19370 19371 :=
  one (certified_pair (j:=19370) (d:=753) p6004079441 p6004080947 (by decide +kernel))
private theorem p6004699633 : Nat.Prime 6004699633 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (29, 2), (179, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p179 (.cons p277 .nil))))) (by decide +kernel)
private theorem p142969061 : Nat.Prime 142969061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (577, 1), (953, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p577 (.cons p953 .nil))))) (by decide +kernel)
private theorem p6004700563 : Nat.Prime 6004700563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (142969061, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p142969061 .nil)))) (by decide +kernel)
private theorem row19371 : Covered 19371 19372 :=
  one (certified_pair (j:=19371) (d:=465) p6004699633 p6004700563 (by decide +kernel))
private theorem p6005320001 : Nat.Prime 6005320001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 4), (29, 1), (31, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p31 (.cons p167 .nil))))) (by decide +kernel)
private theorem p243091 : Nat.Prime 243091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p73 .nil))))) (by decide +kernel)
private theorem p3002660033 : Nat.Prime 3002660033 :=
  certified_prime (a:=3) (f:=[(2, 6), (193, 1), (243091, 1)]) (.cons p2 (.cons p193 (.cons p243091 .nil))) (by decide +kernel)
private theorem p6005320067 : Nat.Prime 6005320067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3002660033, 1)]) (.cons p2 (.cons p3002660033 .nil)) (by decide +kernel)
private theorem row19372 : Covered 19372 19373 :=
  one (certified_pair (j:=19372) (d:=33) p6005320001 p6005320067 (by decide +kernel))
private theorem p553747 : Nat.Prime 553747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2251 .nil)))) (by decide +kernel)
private theorem p6005939963 : Nat.Prime 6005939963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (29, 1), (553747, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p29 (.cons p553747 .nil))))) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p150148501 : Nat.Prime 150148501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (31, 1), (3229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p3229 .nil))))) (by decide +kernel)
private theorem p6005940041 : Nat.Prime 6005940041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (150148501, 1)]) (.cons p2 (.cons p5 (.cons p150148501 .nil))) (by decide +kernel)
private theorem row19373 : Covered 19373 19374 :=
  one (certified_pair (j:=19373) (d:=39) p6005939963 p6005940041 (by decide +kernel))
private theorem p6006559981 : Nat.Prime 6006559981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5689, 1), (17597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5689 (.cons p17597 .nil))))) (by decide +kernel)
private theorem p650483 : Nat.Prime 650483 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (97, 1), (479, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p479 .nil)))) (by decide +kernel)
private theorem p6006560023 : Nat.Prime 6006560023 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 5), (19, 1), (650483, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p650483 .nil)))) (by decide +kernel)
private theorem row19374 : Covered 19374 19375 :=
  one (certified_pair (j:=19374) (d:=21) p6006559981 p6006560023 (by decide +kernel))
private theorem p49043 : Nat.Prime 49043 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p113 .nil)))) (by decide +kernel)
private theorem p5983247 : Nat.Prime 5983247 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (49043, 1)]) (.cons p2 (.cons p61 (.cons p49043 .nil))) (by decide +kernel)
private theorem p6007179989 : Nat.Prime 6007179989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (251, 1), (5983247, 1)]) (.cons p2 (.cons p251 (.cons p5983247 .nil))) (by decide +kernel)
private theorem p19373 : Nat.Prime 19373 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (167, 1)]) (.cons p2 (.cons p29 (.cons p167 .nil))) (by decide +kernel)
private theorem p29446961 : Nat.Prime 29446961 :=
  certified_prime (a:=7) (f:=[(2, 4), (5, 1), (19, 1), (19373, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p19373 .nil)))) (by decide +kernel)
private theorem p176681767 : Nat.Prime 176681767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29446961, 1)]) (.cons p2 (.cons p3 (.cons p29446961 .nil))) (by decide +kernel)
private theorem p6007180079 : Nat.Prime 6007180079 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (17, 1), (176681767, 1)]) (.cons p2 (.cons p17 (.cons p176681767 .nil))) (by decide +kernel)
private theorem row19375 : Covered 19375 19376 :=
  one (certified_pair (j:=19375) (d:=45) p6007179989 p6007180079 (by decide +kernel))
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p22871 : Nat.Prime 22871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2287, 1)]) (.cons p2 (.cons p5 (.cons p2287 .nil))) (by decide +kernel)
private theorem p6007800023 : Nat.Prime 6007800023 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (647, 1), (22871, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p647 (.cons p22871 .nil))))) (by decide +kernel)
private theorem p996649 : Nat.Prime 996649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (131, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p317 .nil)))) (by decide +kernel)
private theorem p6007800173 : Nat.Prime 6007800173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (137, 1), (996649, 1)]) (.cons p2 (.cons p11 (.cons p137 (.cons p996649 .nil)))) (by decide +kernel)
private theorem row19376 : Covered 19376 19377 :=
  one (certified_pair (j:=19376) (d:=75) p6007800023 p6007800173 (by decide +kernel))
private theorem p19309 : Nat.Prime 19309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p1609 .nil))) (by decide +kernel)
private theorem p25931 : Nat.Prime 25931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2593, 1)]) (.cons p2 (.cons p5 (.cons p2593 .nil))) (by decide +kernel)
private theorem p6008420149 : Nat.Prime 6008420149 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (19309, 1), (25931, 1)]) (.cons p2 (.cons p3 (.cons p19309 (.cons p25931 .nil)))) (by decide +kernel)
private theorem p15667 : Nat.Prime 15667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p14946319 : Nat.Prime 14946319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (53, 1), (15667, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p15667 .nil)))) (by decide +kernel)
private theorem p6008420239 : Nat.Prime 6008420239 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (14946319, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p14946319 .nil)))) (by decide +kernel)
private theorem row19377 : Covered 19377 19378 :=
  one (certified_pair (j:=19377) (d:=45) p6008420149 p6008420239 (by decide +kernel))
private theorem p624251 : Nat.Prime 624251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (11, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p227 .nil)))) (by decide +kernel)
private theorem p6009040127 : Nat.Prime 6009040127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4813, 1), (624251, 1)]) (.cons p2 (.cons p4813 (.cons p624251 .nil))) (by decide +kernel)
private theorem p11731 : Nat.Prime 11731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p6009040517 : Nat.Prime 6009040517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (79, 1), (1621, 1), (11731, 1)]) (.cons p2 (.cons p79 (.cons p1621 (.cons p11731 .nil)))) (by decide +kernel)
private theorem row19378 : Covered 19378 19379 :=
  one (certified_pair (j:=19378) (d:=195) p6009040127 p6009040517 (by decide +kernel))
private theorem p6009660257 : Nat.Prime 6009660257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (29, 1), (449, 1), (14423, 1)]) (.cons p2 (.cons p29 (.cons p449 (.cons p14423 .nil)))) (by decide +kernel)
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p429261479 : Nat.Prime 429261479 :=
  certified_prime (a:=11) (f:=[(2, 1), (163, 1), (433, 1), (3041, 1)]) (.cons p2 (.cons p163 (.cons p433 (.cons p3041 .nil)))) (by decide +kernel)
private theorem p6009660707 : Nat.Prime 6009660707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (429261479, 1)]) (.cons p2 (.cons p7 (.cons p429261479 .nil))) (by decide +kernel)
private theorem row19379 : Covered 19379 19380 :=
  one (certified_pair (j:=19379) (d:=225) p6009660257 p6009660707 (by decide +kernel))
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p6010280371 : Nat.Prime 6010280371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (37, 1), (353, 1), (5113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p353 (.cons p5113 .nil)))))) (by decide +kernel)
private theorem p17887741 : Nat.Prime 17887741 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (17, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p19 (.cons p71 .nil))))))) (by decide +kernel)
private theorem p6010280977 : Nat.Prime 6010280977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (17887741, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17887741 .nil)))) (by decide +kernel)
private theorem row19380 : Covered 19380 19381 :=
  one (certified_pair (j:=19380) (d:=303) p6010280371 p6010280977 (by decide +kernel))
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p6010900433 : Nat.Prime 6010900433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (139, 1), (443, 1), (6101, 1)]) (.cons p2 (.cons p139 (.cons p443 (.cons p6101 .nil)))) (by decide +kernel)
private theorem p24251 : Nat.Prime 24251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p123931 : Nat.Prime 123931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6010901363 : Nat.Prime 6010901363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (24251, 1), (123931, 1)]) (.cons p2 (.cons p24251 (.cons p123931 .nil))) (by decide +kernel)
private theorem row19381 : Covered 19381 19382 :=
  one (certified_pair (j:=19381) (d:=465) p6010900433 p6010901363 (by decide +kernel))
private theorem p12659 : Nat.Prime 12659 :=
  certified_prime (a:=2) (f:=[(2, 1), (6329, 1)]) (.cons p2 (.cons p6329 .nil)) (by decide +kernel)
private theorem p405089 : Nat.Prime 405089 :=
  certified_prime (a:=3) (f:=[(2, 5), (12659, 1)]) (.cons p2 (.cons p12659 .nil)) (by decide +kernel)
private theorem p6011520761 : Nat.Prime 6011520761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (53, 1), (405089, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p405089 .nil))))) (by decide +kernel)
private theorem p130685251 : Nat.Prime 130685251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (163, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p1069 .nil))))) (by decide +kernel)
private theorem p6011521547 : Nat.Prime 6011521547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (130685251, 1)]) (.cons p2 (.cons p23 (.cons p130685251 .nil))) (by decide +kernel)
private theorem row19382 : Covered 19382 19383 :=
  one (certified_pair (j:=19382) (d:=393) p6011520761 p6011521547 (by decide +kernel))
private theorem p6012141391 : Nat.Prime 6012141391 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (53, 1), (719, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p719 (.cons p1753 .nil)))))) (by decide +kernel)
private theorem p6012141493 : Nat.Prime 6012141493 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (43, 1), (619, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p619 (.cons p2689 .nil)))))) (by decide +kernel)
private theorem row19383 : Covered 19383 19384 :=
  one (certified_pair (j:=19383) (d:=51) p6012141391 p6012141493 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p64709 : Nat.Prime 64709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (2311, 1)]) (.cons p2 (.cons p7 (.cons p2311 .nil))) (by decide +kernel)
private theorem p5953229 : Nat.Prime 5953229 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (64709, 1)]) (.cons p2 (.cons p23 (.cons p64709 .nil))) (by decide +kernel)
private theorem p6012761291 : Nat.Prime 6012761291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (101, 1), (5953229, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p5953229 .nil)))) (by decide +kernel)
private theorem p6012762233 : Nat.Prime 6012762233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (31, 1), (53, 1), (71, 1), (379, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p53 (.cons p71 (.cons p379 .nil)))))) (by decide +kernel)
private theorem row19384 : Covered 19384 19385 :=
  one (certified_pair (j:=19384) (d:=471) p6012761291 p6012762233 (by decide +kernel))
private theorem p32401 : Nat.Prime 32401 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p388813 : Nat.Prime 388813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (32401, 1)]) (.cons p2 (.cons p3 (.cons p32401 .nil))) (by decide +kernel)
private theorem p6013381859 : Nat.Prime 6013381859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (37, 1), (388813, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p37 (.cons p388813 .nil))))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p152531 : Nat.Prime 152531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (2179, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2179 .nil)))) (by decide +kernel)
private theorem p26845457 : Nat.Prime 26845457 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (152531, 1)]) (.cons p2 (.cons p11 (.cons p152531 .nil))) (by decide +kernel)
private theorem p6013382369 : Nat.Prime 6013382369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (26845457, 1)]) (.cons p2 (.cons p7 (.cons p26845457 .nil))) (by decide +kernel)
private theorem row19385 : Covered 19385 19386 :=
  one (certified_pair (j:=19385) (d:=255) p6013381859 p6013382369 (by decide +kernel))
private theorem p38551297 : Nat.Prime 38551297 :=
  certified_prime (a:=10) (f:=[(2, 8), (3, 1), (7, 1), (71, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p101 .nil))))) (by decide +kernel)
private theorem p6014002333 : Nat.Prime 6014002333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (38551297, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p38551297 .nil)))) (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p334111259 : Nat.Prime 334111259 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (37, 1), (53, 1), (6553, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p53 (.cons p6553 .nil))))) (by decide +kernel)
private theorem p6014002663 : Nat.Prime 6014002663 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (334111259, 1)]) (.cons p2 (.cons p3 (.cons p334111259 .nil))) (by decide +kernel)
private theorem row19386 : Covered 19386 19387 :=
  one (certified_pair (j:=19386) (d:=165) p6014002333 p6014002663 (by decide +kernel))
private theorem p84551 : Nat.Prime 84551 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (19, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2198327 : Nat.Prime 2198327 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (84551, 1)]) (.cons p2 (.cons p13 (.cons p84551 .nil))) (by decide +kernel)
private theorem p79139773 : Nat.Prime 79139773 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (2198327, 1)]) (.cons p2 (.cons p3 (.cons p2198327 .nil))) (by decide +kernel)
private theorem p6014622749 : Nat.Prime 6014622749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (79139773, 1)]) (.cons p2 (.cons p19 (.cons p79139773 .nil))) (by decide +kernel)
private theorem p330983 : Nat.Prime 330983 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (2267, 1)]) (.cons p2 (.cons p73 (.cons p2267 .nil))) (by decide +kernel)
private theorem p3007311539 : Nat.Prime 3007311539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (59, 1), (330983, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p59 (.cons p330983 .nil))))) (by decide +kernel)
private theorem p6014623079 : Nat.Prime 6014623079 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3007311539, 1)]) (.cons p2 (.cons p3007311539 .nil)) (by decide +kernel)
private theorem row19387 : Covered 19387 19388 :=
  one (certified_pair (j:=19387) (d:=165) p6014622749 p6014623079 (by decide +kernel))
private theorem p26449 : Nat.Prime 26449 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p56857 : Nat.Prime 56857 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p103 .nil)))) (by decide +kernel)
private theorem p6015243173 : Nat.Prime 6015243173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (26449, 1), (56857, 1)]) (.cons p2 (.cons p26449 (.cons p56857 .nil))) (by decide +kernel)
private theorem p6015243551 : Nat.Prime 6015243551 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (37, 1), (61, 1), (151, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p61 (.cons p151 (.cons p353 .nil)))))) (by decide +kernel)
private theorem row19388 : Covered 19388 19389 :=
  one (certified_pair (j:=19388) (d:=189) p6015243173 p6015243551 (by decide +kernel))
private theorem p1164511 : Nat.Prime 1164511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (19, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p227 .nil))))) (by decide +kernel)
private theorem p6015863827 : Nat.Prime 6015863827 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (1164511, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p1164511 .nil))))) (by decide +kernel)
private theorem p4651 : Nat.Prime 4651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p26947 : Nat.Prime 26947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (499, 1)]) (.cons p2 (.cons p3 (.cons p499 .nil))) (by decide +kernel)
private theorem p6015863857 : Nat.Prime 6015863857 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (4651, 1), (26947, 1)]) (.cons p2 (.cons p3 (.cons p4651 (.cons p26947 .nil)))) (by decide +kernel)
private theorem row19389 : Covered 19389 19390 :=
  one (certified_pair (j:=19389) (d:=15) p6015863827 p6015863857 (by decide +kernel))
private theorem p5785081 : Nat.Prime 5785081 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (71, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p71 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p752060531 : Nat.Prime 752060531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (5785081, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p5785081 .nil)))) (by decide +kernel)
private theorem p6016484249 : Nat.Prime 6016484249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (752060531, 1)]) (.cons p2 (.cons p752060531 .nil)) (by decide +kernel)
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3774457 : Nat.Prime 3774457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (7489, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7489 .nil)))) (by decide +kernel)
private theorem p6016484459 : Nat.Prime 6016484459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (797, 1), (3774457, 1)]) (.cons p2 (.cons p797 (.cons p3774457 .nil))) (by decide +kernel)
private theorem row19390 : Covered 19390 19391 :=
  one (certified_pair (j:=19390) (d:=105) p6016484249 p6016484459 (by decide +kernel))
private theorem p19381 : Nat.Prime 19381 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p3837439 : Nat.Prime 3837439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (19381, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19381 .nil)))) (by decide +kernel)
private theorem p107448293 : Nat.Prime 107448293 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (3837439, 1)]) (.cons p2 (.cons p7 (.cons p3837439 .nil))) (by decide +kernel)
private theorem p6017104409 : Nat.Prime 6017104409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (107448293, 1)]) (.cons p2 (.cons p7 (.cons p107448293 .nil))) (by decide +kernel)
private theorem p279709 : Nat.Prime 279709 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p163 .nil))))) (by decide +kernel)
private theorem p1118837 : Nat.Prime 1118837 :=
  certified_prime (a:=2) (f:=[(2, 2), (279709, 1)]) (.cons p2 (.cons p279709 .nil)) (by decide +kernel)
private theorem p6017105387 : Nat.Prime 6017105387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2689, 1), (1118837, 1)]) (.cons p2 (.cons p2689 (.cons p1118837 .nil))) (by decide +kernel)
private theorem row19391 : Covered 19391 19392 :=
  one (certified_pair (j:=19391) (d:=489) p6017104409 p6017105387 (by decide +kernel))
private theorem p35221 : Nat.Prime 35221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p587 .nil)))) (by decide +kernel)
private theorem p986189 : Nat.Prime 986189 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (35221, 1)]) (.cons p2 (.cons p7 (.cons p35221 .nil))) (by decide +kernel)
private theorem p6017725279 : Nat.Prime 6017725279 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (113, 1), (986189, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p986189 .nil)))) (by decide +kernel)
private theorem p28409 : Nat.Prime 28409 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p340909 : Nat.Prime 340909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (28409, 1)]) (.cons p2 (.cons p3 (.cons p28409 .nil))) (by decide +kernel)
private theorem p6017725669 : Nat.Prime 6017725669 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (1471, 1), (340909, 1)]) (.cons p2 (.cons p3 (.cons p1471 (.cons p340909 .nil)))) (by decide +kernel)
private theorem row19392 : Covered 19392 19393 :=
  one (certified_pair (j:=19392) (d:=195) p6017725279 p6017725669 (by decide +kernel))
private theorem p15313 : Nat.Prime 15313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p6018345887 : Nat.Prime 6018345887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (67, 1), (419, 1), (15313, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p419 (.cons p15313 .nil))))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p841021 : Nat.Prime 841021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (107, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p131 .nil))))) (by decide +kernel)
private theorem p6018346277 : Nat.Prime 6018346277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1789, 1), (841021, 1)]) (.cons p2 (.cons p1789 (.cons p841021 .nil))) (by decide +kernel)
private theorem row19393 : Covered 19393 19394 :=
  one (certified_pair (j:=19393) (d:=195) p6018345887 p6018346277 (by decide +kernel))
private theorem p1848577 : Nat.Prime 1848577 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 1), (29, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p83 .nil)))) (by decide +kernel)
private theorem p6018966713 : Nat.Prime 6018966713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (37, 1), (1848577, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1848577 .nil)))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p16063 : Nat.Prime 16063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2677, 1)]) (.cons p2 (.cons p3 (.cons p2677 .nil))) (by decide +kernel)
private theorem p6018966731 : Nat.Prime 6018966731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (53, 1), (101, 1), (16063, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p101 (.cons p16063 .nil)))))) (by decide +kernel)
private theorem row19394 : Covered 19394 19395 :=
  one (certified_pair (j:=19394) (d:=9) p6018966713 p6018966731 (by decide +kernel))
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p125408057 : Nat.Prime 125408057 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (233, 1), (3541, 1)]) (.cons p2 (.cons p19 (.cons p233 (.cons p3541 .nil)))) (by decide +kernel)
private theorem p6019586737 : Nat.Prime 6019586737 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (125408057, 1)]) (.cons p2 (.cons p3 (.cons p125408057 .nil))) (by decide +kernel)
private theorem p23887 : Nat.Prime 23887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p95549 : Nat.Prime 95549 :=
  certified_prime (a:=2) (f:=[(2, 2), (23887, 1)]) (.cons p2 (.cons p23887 .nil)) (by decide +kernel)
private theorem p5732941 : Nat.Prime 5732941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (95549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p95549 .nil)))) (by decide +kernel)
private theorem p6019588051 : Nat.Prime 6019588051 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (5732941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5732941 .nil))))) (by decide +kernel)
private theorem row19395 : Covered 19395 19396 :=
  one (certified_pair (j:=19395) (d:=657) p6019586737 p6019588051 (by decide +kernel))
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p39191 : Nat.Prime 39191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (3919, 1)]) (.cons p2 (.cons p5 (.cons p3919 .nil))) (by decide +kernel)
private theorem p177064939 : Nat.Prime 177064939 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (251, 1), (39191, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p39191 .nil)))) (by decide +kernel)
private theorem p6020207927 : Nat.Prime 6020207927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (177064939, 1)]) (.cons p2 (.cons p17 (.cons p177064939 .nil))) (by decide +kernel)
private theorem p93169 : Nat.Prime 93169 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (647, 1)]) (.cons p2 (.cons p3 (.cons p647 .nil))) (by decide +kernel)
private theorem p36708587 : Nat.Prime 36708587 :=
  certified_prime (a:=2) (f:=[(2, 1), (197, 1), (93169, 1)]) (.cons p2 (.cons p197 (.cons p93169 .nil))) (by decide +kernel)
private theorem p6020208269 : Nat.Prime 6020208269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (36708587, 1)]) (.cons p2 (.cons p41 (.cons p36708587 .nil))) (by decide +kernel)
private theorem row19396 : Covered 19396 19397 :=
  one (certified_pair (j:=19396) (d:=171) p6020207927 p6020208269 (by decide +kernel))
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1446619 : Nat.Prime 1446619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p523 .nil)))) (by decide +kernel)
private theorem p6020828279 : Nat.Prime 6020828279 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2081, 1), (1446619, 1)]) (.cons p2 (.cons p2081 (.cons p1446619 .nil))) (by decide +kernel)
private theorem p475729 : Nat.Prime 475729 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (11, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1902917 : Nat.Prime 1902917 :=
  certified_prime (a:=2) (f:=[(2, 2), (475729, 1)]) (.cons p2 (.cons p475729 .nil)) (by decide +kernel)
private theorem p6020829389 : Nat.Prime 6020829389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (113, 1), (1902917, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p1902917 .nil)))) (by decide +kernel)
private theorem row19397 : Covered 19397 19398 :=
  one (certified_pair (j:=19397) (d:=555) p6020828279 p6020829389 (by decide +kernel))
private theorem p16007 : Nat.Prime 16007 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (151, 1)]) (.cons p2 (.cons p53 (.cons p151 .nil))) (by decide +kernel)
private theorem p6021449233 : Nat.Prime 6021449233 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (461, 1), (16007, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p461 (.cons p16007 .nil))))) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6021449971 : Nat.Prime 6021449971 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (83, 1), (1033, 1), (2341, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p1033 (.cons p2341 .nil)))))) (by decide +kernel)
private theorem row19398 : Covered 19398 19399 :=
  one (certified_pair (j:=19398) (d:=369) p6021449233 p6021449971 (by decide +kernel))
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p50993 : Nat.Prime 50993 :=
  certified_prime (a:=3) (f:=[(2, 4), (3187, 1)]) (.cons p2 (.cons p3187 .nil)) (by decide +kernel)
private theorem p6221147 : Nat.Prime 6221147 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (50993, 1)]) (.cons p2 (.cons p61 (.cons p50993 .nil))) (by decide +kernel)
private theorem p6022070297 : Nat.Prime 6022070297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 2), (6221147, 1)]) (.cons p2 (.cons p11 (.cons p6221147 .nil))) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p23708939 : Nat.Prime 23708939 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (619, 1), (1741, 1)]) (.cons p2 (.cons p11 (.cons p619 (.cons p1741 .nil)))) (by decide +kernel)
private theorem p6022070507 : Nat.Prime 6022070507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (127, 1), (23708939, 1)]) (.cons p2 (.cons p127 (.cons p23708939 .nil))) (by decide +kernel)
private theorem row19399 : Covered 19399 19400 :=
  one (certified_pair (j:=19399) (d:=105) p6022070297 p6022070507 (by decide +kernel))
private theorem p6022690907 : Nat.Prime 6022690907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (227, 1), (349, 1), (38011, 1)]) (.cons p2 (.cons p227 (.cons p349 (.cons p38011 .nil)))) (by decide +kernel)
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p40993 : Nat.Prime 40993 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p6022691561 : Nat.Prime 6022691561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (3673, 1), (40993, 1)]) (.cons p2 (.cons p5 (.cons p3673 (.cons p40993 .nil)))) (by decide +kernel)
private theorem row19400 : Covered 19400 19401 :=
  one (certified_pair (j:=19400) (d:=327) p6022690907 p6022691561 (by decide +kernel))
private theorem p777001 : Nat.Prime 777001 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 3), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p6023311753 : Nat.Prime 6023311753 :=
  certified_prime_with_fuel (fuel:=33) (a:=20) (f:=[(2, 3), (3, 1), (17, 1), (19, 1), (777001, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p777001 .nil))))) (by decide +kernel)
private theorem p44263 : Nat.Prime 44263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2459, 1)]) (.cons p2 (.cons p3 (.cons p2459 .nil))) (by decide +kernel)
private theorem p1770521 : Nat.Prime 1770521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (44263, 1)]) (.cons p2 (.cons p5 (.cons p44263 .nil))) (by decide +kernel)
private theorem p6023312443 : Nat.Prime 6023312443 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (7, 1), (1770521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1770521 .nil)))) (by decide +kernel)
private theorem row19401 : Covered 19401 19402 :=
  one (certified_pair (j:=19401) (d:=345) p6023311753 p6023312443 (by decide +kernel))
private theorem p150598309 : Nat.Prime 150598309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (163, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p163 (.cons p647 .nil)))))) (by decide +kernel)
private theorem p6023932361 : Nat.Prime 6023932361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (150598309, 1)]) (.cons p2 (.cons p5 (.cons p150598309 .nil))) (by decide +kernel)
private theorem p6023933627 : Nat.Prime 6023933627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (631, 1), (1433, 1), (3331, 1)]) (.cons p2 (.cons p631 (.cons p1433 (.cons p3331 .nil)))) (by decide +kernel)
private theorem row19402 : Covered 19402 19403 :=
  one (certified_pair (j:=19402) (d:=633) p6023932361 p6023933627 (by decide +kernel))
private theorem p39161 : Nat.Prime 39161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p234967 : Nat.Prime 234967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (39161, 1)]) (.cons p2 (.cons p3 (.cons p39161 .nil))) (by decide +kernel)
private theorem p3012276941 : Nat.Prime 3012276941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (641, 1), (234967, 1)]) (.cons p2 (.cons p5 (.cons p641 (.cons p234967 .nil)))) (by decide +kernel)
private theorem p6024553883 : Nat.Prime 6024553883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3012276941, 1)]) (.cons p2 (.cons p3012276941 .nil)) (by decide +kernel)
private theorem p179089 : Nat.Prime 179089 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p6024553961 : Nat.Prime 6024553961 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (29, 2), (179089, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p179089 .nil)))) (by decide +kernel)
private theorem row19403 : Covered 19403 19404 :=
  one (certified_pair (j:=19403) (d:=39) p6024553883 p6024553961 (by decide +kernel))
private theorem p1217207 : Nat.Prime 1217207 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (47, 1), (563, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p563 .nil)))) (by decide +kernel)
private theorem p6025174651 : Nat.Prime 6025174651 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (1217207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1217207 .nil))))) (by decide +kernel)
private theorem p6469 : Nat.Prime 6469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p22822633 : Nat.Prime 22822633 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 2), (7, 2), (6469, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6469 .nil)))) (by decide +kernel)
private theorem p6025175113 : Nat.Prime 6025175113 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (22822633, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p22822633 .nil)))) (by decide +kernel)
private theorem row19404 : Covered 19404 19405 :=
  one (certified_pair (j:=19404) (d:=231) p6025174651 p6025175113 (by decide +kernel))
private theorem p219647 : Nat.Prime 219647 :=
  certified_prime (a:=15) (f:=[(2, 1), (7, 1), (29, 1), (541, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p541 .nil)))) (by decide +kernel)
private theorem p6025795799 : Nat.Prime 6025795799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (29, 1), (43, 1), (219647, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p43 (.cons p219647 .nil))))) (by decide +kernel)
private theorem p1506448987 : Nat.Prime 1506448987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (137, 1), (11383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p137 (.cons p11383 .nil)))))) (by decide +kernel)
private theorem p6025795949 : Nat.Prime 6025795949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1506448987, 1)]) (.cons p2 (.cons p1506448987 .nil)) (by decide +kernel)
private theorem row19405 : Covered 19405 19406 :=
  one (certified_pair (j:=19405) (d:=75) p6025795799 p6025795949 (by decide +kernel))
private theorem p8999 : Nat.Prime 8999 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (409, 1)]) (.cons p2 (.cons p11 (.cons p409 .nil))) (by decide +kernel)
private theorem p161983 : Nat.Prime 161983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (8999, 1)]) (.cons p2 (.cons p3 (.cons p8999 .nil))) (by decide +kernel)
private theorem p6026415533 : Nat.Prime 6026415533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (71, 1), (131, 1), (161983, 1)]) (.cons p2 (.cons p71 (.cons p131 (.cons p161983 .nil)))) (by decide +kernel)
private theorem p461653 : Nat.Prime 461653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p73 .nil))))) (by decide +kernel)
private theorem p6026418263 : Nat.Prime 6026418263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (61, 1), (107, 1), (461653, 1)]) (.cons p2 (.cons p61 (.cons p107 (.cons p461653 .nil)))) (by decide +kernel)
private theorem row19406 : Covered 19406 19407 :=
  one (certified_pair (j:=19406) (d:=1365) p6026415533 p6026418263 (by decide +kernel))
private theorem p91318751 : Nat.Prime 91318751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 5), (19, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p769 .nil)))) (by decide +kernel)
private theorem p6027037567 : Nat.Prime 6027037567 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (91318751, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p91318751 .nil)))) (by decide +kernel)
private theorem p1860197 : Nat.Prime 1860197 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (83, 1), (431, 1)]) (.cons p2 (.cons p13 (.cons p83 (.cons p431 .nil)))) (by decide +kernel)
private theorem p100450639 : Nat.Prime 100450639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (1860197, 1)]) (.cons p2 (.cons p3 (.cons p1860197 .nil))) (by decide +kernel)
private theorem p6027038341 : Nat.Prime 6027038341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (100450639, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p100450639 .nil)))) (by decide +kernel)
private theorem row19407 : Covered 19407 19408 :=
  one (certified_pair (j:=19407) (d:=387) p6027037567 p6027038341 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p56267 : Nat.Prime 56267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4019, 1)]) (.cons p2 (.cons p7 (.cons p4019 .nil))) (by decide +kernel)
private theorem p6027658643 : Nat.Prime 6027658643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (1847, 1), (56267, 1)]) (.cons p2 (.cons p29 (.cons p1847 (.cons p56267 .nil)))) (by decide +kernel)
private theorem p13457 : Nat.Prime 13457 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 2)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p6027659441 : Nat.Prime 6027659441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (509, 1), (13457, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p509 (.cons p13457 .nil))))) (by decide +kernel)
private theorem row19408 : Covered 19408 19409 :=
  one (certified_pair (j:=19408) (d:=399) p6027658643 p6027659441 (by decide +kernel))
private theorem p9274277 : Nat.Prime 9274277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (131, 1), (1609, 1)]) (.cons p2 (.cons p11 (.cons p131 (.cons p1609 .nil)))) (by decide +kernel)
private theorem p6028280051 : Nat.Prime 6028280051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (9274277, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p9274277 .nil)))) (by decide +kernel)
private theorem p33577 : Nat.Prime 33577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1399, 1)]) (.cons p2 (.cons p3 (.cons p1399 .nil))) (by decide +kernel)
private theorem p6028280273 : Nat.Prime 6028280273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 2), (229, 1), (33577, 1)]) (.cons p2 (.cons p7 (.cons p229 (.cons p33577 .nil)))) (by decide +kernel)
private theorem row19409 : Covered 19409 19410 :=
  one (certified_pair (j:=19409) (d:=111) p6028280051 p6028280273 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p6028901287 : Nat.Prime 6028901287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (37, 1), (1163, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p1163 (.cons p1229 .nil)))))) (by decide +kernel)
private theorem p1304957 : Nat.Prime 1304957 :=
  certified_prime (a:=2) (f:=[(2, 2), (311, 1), (1049, 1)]) (.cons p2 (.cons p311 (.cons p1049 .nil))) (by decide +kernel)
private theorem p6028901341 : Nat.Prime 6028901341 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (1304957, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p1304957 .nil)))))) (by decide +kernel)
private theorem row19410 : Covered 19410 19411 :=
  one (certified_pair (j:=19410) (d:=27) p6028901287 p6028901341 (by decide +kernel))
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p33151 : Nat.Prime 33151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p331511 : Nat.Prime 331511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (33151, 1)]) (.cons p2 (.cons p5 (.cons p33151 .nil))) (by decide +kernel)
private theorem p6029522069 : Nat.Prime 6029522069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (4547, 1), (331511, 1)]) (.cons p2 (.cons p4547 (.cons p331511 .nil))) (by decide +kernel)
private theorem p430680209 : Nat.Prime 430680209 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (641, 1), (857, 1)]) (.cons p2 (.cons p7 (.cons p641 (.cons p857 .nil)))) (by decide +kernel)
private theorem p6029522927 : Nat.Prime 6029522927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (430680209, 1)]) (.cons p2 (.cons p7 (.cons p430680209 .nil))) (by decide +kernel)
private theorem row19411 : Covered 19411 19412 :=
  one (certified_pair (j:=19411) (d:=429) p6029522069 p6029522927 (by decide +kernel))
private theorem p9293 : Nat.Prime 9293 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (101, 1)]) (.cons p2 (.cons p23 (.cons p101 .nil))) (by decide +kernel)
private theorem p18587 : Nat.Prime 18587 :=
  certified_prime (a:=2) (f:=[(2, 1), (9293, 1)]) (.cons p2 (.cons p9293 .nil)) (by decide +kernel)
private theorem p6030143237 : Nat.Prime 6030143237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (367, 1), (18587, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p367 (.cons p18587 .nil))))) (by decide +kernel)
private theorem p6030144191 : Nat.Prime 6030144191 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (37, 1), (283, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p37 (.cons p283 (.cons p433 .nil))))))) (by decide +kernel)
private theorem row19412 : Covered 19412 19413 :=
  one (certified_pair (j:=19412) (d:=477) p6030143237 p6030144191 (by decide +kernel))
private theorem p3589741 : Nat.Prime 3589741 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (5, 1), (7, 2), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p6030764881 : Nat.Prime 6030764881 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (3589741, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3589741 .nil))))) (by decide +kernel)
private theorem p12723133 : Nat.Prime 12723133 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (743, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p743 (.cons p1427 .nil)))) (by decide +kernel)
private theorem p6030765043 : Nat.Prime 6030765043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (12723133, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p12723133 .nil)))) (by decide +kernel)
private theorem row19413 : Covered 19413 19414 :=
  one (certified_pair (j:=19413) (d:=81) p6030764881 p6030765043 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p37696163 : Nat.Prime 37696163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (47, 1), (59, 1), (971, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p59 (.cons p971 .nil))))) (by decide +kernel)
private theorem p75392327 : Nat.Prime 75392327 :=
  certified_prime (a:=5) (f:=[(2, 1), (37696163, 1)]) (.cons p2 (.cons p37696163 .nil)) (by decide +kernel)
private theorem p6031386161 : Nat.Prime 6031386161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (75392327, 1)]) (.cons p2 (.cons p5 (.cons p75392327 .nil))) (by decide +kernel)
private theorem p231976397 : Nat.Prime 231976397 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (47, 1), (101, 1), (643, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p101 (.cons p643 .nil))))) (by decide +kernel)
private theorem p6031386323 : Nat.Prime 6031386323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (231976397, 1)]) (.cons p2 (.cons p13 (.cons p231976397 .nil))) (by decide +kernel)
private theorem row19414 : Covered 19414 19415 :=
  one (certified_pair (j:=19414) (d:=81) p6031386161 p6031386323 (by decide +kernel))
private theorem p6732151 : Nat.Prime 6732151 :=
  certified_prime (a:=31) (f:=[(2, 1), (3, 1), (5, 2), (37, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p1213 .nil))))) (by decide +kernel)
private theorem p3016003649 : Nat.Prime 3016003649 :=
  certified_prime (a:=6) (f:=[(2, 6), (7, 1), (6732151, 1)]) (.cons p2 (.cons p7 (.cons p6732151 .nil))) (by decide +kernel)
private theorem p6032007299 : Nat.Prime 6032007299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3016003649, 1)]) (.cons p2 (.cons p3016003649 .nil)) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p94439 : Nat.Prime 94439 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (2053, 1)]) (.cons p2 (.cons p23 (.cons p2053 .nil))) (by decide +kernel)
private theorem p6032007809 : Nat.Prime 6032007809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (499, 1), (94439, 1)]) (.cons p2 (.cons p499 (.cons p94439 .nil))) (by decide +kernel)
private theorem row19415 : Covered 19415 19416 :=
  one (certified_pair (j:=19415) (d:=255) p6032007299 p6032007809 (by decide +kernel))
private theorem p144709 : Nat.Prime 144709 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (31, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p389 .nil)))) (by decide +kernel)
private theorem p167573023 : Nat.Prime 167573023 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (193, 1), (144709, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p144709 .nil)))) (by decide +kernel)
private theorem p6032628829 : Nat.Prime 6032628829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (167573023, 1)]) (.cons p2 (.cons p3 (.cons p167573023 .nil))) (by decide +kernel)
private theorem p48673 : Nat.Prime 48673 :=
  certified_prime (a:=15) (f:=[(2, 5), (3, 2), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p6032628967 : Nat.Prime 6032628967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (227, 1), (48673, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p227 (.cons p48673 .nil)))))) (by decide +kernel)
private theorem row19416 : Covered 19416 19417 :=
  one (certified_pair (j:=19416) (d:=69) p6032628829 p6032628967 (by decide +kernel))
private theorem p7393 : Nat.Prime 7393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p204019 : Nat.Prime 204019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p919 .nil)))) (by decide +kernel)
private theorem p6033249869 : Nat.Prime 6033249869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7393, 1), (204019, 1)]) (.cons p2 (.cons p7393 (.cons p204019 .nil))) (by decide +kernel)
private theorem p39511 : Nat.Prime 39511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p439 .nil)))) (by decide +kernel)
private theorem p6033250679 : Nat.Prime 6033250679 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (839, 1), (39511, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p839 (.cons p39511 .nil))))) (by decide +kernel)
private theorem row19417 : Covered 19417 19418 :=
  one (certified_pair (j:=19417) (d:=405) p6033249869 p6033250679 (by decide +kernel))
private theorem p11471 : Nat.Prime 11471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p22943 : Nat.Prime 22943 :=
  certified_prime (a:=5) (f:=[(2, 1), (11471, 1)]) (.cons p2 (.cons p11471 .nil)) (by decide +kernel)
private theorem p5479 : Nat.Prime 5479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p131497 : Nat.Prime 131497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (5479, 1)]) (.cons p2 (.cons p3 (.cons p5479 .nil))) (by decide +kernel)
private theorem p6033871343 : Nat.Prime 6033871343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (22943, 1), (131497, 1)]) (.cons p2 (.cons p22943 (.cons p131497 .nil))) (by decide +kernel)
private theorem p21377 : Nat.Prime 21377 :=
  certified_prime (a:=3) (f:=[(2, 7), (167, 1)]) (.cons p2 (.cons p167 .nil)) (by decide +kernel)
private theorem p6033872021 : Nat.Prime 6033872021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (1283, 1), (21377, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1283 (.cons p21377 .nil))))) (by decide +kernel)
private theorem row19418 : Covered 19418 19419 :=
  one (certified_pair (j:=19418) (d:=339) p6033871343 p6033872021 (by decide +kernel))
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p303119 : Nat.Prime 303119 :=
  certified_prime (a:=11) (f:=[(2, 1), (31, 1), (4889, 1)]) (.cons p2 (.cons p31 (.cons p4889 .nil))) (by decide +kernel)
private theorem p6034493053 : Nat.Prime 6034493053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (79, 1), (303119, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p303119 .nil))))) (by decide +kernel)
private theorem p188519 : Nat.Prime 188519 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 2), (19, 1), (41, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6034493191 : Nat.Prime 6034493191 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (97, 1), (188519, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p97 (.cons p188519 .nil)))))) (by decide +kernel)
private theorem row19419 : Covered 19419 19420 :=
  one (certified_pair (j:=19419) (d:=69) p6034493053 p6034493191 (by decide +kernel))
private theorem p11939 : Nat.Prime 11939 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (127, 1)]) (.cons p2 (.cons p47 (.cons p127 .nil))) (by decide +kernel)
private theorem p23879 : Nat.Prime 23879 :=
  certified_prime (a:=7) (f:=[(2, 1), (11939, 1)]) (.cons p2 (.cons p11939 .nil)) (by decide +kernel)
private theorem p191033 : Nat.Prime 191033 :=
  certified_prime (a:=3) (f:=[(2, 3), (23879, 1)]) (.cons p2 (.cons p23879 .nil)) (by decide +kernel)
private theorem p6035114537 : Nat.Prime 6035114537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (359, 1), (191033, 1)]) (.cons p2 (.cons p11 (.cons p359 (.cons p191033 .nil)))) (by decide +kernel)
private theorem p7993 : Nat.Prime 7993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p15101 : Nat.Prime 15101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p6035114651 : Nat.Prime 6035114651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (7993, 1), (15101, 1)]) (.cons p2 (.cons p5 (.cons p7993 (.cons p15101 .nil)))) (by decide +kernel)
private theorem row19420 : Covered 19420 19421 :=
  one (certified_pair (j:=19420) (d:=57) p6035114537 p6035114651 (by decide +kernel))
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p4145423 : Nat.Prime 4145423 :=
  certified_prime (a:=5) (f:=[(2, 1), (349, 1), (5939, 1)]) (.cons p2 (.cons p349 (.cons p5939 .nil))) (by decide +kernel)
private theorem p431123993 : Nat.Prime 431123993 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (4145423, 1)]) (.cons p2 (.cons p13 (.cons p4145423 .nil))) (by decide +kernel)
private theorem p6035735903 : Nat.Prime 6035735903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (431123993, 1)]) (.cons p2 (.cons p7 (.cons p431123993 .nil))) (by decide +kernel)
private theorem p113899 : Nat.Prime 113899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p463 .nil)))) (by decide +kernel)
private theorem p15718063 : Nat.Prime 15718063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (113899, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p113899 .nil)))) (by decide +kernel)
private theorem p62872253 : Nat.Prime 62872253 :=
  certified_prime (a:=2) (f:=[(2, 2), (15718063, 1)]) (.cons p2 (.cons p15718063 .nil)) (by decide +kernel)
private theorem p1508934073 : Nat.Prime 1508934073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (62872253, 1)]) (.cons p2 (.cons p3 (.cons p62872253 .nil))) (by decide +kernel)
private theorem p6035736293 : Nat.Prime 6035736293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1508934073, 1)]) (.cons p2 (.cons p1508934073 .nil)) (by decide +kernel)
private theorem row19421 : Covered 19421 19422 :=
  one (certified_pair (j:=19421) (d:=195) p6035735903 p6035736293 (by decide +kernel))
private theorem p6036357601 : Nat.Prime 6036357601 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 5), (3, 3), (5, 2), (7, 1), (13, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p37 (.cons p83 .nil))))))) (by decide +kernel)
private theorem p320401 : Nat.Prime 320401 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (5, 2), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p3204011 : Nat.Prime 3204011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (320401, 1)]) (.cons p2 (.cons p5 (.cons p320401 .nil))) (by decide +kernel)
private theorem p6408023 : Nat.Prime 6408023 :=
  certified_prime (a:=5) (f:=[(2, 1), (3204011, 1)]) (.cons p2 (.cons p3204011 .nil)) (by decide +kernel)
private theorem p6036357667 : Nat.Prime 6036357667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (157, 1), (6408023, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p6408023 .nil)))) (by decide +kernel)
private theorem row19422 : Covered 19422 19423 :=
  one (certified_pair (j:=19422) (d:=33) p6036357601 p6036357667 (by decide +kernel))
private theorem p1546357 : Nat.Prime 1546357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (41, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p449 .nil))))) (by decide +kernel)
private theorem p6185429 : Nat.Prime 6185429 :=
  certified_prime (a:=2) (f:=[(2, 2), (1546357, 1)]) (.cons p2 (.cons p1546357 .nil)) (by decide +kernel)
private theorem p754622339 : Nat.Prime 754622339 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (6185429, 1)]) (.cons p2 (.cons p61 (.cons p6185429 .nil))) (by decide +kernel)
private theorem p6036978713 : Nat.Prime 6036978713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (754622339, 1)]) (.cons p2 (.cons p754622339 .nil)) (by decide +kernel)
private theorem p14373761 : Nat.Prime 14373761 :=
  certified_prime (a:=15) (f:=[(2, 7), (5, 1), (37, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p607 .nil)))) (by decide +kernel)
private theorem p86242567 : Nat.Prime 86242567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14373761, 1)]) (.cons p2 (.cons p3 (.cons p14373761 .nil))) (by decide +kernel)
private theorem p6036979691 : Nat.Prime 6036979691 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (86242567, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p86242567 .nil)))) (by decide +kernel)
private theorem row19423 : Covered 19423 19424 :=
  one (certified_pair (j:=19423) (d:=489) p6036978713 p6036979691 (by decide +kernel))
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p46443079 : Nat.Prime 46443079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (41, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p1907 .nil))))) (by decide +kernel)
private theorem p6037600271 : Nat.Prime 6037600271 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (13, 1), (46443079, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p46443079 .nil)))) (by decide +kernel)
private theorem p359981 : Nat.Prime 359981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p439 .nil)))) (by decide +kernel)
private theorem p6037601333 : Nat.Prime 6037601333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (599, 1), (359981, 1)]) (.cons p2 (.cons p7 (.cons p599 (.cons p359981 .nil)))) (by decide +kernel)
private theorem row19424 : Covered 19424 19425 :=
  one (certified_pair (j:=19424) (d:=531) p6037600271 p6037601333 (by decide +kernel))
private theorem p3709 : Nat.Prime 3709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p7537 : Nat.Prime 7537 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p6038222329 : Nat.Prime 6038222329 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 3), (3709, 1), (7537, 1)]) (.cons p2 (.cons p3 (.cons p3709 (.cons p7537 .nil)))) (by decide +kernel)
private theorem p1006370423 : Nat.Prime 1006370423 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (2477, 1), (6553, 1)]) (.cons p2 (.cons p31 (.cons p2477 (.cons p6553 .nil)))) (by decide +kernel)
private theorem p6038222539 : Nat.Prime 6038222539 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (1006370423, 1)]) (.cons p2 (.cons p3 (.cons p1006370423 .nil))) (by decide +kernel)
private theorem row19425 : Covered 19425 19426 :=
  one (certified_pair (j:=19425) (d:=105) p6038222329 p6038222539 (by decide +kernel))
private theorem p10247 : Nat.Prime 10247 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (109, 1)]) (.cons p2 (.cons p47 (.cons p109 .nil))) (by decide +kernel)
private theorem p36833 : Nat.Prime 36833 :=
  certified_prime (a:=3) (f:=[(2, 5), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p6038844017 : Nat.Prime 6038844017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (10247, 1), (36833, 1)]) (.cons p2 (.cons p10247 (.cons p36833 .nil))) (by decide +kernel)
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p3019422089 : Nat.Prime 3019422089 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (19, 1), (283, 1), (4129, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p283 (.cons p4129 .nil))))) (by decide +kernel)
private theorem p6038844179 : Nat.Prime 6038844179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3019422089, 1)]) (.cons p2 (.cons p3019422089 .nil)) (by decide +kernel)
private theorem row19426 : Covered 19426 19427 :=
  one (certified_pair (j:=19426) (d:=81) p6038844017 p6038844179 (by decide +kernel))
private theorem p75493321 : Nat.Prime 75493321 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (37, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p347 .nil)))))) (by decide +kernel)
private theorem p754933211 : Nat.Prime 754933211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (75493321, 1)]) (.cons p2 (.cons p5 (.cons p75493321 .nil))) (by decide +kernel)
private theorem p6039465689 : Nat.Prime 6039465689 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (754933211, 1)]) (.cons p2 (.cons p754933211 .nil)) (by decide +kernel)
private theorem p387493 : Nat.Prime 387493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p659 .nil)))) (by decide +kernel)
private theorem p6039465899 : Nat.Prime 6039465899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7793, 1), (387493, 1)]) (.cons p2 (.cons p7793 (.cons p387493 .nil))) (by decide +kernel)
private theorem row19427 : Covered 19427 19428 :=
  one (certified_pair (j:=19427) (d:=105) p6039465689 p6039465899 (by decide +kernel))
private theorem p6040087483 : Nat.Prime 6040087483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (719, 1), (9791, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p719 (.cons p9791 .nil)))))) (by decide +kernel)
private theorem p6040087561 : Nat.Prime 6040087561 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (977, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p977 (.cons p1321 .nil)))))) (by decide +kernel)
private theorem row19428 : Covered 19428 19429 :=
  one (certified_pair (j:=19428) (d:=39) p6040087483 p6040087561 (by decide +kernel))
private theorem p6040709027 : Nat.Prime 6040709027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (19, 2), (53, 1), (113, 1), (127, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p53 (.cons p113 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p11411 : Nat.Prime 11411 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p6040709537 : Nat.Prime 6040709537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (71, 1), (233, 1), (11411, 1)]) (.cons p2 (.cons p71 (.cons p233 (.cons p11411 .nil)))) (by decide +kernel)
private theorem row19429 : Covered 19429 19430 :=
  one (certified_pair (j:=19429) (d:=255) p6040709027 p6040709537 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p6041330909 : Nat.Prime 6041330909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (179, 1), (2503, 1), (3371, 1)]) (.cons p2 (.cons p179 (.cons p2503 (.cons p3371 .nil)))) (by decide +kernel)
private theorem p700363 : Nat.Prime 700363 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p73 .nil))))) (by decide +kernel)
private theorem p6041331239 : Nat.Prime 6041331239 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (19, 1), (227, 1), (700363, 1)]) (.cons p2 (.cons p19 (.cons p227 (.cons p700363 .nil)))) (by decide +kernel)
private theorem row19430 : Covered 19430 19431 :=
  one (certified_pair (j:=19430) (d:=165) p6041330909 p6041331239 (by decide +kernel))
private theorem p8991001 : Nat.Prime 8991001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p6041952673 : Nat.Prime 6041952673 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (8991001, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8991001 .nil)))) (by decide +kernel)
private theorem p140779 : Nat.Prime 140779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6041953123 : Nat.Prime 6041953123 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (311, 1), (140779, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p311 (.cons p140779 .nil))))) (by decide +kernel)
private theorem row19431 : Covered 19431 19432 :=
  one (certified_pair (j:=19431) (d:=225) p6041952673 p6041953123 (by decide +kernel))
private theorem p6971 : Nat.Prime 6971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6042574337 : Nat.Prime 6042574337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 9), (1693, 1), (6971, 1)]) (.cons p2 (.cons p1693 (.cons p6971 .nil))) (by decide +kernel)
private theorem p12377 : Nat.Prime 12377 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p48821 : Nat.Prime 48821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2441, 1)]) (.cons p2 (.cons p5 (.cons p2441 .nil))) (by decide +kernel)
private theorem p6042575171 : Nat.Prime 6042575171 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (12377, 1), (48821, 1)]) (.cons p2 (.cons p5 (.cons p12377 (.cons p48821 .nil)))) (by decide +kernel)
private theorem row19432 : Covered 19432 19433 :=
  one (certified_pair (j:=19432) (d:=417) p6042574337 p6042575171 (by decide +kernel))
private theorem p414031 : Nat.Prime 414031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p373 .nil))))) (by decide +kernel)
private theorem p6043196477 : Nat.Prime 6043196477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (89, 1), (414031, 1)]) (.cons p2 (.cons p41 (.cons p89 (.cons p414031 .nil)))) (by decide +kernel)
private theorem p26993 : Nat.Prime 26993 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p241 .nil))) (by decide +kernel)
private theorem p53987 : Nat.Prime 53987 :=
  certified_prime (a:=2) (f:=[(2, 1), (26993, 1)]) (.cons p2 (.cons p26993 .nil)) (by decide +kernel)
private theorem p6043196807 : Nat.Prime 6043196807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (97, 1), (577, 1), (53987, 1)]) (.cons p2 (.cons p97 (.cons p577 (.cons p53987 .nil)))) (by decide +kernel)
private theorem row19433 : Covered 19433 19434 :=
  one (certified_pair (j:=19433) (d:=165) p6043196477 p6043196807 (by decide +kernel))
private theorem p3597511 : Nat.Prime 3597511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (37, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p463 .nil)))))) (by decide +kernel)
private theorem p6043818481 : Nat.Prime 6043818481 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (3597511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3597511 .nil))))) (by decide +kernel)
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p21283 : Nat.Prime 21283 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (3547, 1)]) (.cons p2 (.cons p3 (.cons p3547 .nil))) (by decide +kernel)
private theorem p6043818643 : Nat.Prime 6043818643 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (47, 1), (53, 1), (21283, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 (.cons p53 (.cons p21283 .nil)))))) (by decide +kernel)
private theorem row19434 : Covered 19434 19435 :=
  one (certified_pair (j:=19434) (d:=81) p6043818481 p6043818643 (by decide +kernel))
private theorem p38393 : Nat.Prime 38393 :=
  certified_prime (a:=3) (f:=[(2, 3), (4799, 1)]) (.cons p2 (.cons p4799 .nil)) (by decide +kernel)
private theorem p39359 : Nat.Prime 39359 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (1789, 1)]) (.cons p2 (.cons p11 (.cons p1789 .nil))) (by decide +kernel)
private theorem p6044440349 : Nat.Prime 6044440349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (38393, 1), (39359, 1)]) (.cons p2 (.cons p38393 (.cons p39359 .nil))) (by decide +kernel)
private theorem p177777667 : Nat.Prime 177777667 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (11, 1), (67, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p1489 .nil))))) (by decide +kernel)
private theorem p6044440679 : Nat.Prime 6044440679 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (177777667, 1)]) (.cons p2 (.cons p17 (.cons p177777667 .nil))) (by decide +kernel)
private theorem row19435 : Covered 19435 19436 :=
  one (certified_pair (j:=19435) (d:=165) p6044440349 p6044440679 (by decide +kernel))
private theorem p26893 : Nat.Prime 26893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p6045062327 : Nat.Prime 6045062327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (167, 1), (673, 1), (26893, 1)]) (.cons p2 (.cons p167 (.cons p673 (.cons p26893 .nil)))) (by decide +kernel)
private theorem p21157 : Nat.Prime 21157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p6045062669 : Nat.Prime 6045062669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (1171, 1), (21157, 1)]) (.cons p2 (.cons p61 (.cons p1171 (.cons p21157 .nil)))) (by decide +kernel)
private theorem row19436 : Covered 19436 19437 :=
  one (certified_pair (j:=19436) (d:=171) p6045062327 p6045062669 (by decide +kernel))
private theorem p5749 : Nat.Prime 5749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p103483 : Nat.Prime 103483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5749, 1)]) (.cons p2 (.cons p3 (.cons p5749 .nil))) (by decide +kernel)
private theorem p6045683827 : Nat.Prime 6045683827 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (107, 1), (103483, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p107 (.cons p103483 .nil)))))) (by decide +kernel)
private theorem p35731 : Nat.Prime 35731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p397 .nil)))) (by decide +kernel)
private theorem p6045685201 : Nat.Prime 6045685201 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 2), (5, 2), (47, 1), (35731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p35731 .nil))))) (by decide +kernel)
private theorem row19437 : Covered 19437 19438 :=
  one (certified_pair (j:=19437) (d:=687) p6045683827 p6045685201 (by decide +kernel))
private theorem p36791 : Nat.Prime 36791 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p283 .nil)))) (by decide +kernel)
private theorem p82171 : Nat.Prime 82171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p83 .nil))))) (by decide +kernel)
private theorem p6046306523 : Nat.Prime 6046306523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (36791, 1), (82171, 1)]) (.cons p2 (.cons p36791 (.cons p82171 .nil))) (by decide +kernel)
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p8819 : Nat.Prime 8819 :=
  certified_prime (a:=2) (f:=[(2, 1), (4409, 1)]) (.cons p2 (.cons p4409 .nil)) (by decide +kernel)
private theorem p30231533 : Nat.Prime 30231533 :=
  certified_prime (a:=2) (f:=[(2, 2), (857, 1), (8819, 1)]) (.cons p2 (.cons p857 (.cons p8819 .nil))) (by decide +kernel)
private theorem p6046306601 : Nat.Prime 6046306601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (30231533, 1)]) (.cons p2 (.cons p5 (.cons p30231533 .nil))) (by decide +kernel)
private theorem row19438 : Covered 19438 19439 :=
  one (certified_pair (j:=19438) (d:=39) p6046306523 p6046306601 (by decide +kernel))
private theorem p18779281 : Nat.Prime 18779281 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 2), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p463 .nil))))) (by decide +kernel)
private theorem p6046928483 : Nat.Prime 6046928483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (18779281, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p18779281 .nil)))) (by decide +kernel)
private theorem p687151 : Nat.Prime 687151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 2), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p509 .nil)))) (by decide +kernel)
private theorem p6046928801 : Nat.Prime 6046928801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 2), (11, 1), (687151, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p687151 .nil)))) (by decide +kernel)
private theorem row19439 : Covered 19439 19440 :=
  one (certified_pair (j:=19439) (d:=159) p6046928483 p6046928801 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p6047550541 : Nat.Prime 6047550541 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (653, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p653 (.cons p2237 .nil)))))) (by decide +kernel)
private theorem p5826157 : Nat.Prime 5826157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p1613 .nil))))) (by decide +kernel)
private theorem p6047550967 : Nat.Prime 6047550967 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (173, 1), (5826157, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p5826157 .nil)))) (by decide +kernel)
private theorem row19440 : Covered 19440 19441 :=
  one (certified_pair (j:=19440) (d:=213) p6047550541 p6047550967 (by decide +kernel))
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p368881 : Nat.Prime 368881 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p53 .nil))))) (by decide +kernel)
private theorem p6048172877 : Nat.Prime 6048172877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (4099, 1), (368881, 1)]) (.cons p2 (.cons p4099 (.cons p368881 .nil))) (by decide +kernel)
private theorem p283579 : Nat.Prime 283579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p313 .nil)))) (by decide +kernel)
private theorem p1512043229 : Nat.Prime 1512043229 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1), (283579, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p283579 .nil)))) (by decide +kernel)
private theorem p3024086459 : Nat.Prime 3024086459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1512043229, 1)]) (.cons p2 (.cons p1512043229 .nil)) (by decide +kernel)
private theorem p6048172919 : Nat.Prime 6048172919 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3024086459, 1)]) (.cons p2 (.cons p3024086459 .nil)) (by decide +kernel)
private theorem row19441 : Covered 19441 19442 :=
  one (certified_pair (j:=19441) (d:=21) p6048172877 p6048172919 (by decide +kernel))
private theorem p181297 : Nat.Prime 181297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (1259, 1)]) (.cons p2 (.cons p3 (.cons p1259 .nil))) (by decide +kernel)
private theorem p6048793109 : Nat.Prime 6048793109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (439, 1), (181297, 1)]) (.cons p2 (.cons p19 (.cons p439 (.cons p181297 .nil)))) (by decide +kernel)
private theorem p57064123 : Nat.Prime 57064123 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (941, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p941 (.cons p1123 .nil)))) (by decide +kernel)
private theorem p6048797039 : Nat.Prime 6048797039 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (53, 1), (57064123, 1)]) (.cons p2 (.cons p53 (.cons p57064123 .nil))) (by decide +kernel)
private theorem row19442 : Covered 19442 19443 :=
  one (certified_pair (j:=19442) (d:=1965) p6048793109 p6048797039 (by decide +kernel))
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p6049417261 : Nat.Prime 6049417261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1), (269, 1), (5279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p269 (.cons p5279 .nil)))))) (by decide +kernel)
private theorem p10889 : Nat.Prime 10889 :=
  certified_prime (a:=3) (f:=[(2, 3), (1361, 1)]) (.cons p2 (.cons p1361 .nil)) (by decide +kernel)
private theorem p522673 : Nat.Prime 522673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (10889, 1)]) (.cons p2 (.cons p3 (.cons p10889 .nil))) (by decide +kernel)
private theorem p6049417303 : Nat.Prime 6049417303 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (643, 1), (522673, 1)]) (.cons p2 (.cons p3 (.cons p643 (.cons p522673 .nil)))) (by decide +kernel)
private theorem row19443 : Covered 19443 19444 :=
  one (certified_pair (j:=19443) (d:=21) p6049417261 p6049417303 (by decide +kernel))
private theorem p6529 : Nat.Prime 6529 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1057699 : Nat.Prime 1057699 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 4), (6529, 1)]) (.cons p2 (.cons p3 (.cons p6529 .nil))) (by decide +kernel)
private theorem p3025019141 : Nat.Prime 3025019141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (1057699, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p1057699 .nil))))) (by decide +kernel)
private theorem p6050038283 : Nat.Prime 6050038283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3025019141, 1)]) (.cons p2 (.cons p3025019141 .nil)) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p41863 : Nat.Prime 41863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6977, 1)]) (.cons p2 (.cons p3 (.cons p6977 .nil))) (by decide +kernel)
private theorem p6050040761 : Nat.Prime 6050040761 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (5, 1), (3613, 1), (41863, 1)]) (.cons p2 (.cons p5 (.cons p3613 (.cons p41863 .nil)))) (by decide +kernel)
private theorem row19444 : Covered 19444 19445 :=
  one (certified_pair (j:=19444) (d:=1239) p6050038283 p6050040761 (by decide +kernel))
private theorem p16823 : Nat.Prime 16823 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (647, 1)]) (.cons p2 (.cons p13 (.cons p647 .nil))) (by decide +kernel)
private theorem p179833 : Nat.Prime 179833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (59, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p127 .nil)))) (by decide +kernel)
private theorem p6050661119 : Nat.Prime 6050661119 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (16823, 1), (179833, 1)]) (.cons p2 (.cons p16823 (.cons p179833 .nil))) (by decide +kernel)
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p26693 : Nat.Prime 26693 :=
  certified_prime (a:=2) (f:=[(2, 2), (6673, 1)]) (.cons p2 (.cons p6673 .nil)) (by decide +kernel)
private theorem p6050662469 : Nat.Prime 6050662469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (929, 1), (26693, 1)]) (.cons p2 (.cons p61 (.cons p929 (.cons p26693 .nil)))) (by decide +kernel)
private theorem row19445 : Covered 19445 19446 :=
  one (certified_pair (j:=19445) (d:=675) p6050661119 p6050662469 (by decide +kernel))
private theorem p20357 : Nat.Prime 20357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (727, 1)]) (.cons p2 (.cons p7 (.cons p727 .nil))) (by decide +kernel)
private theorem p6051281107 : Nat.Prime 6051281107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (37, 1), (103, 1), (20357, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p103 (.cons p20357 .nil)))))) (by decide +kernel)
private theorem p6051287089 : Nat.Prime 6051287089 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 4), (3, 5), (7, 1), (11, 1), (17, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p29 (.cons p41 .nil))))))) (by decide +kernel)
private theorem row19446 : Covered 19446 19447 :=
  one (certified_pair (j:=19446) (d:=2991) p6051281107 p6051287089 (by decide +kernel))
private theorem p9497 : Nat.Prime 9497 :=
  certified_prime (a:=3) (f:=[(2, 3), (1187, 1)]) (.cons p2 (.cons p1187 .nil)) (by decide +kernel)
private theorem p159311 : Nat.Prime 159311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (89, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p179 .nil)))) (by decide +kernel)
private theorem p6051906269 : Nat.Prime 6051906269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (9497, 1), (159311, 1)]) (.cons p2 (.cons p9497 (.cons p159311 .nil))) (by decide +kernel)
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p14303 : Nat.Prime 14303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7151, 1)]) (.cons p2 (.cons p7151 .nil)) (by decide +kernel)
private theorem p286061 : Nat.Prime 286061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (14303, 1)]) (.cons p2 (.cons p5 (.cons p14303 .nil))) (by decide +kernel)
private theorem p73803739 : Nat.Prime 73803739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (286061, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p286061 .nil)))) (by decide +kernel)
private theorem p6051906599 : Nat.Prime 6051906599 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (41, 1), (73803739, 1)]) (.cons p2 (.cons p41 (.cons p73803739 .nil))) (by decide +kernel)
private theorem row19447 : Covered 19447 19448 :=
  one (certified_pair (j:=19447) (d:=165) p6051906269 p6051906599 (by decide +kernel))
private theorem p6991 : Nat.Prime 6991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p10808087 : Nat.Prime 10808087 :=
  certified_prime (a:=5) (f:=[(2, 1), (773, 1), (6991, 1)]) (.cons p2 (.cons p773 (.cons p6991 .nil))) (by decide +kernel)
private theorem p6052528721 : Nat.Prime 6052528721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (10808087, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p10808087 .nil)))) (by decide +kernel)
private theorem p3801839 : Nat.Prime 3801839 :=
  certified_prime (a:=13) (f:=[(2, 1), (1321, 1), (1439, 1)]) (.cons p2 (.cons p1321 (.cons p1439 .nil))) (by decide +kernel)
private theorem p7603679 : Nat.Prime 7603679 :=
  certified_prime (a:=13) (f:=[(2, 1), (3801839, 1)]) (.cons p2 (.cons p3801839 .nil)) (by decide +kernel)
private theorem p15207359 : Nat.Prime 15207359 :=
  certified_prime (a:=13) (f:=[(2, 1), (7603679, 1)]) (.cons p2 (.cons p7603679 .nil)) (by decide +kernel)
private theorem p6052528883 : Nat.Prime 6052528883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (199, 1), (15207359, 1)]) (.cons p2 (.cons p199 (.cons p15207359 .nil))) (by decide +kernel)
private theorem row19448 : Covered 19448 19449 :=
  one (certified_pair (j:=19448) (d:=81) p6052528721 p6052528883 (by decide +kernel))
private theorem p1008858511 : Nat.Prime 1008858511 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (131, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p131 (.cons p2593 .nil)))))) (by decide +kernel)
private theorem p6053151067 : Nat.Prime 6053151067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1008858511, 1)]) (.cons p2 (.cons p3 (.cons p1008858511 .nil))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p96671 : Nat.Prime 96671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1381, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1381 .nil)))) (by decide +kernel)
private theorem p6053151337 : Nat.Prime 6053151337 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (2609, 1), (96671, 1)]) (.cons p2 (.cons p3 (.cons p2609 (.cons p96671 .nil)))) (by decide +kernel)
private theorem row19449 : Covered 19449 19450 :=
  one (certified_pair (j:=19449) (d:=135) p6053151067 p6053151337 (by decide +kernel))
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p568643 : Nat.Prime 568643 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (61, 1), (79, 1)]) (.cons p2 (.cons p59 (.cons p61 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6053773379 : Nat.Prime 6053773379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5323, 1), (568643, 1)]) (.cons p2 (.cons p5323 (.cons p568643 .nil))) (by decide +kernel)
private theorem p94590217 : Nat.Prime 94590217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (59, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p3181 .nil))))) (by decide +kernel)
private theorem p6053773889 : Nat.Prime 6053773889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (94590217, 1)]) (.cons p2 (.cons p94590217 .nil)) (by decide +kernel)
private theorem row19450 : Covered 19450 19451 :=
  one (certified_pair (j:=19450) (d:=255) p6053773379 p6053773889 (by decide +kernel))
private theorem p391921 : Nat.Prime 391921 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p71 .nil))))) (by decide +kernel)
private theorem p6054395609 : Nat.Prime 6054395609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1931, 1), (391921, 1)]) (.cons p2 (.cons p1931 (.cons p391921 .nil))) (by decide +kernel)
private theorem p8825651 : Nat.Prime 8825651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (199, 1), (887, 1)]) (.cons p2 (.cons p5 (.cons p199 (.cons p887 .nil)))) (by decide +kernel)
private theorem p6054396587 : Nat.Prime 6054396587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 3), (8825651, 1)]) (.cons p2 (.cons p7 (.cons p8825651 .nil))) (by decide +kernel)
private theorem row19451 : Covered 19451 19452 :=
  one (certified_pair (j:=19451) (d:=489) p6054395609 p6054396587 (by decide +kernel))
private theorem p5575523 : Nat.Prime 5575523 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (61, 1), (1987, 1)]) (.cons p2 (.cons p23 (.cons p61 (.cons p1987 .nil)))) (by decide +kernel)
private theorem p6055017979 : Nat.Prime 6055017979 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (3, 1), (181, 1), (5575523, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p5575523 .nil)))) (by decide +kernel)
private theorem p11801 : Nat.Prime 11801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p23603 : Nat.Prime 23603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11801, 1)]) (.cons p2 (.cons p11801 .nil)) (by decide +kernel)
private theorem p6055019209 : Nat.Prime 6055019209 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (7, 1), (509, 1), (23603, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p509 (.cons p23603 .nil))))) (by decide +kernel)
private theorem row19452 : Covered 19452 19453 :=
  one (certified_pair (j:=19452) (d:=615) p6055017979 p6055019209 (by decide +kernel))
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p209857 : Nat.Prime 209857 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p1093 .nil))) (by decide +kernel)
private theorem p839429 : Nat.Prime 839429 :=
  certified_prime (a:=2) (f:=[(2, 2), (209857, 1)]) (.cons p2 (.cons p209857 .nil)) (by decide +kernel)
private theorem p6055640807 : Nat.Prime 6055640807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3607, 1), (839429, 1)]) (.cons p2 (.cons p3607 (.cons p839429 .nil))) (by decide +kernel)
private theorem p1738129 : Nat.Prime 1738129 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 2), (739, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p739 .nil)))) (by decide +kernel)
private theorem p6055641437 : Nat.Prime 6055641437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (67, 1), (1738129, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p1738129 .nil)))) (by decide +kernel)
private theorem row19453 : Covered 19453 19454 :=
  one (certified_pair (j:=19453) (d:=315) p6055640807 p6055641437 (by decide +kernel))
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p6056263643 : Nat.Prime 6056263643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (19, 1), (523, 1), (2131, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p523 (.cons p2131 .nil)))))) (by decide +kernel)
private theorem p7723 : Nat.Prime 7723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p30893 : Nat.Prime 30893 :=
  certified_prime (a:=2) (f:=[(2, 2), (7723, 1)]) (.cons p2 (.cons p7723 .nil)) (by decide +kernel)
private theorem p6056263721 : Nat.Prime 6056263721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 2), (29, 1), (30893, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p30893 .nil))))) (by decide +kernel)
private theorem row19454 : Covered 19454 19455 :=
  one (certified_pair (j:=19454) (d:=39) p6056263643 p6056263721 (by decide +kernel))
private theorem p17599 : Nat.Prime 17599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p419 .nil)))) (by decide +kernel)
private theorem p422377 : Nat.Prime 422377 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (17599, 1)]) (.cons p2 (.cons p3 (.cons p17599 .nil))) (by decide +kernel)
private theorem p201896207 : Nat.Prime 201896207 :=
  certified_prime (a:=5) (f:=[(2, 1), (239, 1), (422377, 1)]) (.cons p2 (.cons p239 (.cons p422377 .nil))) (by decide +kernel)
private theorem p6056886211 : Nat.Prime 6056886211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (201896207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p201896207 .nil)))) (by decide +kernel)
private theorem p508811 : Nat.Prime 508811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p73 .nil))))) (by decide +kernel)
private theorem p31546283 : Nat.Prime 31546283 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (508811, 1)]) (.cons p2 (.cons p31 (.cons p508811 .nil))) (by decide +kernel)
private theorem p6056886337 : Nat.Prime 6056886337 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 1), (31546283, 1)]) (.cons p2 (.cons p3 (.cons p31546283 .nil))) (by decide +kernel)
private theorem row19455 : Covered 19455 19456 :=
  one (certified_pair (j:=19455) (d:=63) p6056886211 p6056886337 (by decide +kernel))

theorem block18944 : Covered 18944 19456 :=
  (join (join (join (join (join (join (join (join (join row18944 row18945) (join row18946 row18947)) (join (join row18948 row18949) (join row18950 row18951))) (join (join (join row18952 row18953) (join row18954 row18955)) (join (join row18956 row18957) (join row18958 row18959)))) (join (join (join (join row18960 row18961) (join row18962 row18963)) (join (join row18964 row18965) (join row18966 row18967))) (join (join (join row18968 row18969) (join row18970 row18971)) (join (join row18972 row18973) (join row18974 row18975))))) (join (join (join (join (join row18976 row18977) (join row18978 row18979)) (join (join row18980 row18981) (join row18982 row18983))) (join (join (join row18984 row18985) (join row18986 row18987)) (join (join row18988 row18989) (join row18990 row18991)))) (join (join (join (join row18992 row18993) (join row18994 row18995)) (join (join row18996 row18997) (join row18998 row18999))) (join (join (join row19000 row19001) (join row19002 row19003)) (join (join row19004 row19005) (join row19006 row19007)))))) (join (join (join (join (join (join row19008 row19009) (join row19010 row19011)) (join (join row19012 row19013) (join row19014 row19015))) (join (join (join row19016 row19017) (join row19018 row19019)) (join (join row19020 row19021) (join row19022 row19023)))) (join (join (join (join row19024 row19025) (join row19026 row19027)) (join (join row19028 row19029) (join row19030 row19031))) (join (join (join row19032 row19033) (join row19034 row19035)) (join (join row19036 row19037) (join row19038 row19039))))) (join (join (join (join (join row19040 row19041) (join row19042 row19043)) (join (join row19044 row19045) (join row19046 row19047))) (join (join (join row19048 row19049) (join row19050 row19051)) (join (join row19052 row19053) (join row19054 row19055)))) (join (join (join (join row19056 row19057) (join row19058 row19059)) (join (join row19060 row19061) (join row19062 row19063))) (join (join (join row19064 row19065) (join row19066 row19067)) (join (join row19068 row19069) (join row19070 row19071))))))) (join (join (join (join (join (join (join row19072 row19073) (join row19074 row19075)) (join (join row19076 row19077) (join row19078 row19079))) (join (join (join row19080 row19081) (join row19082 row19083)) (join (join row19084 row19085) (join row19086 row19087)))) (join (join (join (join row19088 row19089) (join row19090 row19091)) (join (join row19092 row19093) (join row19094 row19095))) (join (join (join row19096 row19097) (join row19098 row19099)) (join (join row19100 row19101) (join row19102 row19103))))) (join (join (join (join (join row19104 row19105) (join row19106 row19107)) (join (join row19108 row19109) (join row19110 row19111))) (join (join (join row19112 row19113) (join row19114 row19115)) (join (join row19116 row19117) (join row19118 row19119)))) (join (join (join (join row19120 row19121) (join row19122 row19123)) (join (join row19124 row19125) (join row19126 row19127))) (join (join (join row19128 row19129) (join row19130 row19131)) (join (join row19132 row19133) (join row19134 row19135)))))) (join (join (join (join (join (join row19136 row19137) (join row19138 row19139)) (join (join row19140 row19141) (join row19142 row19143))) (join (join (join row19144 row19145) (join row19146 row19147)) (join (join row19148 row19149) (join row19150 row19151)))) (join (join (join (join row19152 row19153) (join row19154 row19155)) (join (join row19156 row19157) (join row19158 row19159))) (join (join (join row19160 row19161) (join row19162 row19163)) (join (join row19164 row19165) (join row19166 row19167))))) (join (join (join (join (join row19168 row19169) (join row19170 row19171)) (join (join row19172 row19173) (join row19174 row19175))) (join (join (join row19176 row19177) (join row19178 row19179)) (join (join row19180 row19181) (join row19182 row19183)))) (join (join (join (join row19184 row19185) (join row19186 row19187)) (join (join row19188 row19189) (join row19190 row19191))) (join (join (join row19192 row19193) (join row19194 row19195)) (join (join row19196 row19197) (join row19198 row19199)))))))) (join (join (join (join (join (join (join (join row19200 row19201) (join row19202 row19203)) (join (join row19204 row19205) (join row19206 row19207))) (join (join (join row19208 row19209) (join row19210 row19211)) (join (join row19212 row19213) (join row19214 row19215)))) (join (join (join (join row19216 row19217) (join row19218 row19219)) (join (join row19220 row19221) (join row19222 row19223))) (join (join (join row19224 row19225) (join row19226 row19227)) (join (join row19228 row19229) (join row19230 row19231))))) (join (join (join (join (join row19232 row19233) (join row19234 row19235)) (join (join row19236 row19237) (join row19238 row19239))) (join (join (join row19240 row19241) (join row19242 row19243)) (join (join row19244 row19245) (join row19246 row19247)))) (join (join (join (join row19248 row19249) (join row19250 row19251)) (join (join row19252 row19253) (join row19254 row19255))) (join (join (join row19256 row19257) (join row19258 row19259)) (join (join row19260 row19261) (join row19262 row19263)))))) (join (join (join (join (join (join row19264 row19265) (join row19266 row19267)) (join (join row19268 row19269) (join row19270 row19271))) (join (join (join row19272 row19273) (join row19274 row19275)) (join (join row19276 row19277) (join row19278 row19279)))) (join (join (join (join row19280 row19281) (join row19282 row19283)) (join (join row19284 row19285) (join row19286 row19287))) (join (join (join row19288 row19289) (join row19290 row19291)) (join (join row19292 row19293) (join row19294 row19295))))) (join (join (join (join (join row19296 row19297) (join row19298 row19299)) (join (join row19300 row19301) (join row19302 row19303))) (join (join (join row19304 row19305) (join row19306 row19307)) (join (join row19308 row19309) (join row19310 row19311)))) (join (join (join (join row19312 row19313) (join row19314 row19315)) (join (join row19316 row19317) (join row19318 row19319))) (join (join (join row19320 row19321) (join row19322 row19323)) (join (join row19324 row19325) (join row19326 row19327))))))) (join (join (join (join (join (join (join row19328 row19329) (join row19330 row19331)) (join (join row19332 row19333) (join row19334 row19335))) (join (join (join row19336 row19337) (join row19338 row19339)) (join (join row19340 row19341) (join row19342 row19343)))) (join (join (join (join row19344 row19345) (join row19346 row19347)) (join (join row19348 row19349) (join row19350 row19351))) (join (join (join row19352 row19353) (join row19354 row19355)) (join (join row19356 row19357) (join row19358 row19359))))) (join (join (join (join (join row19360 row19361) (join row19362 row19363)) (join (join row19364 row19365) (join row19366 row19367))) (join (join (join row19368 row19369) (join row19370 row19371)) (join (join row19372 row19373) (join row19374 row19375)))) (join (join (join (join row19376 row19377) (join row19378 row19379)) (join (join row19380 row19381) (join row19382 row19383))) (join (join (join row19384 row19385) (join row19386 row19387)) (join (join row19388 row19389) (join row19390 row19391)))))) (join (join (join (join (join (join row19392 row19393) (join row19394 row19395)) (join (join row19396 row19397) (join row19398 row19399))) (join (join (join row19400 row19401) (join row19402 row19403)) (join (join row19404 row19405) (join row19406 row19407)))) (join (join (join (join row19408 row19409) (join row19410 row19411)) (join (join row19412 row19413) (join row19414 row19415))) (join (join (join row19416 row19417) (join row19418 row19419)) (join (join row19420 row19421) (join row19422 row19423))))) (join (join (join (join (join row19424 row19425) (join row19426 row19427)) (join (join row19428 row19429) (join row19430 row19431))) (join (join (join row19432 row19433) (join row19434 row19435)) (join (join row19436 row19437) (join row19438 row19439)))) (join (join (join (join row19440 row19441) (join row19442 row19443)) (join (join row19444 row19445) (join row19446 row19447))) (join (join (join row19448 row19449) (join row19450 row19451)) (join (join row19452 row19453) (join row19454 row19455)))))))))

end Erdos470PrimePairs.Finite
