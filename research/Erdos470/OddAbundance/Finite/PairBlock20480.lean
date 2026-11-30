module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4327 : Nat.Prime 4327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1677967331 : Nat.Prime 1677967331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (157, 1), (4327, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p157 (.cons p4327 .nil)))))) (by decide +kernel)
private theorem p3355934663 : Nat.Prime 3355934663 :=
  certified_prime (a:=5) (f:=[(2, 1), (1677967331, 1)]) (.cons p2 (.cons p1677967331 .nil)) (by decide +kernel)
private theorem p6711869327 : Nat.Prime 6711869327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3355934663, 1)]) (.cons p2 (.cons p3355934663 .nil)) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p23473 : Nat.Prime 23473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p6711869621 : Nat.Prime 6711869621 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (29, 2), (23473, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 (.cons p23473 .nil))))) (by decide +kernel)
private theorem row20480 : Covered 20480 20481 :=
  one (certified_pair (j:=20480) (d:=147) p6711869327 p6711869621 (by decide +kernel))
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p13859 : Nat.Prime 13859 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (41, 1)]) (.cons p2 (.cons p13 (.cons p41 .nil))) (by decide +kernel)
private theorem p6712523497 : Nat.Prime 6712523497 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (31, 2), (13859, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p13859 .nil))))) (by decide +kernel)
private theorem p15233 : Nat.Prime 15233 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p30467 : Nat.Prime 30467 :=
  certified_prime (a:=2) (f:=[(2, 1), (15233, 1)]) (.cons p2 (.cons p15233 .nil)) (by decide +kernel)
private theorem p182803 : Nat.Prime 182803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (30467, 1)]) (.cons p2 (.cons p3 (.cons p30467 .nil))) (by decide +kernel)
private theorem p55937719 : Nat.Prime 55937719 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (17, 1), (182803, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p182803 .nil)))) (by decide +kernel)
private theorem p559377191 : Nat.Prime 559377191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (55937719, 1)]) (.cons p2 (.cons p5 (.cons p55937719 .nil))) (by decide +kernel)
private theorem p1118754383 : Nat.Prime 1118754383 :=
  certified_prime (a:=5) (f:=[(2, 1), (559377191, 1)]) (.cons p2 (.cons p559377191 .nil)) (by decide +kernel)
private theorem p6712526299 : Nat.Prime 6712526299 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1118754383, 1)]) (.cons p2 (.cons p3 (.cons p1118754383 .nil))) (by decide +kernel)
private theorem row20481 : Covered 20481 20482 :=
  one (certified_pair (j:=20481) (d:=1401) p6712523497 p6712526299 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p9437 : Nat.Prime 9437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p337 .nil))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p12703 : Nat.Prime 12703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p6713179817 : Nat.Prime 6713179817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (9437, 1), (12703, 1)]) (.cons p2 (.cons p7 (.cons p9437 (.cons p12703 .nil)))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p14771 : Nat.Prime 14771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p118169 : Nat.Prime 118169 :=
  certified_prime (a:=3) (f:=[(2, 3), (14771, 1)]) (.cons p2 (.cons p14771 .nil)) (by decide +kernel)
private theorem p6713180891 : Nat.Prime 6713180891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (23, 1), (118169, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p23 (.cons p118169 .nil)))))) (by decide +kernel)
private theorem row20482 : Covered 20482 20483 :=
  one (certified_pair (j:=20482) (d:=537) p6713179817 p6713180891 (by decide +kernel))
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p17293 : Nat.Prime 17293 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p7954781 : Nat.Prime 7954781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (17293, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p17293 .nil)))) (by decide +kernel)
private theorem p15909563 : Nat.Prime 15909563 :=
  certified_prime (a:=2) (f:=[(2, 1), (7954781, 1)]) (.cons p2 (.cons p7954781 .nil)) (by decide +kernel)
private theorem p6713835587 : Nat.Prime 6713835587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (211, 1), (15909563, 1)]) (.cons p2 (.cons p211 (.cons p15909563 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p6713836097 : Nat.Prime 6713836097 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (11, 1), (1733, 1), (5503, 1)]) (.cons p2 (.cons p11 (.cons p1733 (.cons p5503 .nil)))) (by decide +kernel)
private theorem row20483 : Covered 20483 20484 :=
  one (certified_pair (j:=20483) (d:=255) p6713835587 p6713836097 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p150901 : Nat.Prime 150901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 .nil)))) (by decide +kernel)
private theorem p6714490897 : Nat.Prime 6714490897 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 3), (103, 1), (150901, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p150901 .nil)))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p7741 : Nat.Prime 7741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p92893 : Nat.Prime 92893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7741, 1)]) (.cons p2 (.cons p3 (.cons p7741 .nil))) (by decide +kernel)
private theorem p6714491827 : Nat.Prime 6714491827 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (1721, 1), (92893, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1721 (.cons p92893 .nil))))) (by decide +kernel)
private theorem row20484 : Covered 20484 20485 :=
  one (certified_pair (j:=20484) (d:=465) p6714490897 p6714491827 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p37657 : Nat.Prime 37657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p6715146869 : Nat.Prime 6715146869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (109, 1), (409, 1), (37657, 1)]) (.cons p2 (.cons p109 (.cons p409 (.cons p37657 .nil)))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p72733 : Nat.Prime 72733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p6715146959 : Nat.Prime 6715146959 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (13, 1), (53, 1), (67, 1), (72733, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p67 (.cons p72733 .nil))))) (by decide +kernel)
private theorem row20485 : Covered 20485 20486 :=
  one (certified_pair (j:=20485) (d:=45) p6715146869 p6715146959 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p84467 : Nat.Prime 84467 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 1), (269, 1)]) (.cons p2 (.cons p157 (.cons p269 .nil))) (by decide +kernel)
private theorem p6715802237 : Nat.Prime 6715802237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (139, 1), (84467, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p139 (.cons p84467 .nil))))) (by decide +kernel)
private theorem p6073 : Nat.Prime 6073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p78989 : Nat.Prime 78989 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6715802759 : Nat.Prime 6715802759 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (6073, 1), (78989, 1)]) (.cons p2 (.cons p7 (.cons p6073 (.cons p78989 .nil)))) (by decide +kernel)
private theorem row20486 : Covered 20486 20487 :=
  one (certified_pair (j:=20486) (d:=261) p6715802237 p6715802759 (by decide +kernel))
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p6716457931 : Nat.Prime 6716457931 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (3, 1), (5, 1), (7, 3), (13, 1), (23, 1), (37, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p23 (.cons p37 (.cons p59 .nil)))))))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p48409 : Nat.Prime 48409 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p2017 .nil))) (by decide +kernel)
private theorem p6716458297 : Nat.Prime 6716458297 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (41, 1), (47, 1), (48409, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p47 (.cons p48409 .nil))))) (by decide +kernel)
private theorem row20487 : Covered 20487 20488 :=
  one (certified_pair (j:=20487) (d:=183) p6716457931 p6716458297 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p7598543 : Nat.Prime 7598543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (14669, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p14669 .nil)))) (by decide +kernel)
private theorem p6717112013 : Nat.Prime 6717112013 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (13, 1), (17, 1), (7598543, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p7598543 .nil)))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p25339 : Nat.Prime 25339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p103 .nil)))) (by decide +kernel)
private theorem p6717115511 : Nat.Prime 6717115511 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (541, 1), (25339, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p541 (.cons p25339 .nil))))) (by decide +kernel)
private theorem row20488 : Covered 20488 20489 :=
  one (certified_pair (j:=20488) (d:=1749) p6717112013 p6717115511 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p76561 : Nat.Prime 76561 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p139953509 : Nat.Prime 139953509 :=
  certified_prime (a:=2) (f:=[(2, 2), (457, 1), (76561, 1)]) (.cons p2 (.cons p457 (.cons p76561 .nil))) (by decide +kernel)
private theorem p1679442109 : Nat.Prime 1679442109 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (139953509, 1)]) (.cons p2 (.cons p3 (.cons p139953509 .nil))) (by decide +kernel)
private theorem p6717768437 : Nat.Prime 6717768437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1679442109, 1)]) (.cons p2 (.cons p1679442109 .nil)) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p17257 : Nat.Prime 17257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p6717770447 : Nat.Prime 6717770447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (151, 1), (1289, 1), (17257, 1)]) (.cons p2 (.cons p151 (.cons p1289 (.cons p17257 .nil)))) (by decide +kernel)
private theorem row20489 : Covered 20489 20490 :=
  one (certified_pair (j:=20489) (d:=1005) p6717768437 p6717770447 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p413951 : Nat.Prime 413951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (17, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p487 .nil)))) (by decide +kernel)
private theorem p6718424731 : Nat.Prime 6718424731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (541, 1), (413951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p541 (.cons p413951 .nil))))) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p219041 : Nat.Prime 219041 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (37, 2)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p279934399 : Nat.Prime 279934399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1), (219041, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p219041 .nil)))) (by decide +kernel)
private theorem p6718425577 : Nat.Prime 6718425577 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (279934399, 1)]) (.cons p2 (.cons p3 (.cons p279934399 .nil))) (by decide +kernel)
private theorem row20490 : Covered 20490 20491 :=
  one (certified_pair (j:=20490) (d:=423) p6718424731 p6718425577 (by decide +kernel))
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p25243 : Nat.Prime 25243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p601 .nil)))) (by decide +kernel)
private theorem p6719080769 : Nat.Prime 6719080769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (4159, 1), (25243, 1)]) (.cons p2 (.cons p4159 (.cons p25243 .nil))) (by decide +kernel)
private theorem p8933 : Nat.Prime 8933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p26863 : Nat.Prime 26863 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p479934359 : Nat.Prime 479934359 :=
  certified_prime (a:=7) (f:=[(2, 1), (8933, 1), (26863, 1)]) (.cons p2 (.cons p8933 (.cons p26863 .nil))) (by decide +kernel)
private theorem p6719081027 : Nat.Prime 6719081027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (479934359, 1)]) (.cons p2 (.cons p7 (.cons p479934359 .nil))) (by decide +kernel)
private theorem row20491 : Covered 20491 20492 :=
  one (certified_pair (j:=20491) (d:=129) p6719080769 p6719081027 (by decide +kernel))
private theorem p42391 : Nat.Prime 42391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p79259 : Nat.Prime 79259 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1723, 1)]) (.cons p2 (.cons p23 (.cons p1723 .nil))) (by decide +kernel)
private theorem p6719736539 : Nat.Prime 6719736539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (42391, 1), (79259, 1)]) (.cons p2 (.cons p42391 (.cons p79259 .nil))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1199953 : Nat.Prime 1199953 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (13, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p641 .nil)))) (by decide +kernel)
private theorem p839967101 : Nat.Prime 839967101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (1199953, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1199953 .nil)))) (by decide +kernel)
private theorem p6719736809 : Nat.Prime 6719736809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (839967101, 1)]) (.cons p2 (.cons p839967101 .nil)) (by decide +kernel)
private theorem row20492 : Covered 20492 20493 :=
  one (certified_pair (j:=20492) (d:=135) p6719736539 p6719736809 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p1052693 : Nat.Prime 1052693 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (2957, 1)]) (.cons p2 (.cons p89 (.cons p2957 .nil))) (by decide +kernel)
private theorem p6720392113 : Nat.Prime 6720392113 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (1052693, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1052693 .nil))))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p6720392851 : Nat.Prime 6720392851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (139, 1), (157, 1), (2053, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p157 (.cons p2053 .nil)))))) (by decide +kernel)
private theorem row20493 : Covered 20493 20494 :=
  one (certified_pair (j:=20493) (d:=369) p6720392113 p6720392851 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p6721048181 : Nat.Prime 6721048181 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (1171, 1), (3727, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1171 (.cons p3727 .nil)))))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p7477 : Nat.Prime 7477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2736583 : Nat.Prime 2736583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (7477, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p7477 .nil)))) (by decide +kernel)
private theorem p10946333 : Nat.Prime 10946333 :=
  certified_prime (a:=2) (f:=[(2, 2), (2736583, 1)]) (.cons p2 (.cons p2736583 .nil)) (by decide +kernel)
private theorem p6721048463 : Nat.Prime 6721048463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (307, 1), (10946333, 1)]) (.cons p2 (.cons p307 (.cons p10946333 .nil))) (by decide +kernel)
private theorem row20494 : Covered 20494 20495 :=
  one (certified_pair (j:=20494) (d:=141) p6721048181 p6721048463 (by decide +kernel))
private theorem p12959 : Nat.Prime 12959 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12967 : Nat.Prime 12967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p51869 : Nat.Prime 51869 :=
  certified_prime (a:=2) (f:=[(2, 2), (12967, 1)]) (.cons p2 (.cons p12967 .nil)) (by decide +kernel)
private theorem p6721703711 : Nat.Prime 6721703711 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (12959, 1), (51869, 1)]) (.cons p2 (.cons p5 (.cons p12959 (.cons p51869 .nil)))) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p12919 : Nat.Prime 12919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p2153 .nil))) (by decide +kernel)
private theorem p10309363 : Nat.Prime 10309363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (12919, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p12919 .nil))))) (by decide +kernel)
private theorem p6721704677 : Nat.Prime 6721704677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (163, 1), (10309363, 1)]) (.cons p2 (.cons p163 (.cons p10309363 .nil))) (by decide +kernel)
private theorem row20495 : Covered 20495 20496 :=
  one (certified_pair (j:=20495) (d:=483) p6721703711 p6721704677 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p6841 : Nat.Prime 6841 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p656737 : Nat.Prime 656737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (6841, 1)]) (.cons p2 (.cons p3 (.cons p6841 .nil))) (by decide +kernel)
private theorem p6722359933 : Nat.Prime 6722359933 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (853, 1), (656737, 1)]) (.cons p2 (.cons p3 (.cons p853 (.cons p656737 .nil)))) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p14143 : Nat.Prime 14143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p2357 .nil))) (by decide +kernel)
private theorem p84859 : Nat.Prime 84859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (14143, 1)]) (.cons p2 (.cons p3 (.cons p14143 .nil))) (by decide +kernel)
private theorem p6722360263 : Nat.Prime 6722360263 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 5), (163, 1), (84859, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p84859 .nil)))) (by decide +kernel)
private theorem row20496 : Covered 20496 20497 :=
  one (certified_pair (j:=20496) (d:=165) p6722359933 p6722360263 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7823 : Nat.Prime 7823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3911, 1)]) (.cons p2 (.cons p3911 .nil)) (by decide +kernel)
private theorem p15647 : Nat.Prime 15647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7823, 1)]) (.cons p2 (.cons p7823 .nil)) (by decide +kernel)
private theorem p6723015197 : Nat.Prime 6723015197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (163, 1), (659, 1), (15647, 1)]) (.cons p2 (.cons p163 (.cons p659 (.cons p15647 .nil)))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p19429 : Nat.Prime 19429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1619, 1)]) (.cons p2 (.cons p3 (.cons p1619 .nil))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p34603 : Nat.Prime 34603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6723016871 : Nat.Prime 6723016871 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19429, 1), (34603, 1)]) (.cons p2 (.cons p5 (.cons p19429 (.cons p34603 .nil)))) (by decide +kernel)
private theorem row20497 : Covered 20497 20498 :=
  one (certified_pair (j:=20497) (d:=837) p6723015197 p6723016871 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p11047 : Nat.Prime 11047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p265129 : Nat.Prime 265129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (11047, 1)]) (.cons p2 (.cons p3 (.cons p11047 .nil))) (by decide +kernel)
private theorem p6723671441 : Nat.Prime 6723671441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (317, 1), (265129, 1)]) (.cons p2 (.cons p5 (.cons p317 (.cons p265129 .nil)))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p57847 : Nat.Prime 57847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p311 .nil)))) (by decide +kernel)
private theorem p115925389 : Nat.Prime 115925389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (167, 1), (57847, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p57847 .nil)))) (by decide +kernel)
private theorem p6723672563 : Nat.Prime 6723672563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (115925389, 1)]) (.cons p2 (.cons p29 (.cons p115925389 .nil))) (by decide +kernel)
private theorem row20498 : Covered 20498 20499 :=
  one (certified_pair (j:=20498) (d:=561) p6723671441 p6723672563 (by decide +kernel))
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p34471 : Nat.Prime 34471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 .nil)))) (by decide +kernel)
private theorem p6724326913 : Nat.Prime 6724326913 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 9), (3, 1), (127, 1), (34471, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p34471 .nil)))) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p37997 : Nat.Prime 37997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p59 .nil)))) (by decide +kernel)
private theorem p6724329091 : Nat.Prime 6724329091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (347, 1), (37997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p347 (.cons p37997 .nil)))))) (by decide +kernel)
private theorem row20499 : Covered 20499 20500 :=
  one (certified_pair (j:=20499) (d:=1089) p6724326913 p6724329091 (by decide +kernel))
private theorem p14813 : Nat.Prime 14813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 2)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p6724983497 : Nat.Prime 6724983497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (11, 2), (67, 1), (14813, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p67 (.cons p14813 .nil))))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p124123 : Nat.Prime 124123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (137, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p151 .nil)))) (by decide +kernel)
private theorem p15639499 : Nat.Prime 15639499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (124123, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p124123 .nil)))) (by decide +kernel)
private theorem p6724984571 : Nat.Prime 6724984571 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (43, 1), (15639499, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p15639499 .nil)))) (by decide +kernel)
private theorem row20500 : Covered 20500 20501 :=
  one (certified_pair (j:=20500) (d:=537) p6724983497 p6724984571 (by decide +kernel))
private theorem p187951 : Nat.Prime 187951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p179 .nil))))) (by decide +kernel)
private theorem p6766237 : Nat.Prime 6766237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (187951, 1)]) (.cons p2 (.cons p3 (.cons p187951 .nil))) (by decide +kernel)
private theorem p6725639579 : Nat.Prime 6725639579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (71, 1), (6766237, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p6766237 .nil)))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p42221 : Nat.Prime 42221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2111, 1)]) (.cons p2 (.cons p5 (.cons p2111 .nil))) (by decide +kernel)
private theorem p1604399 : Nat.Prime 1604399 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (42221, 1)]) (.cons p2 (.cons p19 (.cons p42221 .nil))) (by decide +kernel)
private theorem p840705077 : Nat.Prime 840705077 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 1), (1604399, 1)]) (.cons p2 (.cons p131 (.cons p1604399 .nil))) (by decide +kernel)
private theorem p6725640617 : Nat.Prime 6725640617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (840705077, 1)]) (.cons p2 (.cons p840705077 .nil)) (by decide +kernel)
private theorem row20501 : Covered 20501 20502 :=
  one (certified_pair (j:=20501) (d:=519) p6725639579 p6725640617 (by decide +kernel))
private theorem p177101 : Nat.Prime 177101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p6726295981 : Nat.Prime 6726295981 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (211, 1), (177101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p177101 .nil))))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p15527 : Nat.Prime 15527 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1109, 1)]) (.cons p2 (.cons p7 (.cons p1109 .nil))) (by decide +kernel)
private theorem p1121049401 : Nat.Prime 1121049401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (19, 2), (15527, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p15527 .nil)))) (by decide +kernel)
private theorem p6726296407 : Nat.Prime 6726296407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (1121049401, 1)]) (.cons p2 (.cons p3 (.cons p1121049401 .nil))) (by decide +kernel)
private theorem row20502 : Covered 20502 20503 :=
  one (certified_pair (j:=20502) (d:=213) p6726295981 p6726296407 (by decide +kernel))
private theorem p5237 : Nat.Prime 5237 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1445413 : Nat.Prime 1445413 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (23, 1), (5237, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p5237 .nil)))) (by decide +kernel)
private theorem p6726952103 : Nat.Prime 6726952103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (179, 1), (1445413, 1)]) (.cons p2 (.cons p13 (.cons p179 (.cons p1445413 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4368151 : Nat.Prime 4368151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (17, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p571 .nil))))) (by decide +kernel)
private theorem p6726952541 : Nat.Prime 6726952541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (4368151, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p4368151 .nil))))) (by decide +kernel)
private theorem row20503 : Covered 20503 20504 :=
  one (certified_pair (j:=20503) (d:=219) p6726952103 p6726952541 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p65707 : Nat.Prime 65707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p233 .nil)))) (by decide +kernel)
private theorem p6727608317 : Nat.Prime 6727608317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (179, 1), (65707, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p179 (.cons p65707 .nil))))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p8929 : Nat.Prime 8929 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p305800393 : Nat.Prime 305800393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1427, 1), (8929, 1)]) (.cons p2 (.cons p3 (.cons p1427 (.cons p8929 .nil)))) (by decide +kernel)
private theorem p6727608647 : Nat.Prime 6727608647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (305800393, 1)]) (.cons p2 (.cons p11 (.cons p305800393 .nil))) (by decide +kernel)
private theorem row20504 : Covered 20504 20505 :=
  one (certified_pair (j:=20504) (d:=165) p6727608317 p6727608647 (by decide +kernel))
private theorem p6991 : Nat.Prime 6991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p160403 : Nat.Prime 160403 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (317, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p317 .nil)))) (by decide +kernel)
private theorem p6728264239 : Nat.Prime 6728264239 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (6991, 1), (160403, 1)]) (.cons p2 (.cons p3 (.cons p6991 (.cons p160403 .nil)))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1021291 : Nat.Prime 1021291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (59, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p577 .nil))))) (by decide +kernel)
private theorem p6728265109 : Nat.Prime 6728265109 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 3), (61, 1), (1021291, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1021291 .nil)))) (by decide +kernel)
private theorem row20505 : Covered 20505 20506 :=
  one (certified_pair (j:=20505) (d:=435) p6728264239 p6728265109 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p43717 : Nat.Prime 43717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (3643, 1)]) (.cons p2 (.cons p3 (.cons p3643 .nil))) (by decide +kernel)
private theorem p210278771 : Nat.Prime 210278771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (37, 1), (43717, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p43717 .nil))))) (by decide +kernel)
private theorem p6728920673 : Nat.Prime 6728920673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (210278771, 1)]) (.cons p2 (.cons p210278771 .nil)) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p23981 : Nat.Prime 23981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p47963 : Nat.Prime 47963 :=
  certified_prime (a:=2) (f:=[(2, 1), (23981, 1)]) (.cons p2 (.cons p23981 .nil)) (by decide +kernel)
private theorem p6728921123 : Nat.Prime 6728921123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (911, 1), (47963, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p911 (.cons p47963 .nil))))) (by decide +kernel)
private theorem row20506 : Covered 20506 20507 :=
  one (certified_pair (j:=20506) (d:=225) p6728920673 p6728921123 (by decide +kernel))
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p8269 : Nat.Prime 8269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6729576809 : Nat.Prime 6729576809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (4423, 1), (8269, 1)]) (.cons p2 (.cons p23 (.cons p4423 (.cons p8269 .nil)))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p1741609 : Nat.Prime 1741609 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (11, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p733 .nil)))) (by decide +kernel)
private theorem p20899309 : Nat.Prime 20899309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1741609, 1)]) (.cons p2 (.cons p3 (.cons p1741609 .nil))) (by decide +kernel)
private theorem p6729577499 : Nat.Prime 6729577499 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (23, 1), (20899309, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p20899309 .nil)))) (by decide +kernel)
private theorem row20507 : Covered 20507 20508 :=
  one (certified_pair (j:=20507) (d:=345) p6729576809 p6729577499 (by decide +kernel))
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p1579867 : Nat.Prime 1579867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p3607 .nil)))) (by decide +kernel)
private theorem p6730233421 : Nat.Prime 6730233421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1), (1579867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p1579867 .nil))))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p814601 : Nat.Prime 814601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (4073, 1)]) (.cons p2 (.cons p5 (.cons p4073 .nil))) (by decide +kernel)
private theorem p6730233463 : Nat.Prime 6730233463 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (17, 1), (814601, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p814601 .nil)))) (by decide +kernel)
private theorem row20508 : Covered 20508 20509 :=
  one (certified_pair (j:=20508) (d:=21) p6730233421 p6730233463 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p111653 : Nat.Prime 111653 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (271, 1)]) (.cons p2 (.cons p103 (.cons p271 .nil))) (by decide +kernel)
private theorem p6730889453 : Nat.Prime 6730889453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (2153, 1), (111653, 1)]) (.cons p2 (.cons p7 (.cons p2153 (.cons p111653 .nil)))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p52721 : Nat.Prime 52721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (659, 1)]) (.cons p2 (.cons p5 (.cons p659 .nil))) (by decide +kernel)
private theorem p6730890071 : Nat.Prime 6730890071 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (751, 1), (52721, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p751 (.cons p52721 .nil))))) (by decide +kernel)
private theorem row20509 : Covered 20509 20510 :=
  one (certified_pair (j:=20509) (d:=309) p6730889453 p6730890071 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p52189 : Nat.Prime 52189 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (4349, 1)]) (.cons p2 (.cons p3 (.cons p4349 .nil))) (by decide +kernel)
private theorem p3365772989 : Nat.Prime 3365772989 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (701, 1), (52189, 1)]) (.cons p2 (.cons p23 (.cons p701 (.cons p52189 .nil)))) (by decide +kernel)
private theorem p6731545979 : Nat.Prime 6731545979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3365772989, 1)]) (.cons p2 (.cons p3365772989 .nil)) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p1239239 : Nat.Prime 1239239 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (619, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p619 .nil))))) (by decide +kernel)
private theorem p6731546249 : Nat.Prime 6731546249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (97, 1), (1239239, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p1239239 .nil)))) (by decide +kernel)
private theorem row20510 : Covered 20510 20511 :=
  one (certified_pair (j:=20510) (d:=135) p6731545979 p6731546249 (by decide +kernel))
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p7307 : Nat.Prime 7307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (281, 1)]) (.cons p2 (.cons p13 (.cons p281 .nil))) (by decide +kernel)
private theorem p6732202153 : Nat.Prime 6732202153 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (2953, 1), (7307, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2953 (.cons p7307 .nil))))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p23833 : Nat.Prime 23833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p6732202843 : Nat.Prime 6732202843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (5231, 1), (23833, 1)]) (.cons p2 (.cons p3 (.cons p5231 (.cons p23833 .nil)))) (by decide +kernel)
private theorem row20511 : Covered 20511 20512 :=
  one (certified_pair (j:=20511) (d:=345) p6732202153 p6732202843 (by decide +kernel))
private theorem p4026829 : Nat.Prime 4026829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (83, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 (.cons p311 .nil))))) (by decide +kernel)
private theorem p6732858089 : Nat.Prime 6732858089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (19, 1), (4026829, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p4026829 .nil)))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p6732859739 : Nat.Prime 6732859739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (347, 1), (487, 1), (1811, 1)]) (.cons p2 (.cons p11 (.cons p347 (.cons p487 (.cons p1811 .nil))))) (by decide +kernel)
private theorem row20512 : Covered 20512 20513 :=
  one (certified_pair (j:=20512) (d:=825) p6732858089 p6732859739 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p673351531 : Nat.Prime 673351531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (547, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p547 (.cons p1109 .nil)))))) (by decide +kernel)
private theorem p6733515311 : Nat.Prime 6733515311 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 1), (673351531, 1)]) (.cons p2 (.cons p5 (.cons p673351531 .nil))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p17167 : Nat.Prime 17167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p2861 .nil))) (by decide +kernel)
private theorem p6733515413 : Nat.Prime 6733515413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (397, 1), (17167, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p397 (.cons p17167 .nil))))) (by decide +kernel)
private theorem row20513 : Covered 20513 20514 :=
  one (certified_pair (j:=20513) (d:=51) p6733515311 p6733515413 (by decide +kernel))
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p24019 : Nat.Prime 24019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p4003 .nil))) (by decide +kernel)
private theorem p528419 : Nat.Prime 528419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (24019, 1)]) (.cons p2 (.cons p11 (.cons p24019 .nil))) (by decide +kernel)
private theorem p6734171737 : Nat.Prime 6734171737 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (59, 1), (528419, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p528419 .nil)))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p6734171947 : Nat.Prime 6734171947 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (113, 1), (293, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p113 (.cons p293 (.cons p311 .nil)))))) (by decide +kernel)
private theorem row20514 : Covered 20514 20515 :=
  one (certified_pair (j:=20514) (d:=105) p6734171737 p6734171947 (by decide +kernel))
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6734828297 : Nat.Prime 6734828297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (53, 1), (643, 1), (3529, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p643 (.cons p3529 .nil))))) (by decide +kernel)
private theorem p330787 : Nat.Prime 330787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p47 .nil))))) (by decide +kernel)
private theorem p1323149 : Nat.Prime 1323149 :=
  certified_prime (a:=2) (f:=[(2, 2), (330787, 1)]) (.cons p2 (.cons p330787 .nil)) (by decide +kernel)
private theorem p6734828411 : Nat.Prime 6734828411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (509, 1), (1323149, 1)]) (.cons p2 (.cons p5 (.cons p509 (.cons p1323149 .nil)))) (by decide +kernel)
private theorem row20515 : Covered 20515 20516 :=
  one (certified_pair (j:=20515) (d:=57) p6734828297 p6734828411 (by decide +kernel))
private theorem p23387099 : Nat.Prime 23387099 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (53, 1), (733, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p53 (.cons p733 .nil))))) (by decide +kernel)
private theorem p1683871129 : Nat.Prime 1683871129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (23387099, 1)]) (.cons p2 (.cons p3 (.cons p23387099 .nil))) (by decide +kernel)
private theorem p6735484517 : Nat.Prime 6735484517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1683871129, 1)]) (.cons p2 (.cons p1683871129 .nil)) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p146423593 : Nat.Prime 146423593 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (7, 1), (113, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p857 .nil))))) (by decide +kernel)
private theorem p6735485279 : Nat.Prime 6735485279 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (23, 1), (146423593, 1)]) (.cons p2 (.cons p23 (.cons p146423593 .nil))) (by decide +kernel)
private theorem row20516 : Covered 20516 20517 :=
  one (certified_pair (j:=20516) (d:=381) p6735484517 p6735485279 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p267307 : Nat.Prime 267307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (23, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p149 .nil))))) (by decide +kernel)
private theorem p1603843 : Nat.Prime 1603843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (267307, 1)]) (.cons p2 (.cons p3 (.cons p267307 .nil))) (by decide +kernel)
private theorem p16038431 : Nat.Prime 16038431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1603843, 1)]) (.cons p2 (.cons p5 (.cons p1603843 .nil))) (by decide +kernel)
private theorem p6736141021 : Nat.Prime 6736141021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (16038431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p16038431 .nil))))) (by decide +kernel)
private theorem p630017 : Nat.Prime 630017 :=
  certified_prime (a:=3) (f:=[(2, 8), (23, 1), (107, 1)]) (.cons p2 (.cons p23 (.cons p107 .nil))) (by decide +kernel)
private theorem p41581123 : Nat.Prime 41581123 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (630017, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p630017 .nil)))) (by decide +kernel)
private theorem p6736141927 : Nat.Prime 6736141927 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (41581123, 1)]) (.cons p2 (.cons p3 (.cons p41581123 .nil))) (by decide +kernel)
private theorem row20517 : Covered 20517 20518 :=
  one (certified_pair (j:=20517) (d:=453) p6736141021 p6736141927 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p6736797257 : Nat.Prime 6736797257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (83, 1), (349, 1), (4153, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p349 (.cons p4153 .nil))))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p61681 : Nat.Prime 61681 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (5, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p257 .nil)))) (by decide +kernel)
private theorem p78334871 : Nat.Prime 78334871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (127, 1), (61681, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p61681 .nil)))) (by decide +kernel)
private theorem p6736798907 : Nat.Prime 6736798907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (78334871, 1)]) (.cons p2 (.cons p43 (.cons p78334871 .nil))) (by decide +kernel)
private theorem row20518 : Covered 20518 20519 :=
  one (certified_pair (j:=20518) (d:=825) p6736797257 p6736798907 (by decide +kernel))
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p20509 : Nat.Prime 20509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p1709 .nil))) (by decide +kernel)
private theorem p3568567 : Nat.Prime 3568567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (20509, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p20509 .nil)))) (by decide +kernel)
private theorem p6737454497 : Nat.Prime 6737454497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (59, 1), (3568567, 1)]) (.cons p2 (.cons p59 (.cons p3568567 .nil))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p24229 : Nat.Prime 24229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (673, 1)]) (.cons p2 (.cons p3 (.cons p673 .nil))) (by decide +kernel)
private theorem p6737454947 : Nat.Prime 6737454947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (257, 1), (541, 1), (24229, 1)]) (.cons p2 (.cons p257 (.cons p541 (.cons p24229 .nil)))) (by decide +kernel)
private theorem row20519 : Covered 20519 20520 :=
  one (certified_pair (j:=20519) (d:=225) p6737454497 p6737454947 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p43193021 : Nat.Prime 43193021 :=
  certified_prime (a:=26) (f:=[(2, 2), (5, 1), (13, 3), (983, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p983 .nil)))) (by decide +kernel)
private theorem p6738111277 : Nat.Prime 6738111277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43193021, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43193021 .nil)))) (by decide +kernel)
private theorem p10433 : Nat.Prime 10433 :=
  certified_prime (a:=3) (f:=[(2, 6), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p125197 : Nat.Prime 125197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (10433, 1)]) (.cons p2 (.cons p3 (.cons p10433 .nil))) (by decide +kernel)
private theorem p751183 : Nat.Prime 751183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (125197, 1)]) (.cons p2 (.cons p3 (.cons p125197 .nil))) (by decide +kernel)
private theorem p6738111511 : Nat.Prime 6738111511 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (23, 1), (751183, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 (.cons p751183 .nil)))))) (by decide +kernel)
private theorem row20520 : Covered 20520 20521 :=
  one (certified_pair (j:=20520) (d:=117) p6738111277 p6738111511 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p6738767843 : Nat.Prime 6738767843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (83, 1), (163, 1), (271, 1), (919, 1)]) (.cons p2 (.cons p83 (.cons p163 (.cons p271 (.cons p919 .nil))))) (by decide +kernel)
private theorem p34693 : Nat.Prime 34693 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p210586511 : Nat.Prime 210586511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (607, 1), (34693, 1)]) (.cons p2 (.cons p5 (.cons p607 (.cons p34693 .nil)))) (by decide +kernel)
private theorem p6738768353 : Nat.Prime 6738768353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (210586511, 1)]) (.cons p2 (.cons p210586511 .nil)) (by decide +kernel)
private theorem row20521 : Covered 20521 20522 :=
  one (certified_pair (j:=20521) (d:=255) p6738767843 p6738768353 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p40129 : Nat.Prime 40129 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6739424777 : Nat.Prime 6739424777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (2999, 1), (40129, 1)]) (.cons p2 (.cons p7 (.cons p2999 (.cons p40129 .nil)))) (by decide +kernel)
private theorem p55901 : Nat.Prime 55901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p30633749 : Nat.Prime 30633749 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (55901, 1)]) (.cons p2 (.cons p137 (.cons p55901 .nil))) (by decide +kernel)
private theorem p61267499 : Nat.Prime 61267499 :=
  certified_prime (a:=2) (f:=[(2, 1), (30633749, 1)]) (.cons p2 (.cons p30633749 .nil)) (by decide +kernel)
private theorem p6739424891 : Nat.Prime 6739424891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (61267499, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61267499 .nil)))) (by decide +kernel)
private theorem row20522 : Covered 20522 20523 :=
  one (certified_pair (j:=20522) (d:=57) p6739424777 p6739424891 (by decide +kernel))
private theorem p6791 : Nat.Prime 6791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p7877 : Nat.Prime 7877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p179 .nil))) (by decide +kernel)
private theorem p6740081083 : Nat.Prime 6740081083 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (6791, 1), (7877, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6791 (.cons p7877 .nil))))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p6740082121 : Nat.Prime 6740082121 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (59, 1), (613, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p613 (.cons p1553 .nil)))))) (by decide +kernel)
private theorem row20523 : Covered 20523 20524 :=
  one (certified_pair (j:=20523) (d:=519) p6740081083 p6740082121 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p6740736971 : Nat.Prime 6740736971 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11, 2), (19, 1), (101, 1), (2903, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p101 (.cons p2903 .nil)))))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p4629629 : Nat.Prime 4629629 :=
  certified_prime (a:=2) (f:=[(2, 2), (733, 1), (1579, 1)]) (.cons p2 (.cons p733 (.cons p1579 .nil))) (by decide +kernel)
private theorem p842592479 : Nat.Prime 842592479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (4629629, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p4629629 .nil)))) (by decide +kernel)
private theorem p6740739833 : Nat.Prime 6740739833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (842592479, 1)]) (.cons p2 (.cons p842592479 .nil)) (by decide +kernel)
private theorem row20524 : Covered 20524 20525 :=
  one (certified_pair (j:=20524) (d:=1431) p6740736971 p6740739833 (by decide +kernel))
private theorem p6741394661 : Nat.Prime 6741394661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (13, 1), (41, 1), (43, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p41 (.cons p43 (.cons p191 .nil)))))))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p6741395807 : Nat.Prime 6741395807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (191, 1), (3623, 1), (4871, 1)]) (.cons p2 (.cons p191 (.cons p3623 (.cons p4871 .nil)))) (by decide +kernel)
private theorem row20525 : Covered 20525 20526 :=
  one (certified_pair (j:=20525) (d:=573) p6741394661 p6741395807 (by decide +kernel))
private theorem p28751 : Nat.Prime 28751 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 4), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p6742051999 : Nat.Prime 6742051999 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (17, 1), (19, 1), (28751, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 (.cons p28751 .nil)))))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p963701 : Nat.Prime 963701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (23, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p419 .nil)))) (by decide +kernel)
private theorem p6742052197 : Nat.Prime 6742052197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (53, 1), (963701, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p963701 .nil))))) (by decide +kernel)
private theorem row20526 : Covered 20526 20527 :=
  one (certified_pair (j:=20526) (d:=99) p6742051999 p6742052197 (by decide +kernel))
private theorem p20521 : Nat.Prime 20521 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6742708097 : Nat.Prime 6742708097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (17, 1), (151, 1), (20521, 1)]) (.cons p2 (.cons p17 (.cons p151 (.cons p20521 .nil)))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p340369 : Nat.Prime 340369 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p6742709891 : Nat.Prime 6742709891 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (283, 1), (340369, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p283 (.cons p340369 .nil))))) (by decide +kernel)
private theorem row20527 : Covered 20527 20528 :=
  one (certified_pair (j:=20527) (d:=897) p6742708097 p6742709891 (by decide +kernel))
private theorem p168584137 : Nat.Prime 168584137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 2), (733, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p733 .nil))))) (by decide +kernel)
private theorem p6743365481 : Nat.Prime 6743365481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (168584137, 1)]) (.cons p2 (.cons p5 (.cons p168584137 .nil))) (by decide +kernel)
private theorem p3586897 : Nat.Prime 3586897 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (19, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3371683181 : Nat.Prime 3371683181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (3586897, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p3586897 .nil)))) (by decide +kernel)
private theorem p6743366363 : Nat.Prime 6743366363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3371683181, 1)]) (.cons p2 (.cons p3371683181 .nil)) (by decide +kernel)
private theorem row20528 : Covered 20528 20529 :=
  one (certified_pair (j:=20528) (d:=441) p6743365481 p6743366363 (by decide +kernel))
private theorem p1248893 : Nat.Prime 1248893 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (53, 1), (137, 1)]) (.cons p2 (.cons p43 (.cons p53 (.cons p137 .nil)))) (by decide +kernel)
private theorem p14986717 : Nat.Prime 14986717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1248893, 1)]) (.cons p2 (.cons p3 (.cons p1248893 .nil))) (by decide +kernel)
private theorem p6744022651 : Nat.Prime 6744022651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (14986717, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14986717 .nil)))) (by decide +kernel)
private theorem p8419 : Nat.Prime 8419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p33377 : Nat.Prime 33377 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p6744023113 : Nat.Prime 6744023113 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (8419, 1), (33377, 1)]) (.cons p2 (.cons p3 (.cons p8419 (.cons p33377 .nil)))) (by decide +kernel)
private theorem row20529 : Covered 20529 20530 :=
  one (certified_pair (j:=20529) (d:=231) p6744022651 p6744023113 (by decide +kernel))
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p47057 : Nat.Prime 47057 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (173, 1)]) (.cons p2 (.cons p17 (.cons p173 .nil))) (by decide +kernel)
private theorem p6744679811 : Nat.Prime 6744679811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (1303, 1), (47057, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1303 (.cons p47057 .nil))))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p6744679937 : Nat.Prime 6744679937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 9), (53, 1), (199, 1), (1249, 1)]) (.cons p2 (.cons p53 (.cons p199 (.cons p1249 .nil)))) (by decide +kernel)
private theorem row20530 : Covered 20530 20531 :=
  one (certified_pair (j:=20530) (d:=63) p6744679811 p6744679937 (by decide +kernel))
private theorem p13451 : Nat.Prime 13451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p26903 : Nat.Prime 26903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13451, 1)]) (.cons p2 (.cons p13451 .nil)) (by decide +kernel)
private theorem p5003959 : Nat.Prime 5003959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (26903, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p26903 .nil)))) (by decide +kernel)
private theorem p6745336733 : Nat.Prime 6745336733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (337, 1), (5003959, 1)]) (.cons p2 (.cons p337 (.cons p5003959 .nil))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p5507 : Nat.Prime 5507 :=
  certified_prime (a:=2) (f:=[(2, 1), (2753, 1)]) (.cons p2 (.cons p2753 .nil)) (by decide +kernel)
private theorem p6745337063 : Nat.Prime 6745337063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (523, 1), (1171, 1), (5507, 1)]) (.cons p2 (.cons p523 (.cons p1171 (.cons p5507 .nil)))) (by decide +kernel)
private theorem row20531 : Covered 20531 20532 :=
  one (certified_pair (j:=20531) (d:=165) p6745336733 p6745337063 (by decide +kernel))
private theorem p123553 : Nat.Prime 123553 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p86487101 : Nat.Prime 86487101 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 2), (7, 1), (123553, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p123553 .nil)))) (by decide +kernel)
private theorem p6745993879 : Nat.Prime 6745993879 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (86487101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p86487101 .nil)))) (by decide +kernel)
private theorem p60761 : Nat.Prime 60761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p121523 : Nat.Prime 121523 :=
  certified_prime (a:=2) (f:=[(2, 1), (60761, 1)]) (.cons p2 (.cons p60761 .nil)) (by decide +kernel)
private theorem p729139 : Nat.Prime 729139 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (121523, 1)]) (.cons p2 (.cons p3 (.cons p121523 .nil))) (by decide +kernel)
private theorem p6745994029 : Nat.Prime 6745994029 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 2), (257, 1), (729139, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p729139 .nil)))) (by decide +kernel)
private theorem row20532 : Covered 20532 20533 :=
  one (certified_pair (j:=20532) (d:=75) p6745993879 p6745994029 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p3050023 : Nat.Prime 3050023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p577 (.cons p881 .nil)))) (by decide +kernel)
private theorem p6746650877 : Nat.Prime 6746650877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (3050023, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p3050023 .nil)))) (by decide +kernel)
private theorem p19207 : Nat.Prime 19207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p17478371 : Nat.Prime 17478371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (19207, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19207 .nil))))) (by decide +kernel)
private theorem p6746651207 : Nat.Prime 6746651207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (193, 1), (17478371, 1)]) (.cons p2 (.cons p193 (.cons p17478371 .nil))) (by decide +kernel)
private theorem row20533 : Covered 20533 20534 :=
  one (certified_pair (j:=20533) (d:=165) p6746650877 p6746651207 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p550531 : Nat.Prime 550531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2039 .nil)))) (by decide +kernel)
private theorem p6747307937 : Nat.Prime 6747307937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (383, 1), (550531, 1)]) (.cons p2 (.cons p383 (.cons p550531 .nil))) (by decide +kernel)
private theorem p26729 : Nat.Prime 26729 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (257, 1)]) (.cons p2 (.cons p13 (.cons p257 .nil))) (by decide +kernel)
private theorem p6747308387 : Nat.Prime 6747308387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (19, 1), (73, 1), (26729, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p73 (.cons p26729 .nil)))))) (by decide +kernel)
private theorem row20534 : Covered 20534 20535 :=
  one (certified_pair (j:=20534) (d:=225) p6747307937 p6747308387 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p31123 : Nat.Prime 31123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p6747964369 : Nat.Prime 6747964369 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 4), (3, 1), (4517, 1), (31123, 1)]) (.cons p2 (.cons p3 (.cons p4517 (.cons p31123 .nil)))) (by decide +kernel)
private theorem p627251 : Nat.Prime 627251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p193 .nil)))) (by decide +kernel)
private theorem p6747966259 : Nat.Prime 6747966259 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (163, 1), (627251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p163 (.cons p627251 .nil))))) (by decide +kernel)
private theorem row20535 : Covered 20535 20536 :=
  one (certified_pair (j:=20535) (d:=945) p6747964369 p6747966259 (by decide +kernel))
private theorem p320113 : Nat.Prime 320113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6748622267 : Nat.Prime 6748622267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (83, 1), (127, 1), (320113, 1)]) (.cons p2 (.cons p83 (.cons p127 (.cons p320113 .nil)))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p35603 : Nat.Prime 35603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2543, 1)]) (.cons p2 (.cons p7 (.cons p2543 .nil))) (by decide +kernel)
private theorem p2349799 : Nat.Prime 2349799 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (35603, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p35603 .nil)))) (by decide +kernel)
private theorem p6748622729 : Nat.Prime 6748622729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (359, 1), (2349799, 1)]) (.cons p2 (.cons p359 (.cons p2349799 .nil))) (by decide +kernel)
private theorem row20536 : Covered 20536 20537 :=
  one (certified_pair (j:=20536) (d:=231) p6748622267 p6748622729 (by decide +kernel))
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2800531 : Nat.Prime 2800531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (29, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p6749279711 : Nat.Prime 6749279711 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (241, 1), (2800531, 1)]) (.cons p2 (.cons p5 (.cons p241 (.cons p2800531 .nil)))) (by decide +kernel)
private theorem p41077 : Nat.Prime 41077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p6749279717 : Nat.Prime 6749279717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41077, 2)]) (.cons p2 (.cons p41077 .nil)) (by decide +kernel)
private theorem row20537 : Covered 20537 20538 :=
  one (certified_pair (j:=20537) (d:=3) p6749279711 p6749279717 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p685969 : Nat.Prime 685969 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 1), (31, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p461 .nil)))) (by decide +kernel)
private theorem p6859691 : Nat.Prime 6859691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (685969, 1)]) (.cons p2 (.cons p5 (.cons p685969 .nil))) (by decide +kernel)
private theorem p13719383 : Nat.Prime 13719383 :=
  certified_prime (a:=5) (f:=[(2, 1), (6859691, 1)]) (.cons p2 (.cons p6859691 .nil)) (by decide +kernel)
private theorem p6749936437 : Nat.Prime 6749936437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (13719383, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p13719383 .nil)))) (by decide +kernel)
private theorem p34511 : Nat.Prime 34511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p374996527 : Nat.Prime 374996527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1811, 1), (34511, 1)]) (.cons p2 (.cons p3 (.cons p1811 (.cons p34511 .nil)))) (by decide +kernel)
private theorem p6749937487 : Nat.Prime 6749937487 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3, 2), (374996527, 1)]) (.cons p2 (.cons p3 (.cons p374996527 .nil))) (by decide +kernel)
private theorem row20538 : Covered 20538 20539 :=
  one (certified_pair (j:=20538) (d:=525) p6749936437 p6749937487 (by decide +kernel))
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p61211 : Nat.Prime 61211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (6121, 1)]) (.cons p2 (.cons p5 (.cons p6121 .nil))) (by decide +kernel)
private theorem p42725279 : Nat.Prime 42725279 :=
  certified_prime (a:=7) (f:=[(2, 1), (349, 1), (61211, 1)]) (.cons p2 (.cons p349 (.cons p61211 .nil))) (by decide +kernel)
private theorem p6750594083 : Nat.Prime 6750594083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (79, 1), (42725279, 1)]) (.cons p2 (.cons p79 (.cons p42725279 .nil))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p6750594401 : Nat.Prime 6750594401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 2), (11, 1), (401, 1), (1913, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p401 (.cons p1913 .nil))))) (by decide +kernel)
private theorem row20539 : Covered 20539 20540 :=
  one (certified_pair (j:=20539) (d:=159) p6750594083 p6750594401 (by decide +kernel))
private theorem p6961 : Nat.Prime 6961 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p242467 : Nat.Prime 242467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p251 .nil))))) (by decide +kernel)
private theorem p6751251149 : Nat.Prime 6751251149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (6961, 1), (242467, 1)]) (.cons p2 (.cons p6961 (.cons p242467 .nil))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p306875089 : Nat.Prime 306875089 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (13, 1), (53, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p1031 .nil))))) (by decide +kernel)
private theorem p6751251959 : Nat.Prime 6751251959 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (306875089, 1)]) (.cons p2 (.cons p11 (.cons p306875089 .nil))) (by decide +kernel)
private theorem row20540 : Covered 20540 20541 :=
  one (certified_pair (j:=20540) (d:=405) p6751251149 p6751251959 (by decide +kernel))
private theorem p18911 : Nat.Prime 18911 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p29753 : Nat.Prime 29753 :=
  certified_prime (a:=3) (f:=[(2, 3), (3719, 1)]) (.cons p2 (.cons p3719 .nil)) (by decide +kernel)
private theorem p6751907797 : Nat.Prime 6751907797 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (18911, 1), (29753, 1)]) (.cons p2 (.cons p3 (.cons p18911 (.cons p29753 .nil)))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p34483 : Nat.Prime 34483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p821 .nil)))) (by decide +kernel)
private theorem p10138003 : Nat.Prime 10138003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (34483, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p34483 .nil)))) (by decide +kernel)
private theorem p6751909999 : Nat.Prime 6751909999 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (37, 1), (10138003, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p10138003 .nil)))) (by decide +kernel)
private theorem row20541 : Covered 20541 20542 :=
  one (certified_pair (j:=20541) (d:=1101) p6751907797 p6751909999 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p6529 : Nat.Prime 6529 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p6752566019 : Nat.Prime 6752566019 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (11, 1), (53, 1), (887, 1), (6529, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p887 (.cons p6529 .nil))))) (by decide +kernel)
private theorem p10271 : Nat.Prime 10271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p20543 : Nat.Prime 20543 :=
  certified_prime (a:=5) (f:=[(2, 1), (10271, 1)]) (.cons p2 (.cons p10271 .nil)) (by decide +kernel)
private theorem p26377213 : Nat.Prime 26377213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (107, 1), (20543, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p20543 .nil)))) (by decide +kernel)
private theorem p6752566529 : Nat.Prime 6752566529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (26377213, 1)]) (.cons p2 (.cons p26377213 .nil)) (by decide +kernel)
private theorem row20542 : Covered 20542 20543 :=
  one (certified_pair (j:=20542) (d:=255) p6752566019 p6752566529 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p17509 : Nat.Prime 17509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p1459 .nil))) (by decide +kernel)
private theorem p3326711 : Nat.Prime 3326711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (17509, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p17509 .nil)))) (by decide +kernel)
private theorem p6753223331 : Nat.Prime 6753223331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (3326711, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p3326711 .nil))))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p844153 : Nat.Prime 844153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2069 .nil)))) (by decide +kernel)
private theorem p211038251 : Nat.Prime 211038251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (844153, 1)]) (.cons p2 (.cons p5 (.cons p844153 .nil))) (by decide +kernel)
private theorem p6753224033 : Nat.Prime 6753224033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (211038251, 1)]) (.cons p2 (.cons p211038251 .nil)) (by decide +kernel)
private theorem row20543 : Covered 20543 20544 :=
  one (certified_pair (j:=20543) (d:=351) p6753223331 p6753224033 (by decide +kernel))
private theorem p7405571 : Nat.Prime 7405571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (269, 1), (2753, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p2753 .nil)))) (by decide +kernel)
private theorem p59244569 : Nat.Prime 59244569 :=
  certified_prime (a:=3) (f:=[(2, 3), (7405571, 1)]) (.cons p2 (.cons p7405571 .nil)) (by decide +kernel)
private theorem p6753880867 : Nat.Prime 6753880867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (59244569, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p59244569 .nil)))) (by decide +kernel)
private theorem p2131907 : Nat.Prime 2131907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (59, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p59 (.cons p89 .nil))))) (by decide +kernel)
private theorem p6753881377 : Nat.Prime 6753881377 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (11, 1), (2131907, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2131907 .nil)))) (by decide +kernel)
private theorem row20544 : Covered 20544 20545 :=
  one (certified_pair (j:=20544) (d:=255) p6753880867 p6753881377 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p13003 : Nat.Prime 13003 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p197 .nil)))) (by decide +kernel)
private theorem p6754538381 : Nat.Prime 6754538381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (1367, 1), (13003, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1367 (.cons p13003 .nil))))) (by decide +kernel)
private theorem p1976167 : Nat.Prime 1976167 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (101, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p1087 .nil)))) (by decide +kernel)
private theorem p6754538807 : Nat.Prime 6754538807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1709, 1), (1976167, 1)]) (.cons p2 (.cons p1709 (.cons p1976167 .nil))) (by decide +kernel)
private theorem row20545 : Covered 20545 20546 :=
  one (certified_pair (j:=20545) (d:=213) p6754538381 p6754538807 (by decide +kernel))
private theorem p118429 : Nat.Prime 118429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (71, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p139 .nil)))) (by decide +kernel)
private theorem p1184291 : Nat.Prime 1184291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (118429, 1)]) (.cons p2 (.cons p5 (.cons p118429 .nil))) (by decide +kernel)
private theorem p108954773 : Nat.Prime 108954773 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1184291, 1)]) (.cons p2 (.cons p23 (.cons p1184291 .nil))) (by decide +kernel)
private theorem p6755195927 : Nat.Prime 6755195927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (108954773, 1)]) (.cons p2 (.cons p31 (.cons p108954773 .nil))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p28623713 : Nat.Prime 28623713 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (83, 1), (829, 1)]) (.cons p2 (.cons p13 (.cons p83 (.cons p829 .nil)))) (by decide +kernel)
private theorem p6755196269 : Nat.Prime 6755196269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (28623713, 1)]) (.cons p2 (.cons p59 (.cons p28623713 .nil))) (by decide +kernel)
private theorem row20546 : Covered 20546 20547 :=
  one (certified_pair (j:=20546) (d:=171) p6755195927 p6755196269 (by decide +kernel))
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3217073 : Nat.Prime 3217073 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (3001, 1)]) (.cons p2 (.cons p67 (.cons p3001 .nil))) (by decide +kernel)
private theorem p45039023 : Nat.Prime 45039023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3217073, 1)]) (.cons p2 (.cons p7 (.cons p3217073 .nil))) (by decide +kernel)
private theorem p6755853451 : Nat.Prime 6755853451 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (45039023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p45039023 .nil)))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p31277101 : Nat.Prime 31277101 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (137, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p761 .nil))))) (by decide +kernel)
private theorem p6755853817 : Nat.Prime 6755853817 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 3), (31277101, 1)]) (.cons p2 (.cons p3 (.cons p31277101 .nil))) (by decide +kernel)
private theorem row20547 : Covered 20547 20548 :=
  one (certified_pair (j:=20547) (d:=183) p6755853451 p6755853817 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6756510557 : Nat.Prime 6756510557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (97, 1), (3343, 1), (5209, 1)]) (.cons p2 (.cons p97 (.cons p3343 (.cons p5209 .nil)))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p7789 : Nat.Prime 7789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p311561 : Nat.Prime 311561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7789, 1)]) (.cons p2 (.cons p5 (.cons p7789 .nil))) (by decide +kernel)
private theorem p6756511847 : Nat.Prime 6756511847 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (1549, 1), (311561, 1)]) (.cons p2 (.cons p7 (.cons p1549 (.cons p311561 .nil)))) (by decide +kernel)
private theorem row20548 : Covered 20548 20549 :=
  one (certified_pair (j:=20548) (d:=645) p6756510557 p6756511847 (by decide +kernel))
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1334881 : Nat.Prime 1334881 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 4), (5, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p6757167623 : Nat.Prime 6757167623 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2531, 1), (1334881, 1)]) (.cons p2 (.cons p2531 (.cons p1334881 .nil))) (by decide +kernel)
private theorem p2792219 : Nat.Prime 2792219 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 2), (751, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p751 .nil)))) (by decide +kernel)
private theorem p6757169981 : Nat.Prime 6757169981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (2792219, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2792219 .nil)))) (by decide +kernel)
private theorem row20549 : Covered 20549 20550 :=
  one (certified_pair (j:=20549) (d:=1179) p6757167623 p6757169981 (by decide +kernel))
private theorem p230281 : Nat.Prime 230281 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p101 .nil))))) (by decide +kernel)
private theorem p6757826227 : Nat.Prime 6757826227 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (73, 1), (230281, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p73 (.cons p230281 .nil))))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p6757826641 : Nat.Prime 6757826641 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (41, 1), (229, 1), (2999, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p229 (.cons p2999 .nil)))))) (by decide +kernel)
private theorem row20550 : Covered 20550 20551 :=
  one (certified_pair (j:=20550) (d:=207) p6757826227 p6757826641 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p52807 : Nat.Prime 52807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p677 .nil)))) (by decide +kernel)
private theorem p211229 : Nat.Prime 211229 :=
  certified_prime (a:=2) (f:=[(2, 2), (52807, 1)]) (.cons p2 (.cons p52807 .nil)) (by decide +kernel)
private theorem p3379241543 : Nat.Prime 3379241543 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (421, 1), (211229, 1)]) (.cons p2 (.cons p19 (.cons p421 (.cons p211229 .nil)))) (by decide +kernel)
private theorem p6758483087 : Nat.Prime 6758483087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3379241543, 1)]) (.cons p2 (.cons p3379241543 .nil)) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p974969 : Nat.Prime 974969 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (2593, 1)]) (.cons p2 (.cons p47 (.cons p2593 .nil))) (by decide +kernel)
private theorem p6758485109 : Nat.Prime 6758485109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1733, 1), (974969, 1)]) (.cons p2 (.cons p1733 (.cons p974969 .nil))) (by decide +kernel)
private theorem row20551 : Covered 20551 20552 :=
  one (certified_pair (j:=20551) (d:=1011) p6758483087 p6758485109 (by decide +kernel))
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p88037 : Nat.Prime 88037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1693, 1)]) (.cons p2 (.cons p13 (.cons p1693 .nil))) (by decide +kernel)
private theorem p528223 : Nat.Prime 528223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (88037, 1)]) (.cons p2 (.cons p3 (.cons p88037 .nil))) (by decide +kernel)
private theorem p6759141509 : Nat.Prime 6759141509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (457, 1), (528223, 1)]) (.cons p2 (.cons p7 (.cons p457 (.cons p528223 .nil)))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p259967 : Nat.Prime 259967 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (31, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p599 .nil)))) (by decide +kernel)
private theorem p129983501 : Nat.Prime 129983501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (259967, 1)]) (.cons p2 (.cons p5 (.cons p259967 .nil))) (by decide +kernel)
private theorem p259967003 : Nat.Prime 259967003 :=
  certified_prime (a:=2) (f:=[(2, 1), (129983501, 1)]) (.cons p2 (.cons p129983501 .nil)) (by decide +kernel)
private theorem p6759142079 : Nat.Prime 6759142079 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (13, 1), (259967003, 1)]) (.cons p2 (.cons p13 (.cons p259967003 .nil))) (by decide +kernel)
private theorem row20552 : Covered 20552 20553 :=
  one (certified_pair (j:=20552) (d:=285) p6759141509 p6759142079 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p6759799141 : Nat.Prime 6759799141 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (53, 1), (743, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p743 (.cons p2861 .nil)))))) (by decide +kernel)
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p674227 : Nat.Prime 674227 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (5351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5351 .nil)))) (by decide +kernel)
private theorem p6759799903 : Nat.Prime 6759799903 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (557, 1), (674227, 1)]) (.cons p2 (.cons p3 (.cons p557 (.cons p674227 .nil)))) (by decide +kernel)
private theorem row20553 : Covered 20553 20554 :=
  one (certified_pair (j:=20553) (d:=381) p6759799141 p6759799903 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p13313 : Nat.Prime 13313 :=
  certified_prime (a:=3) (f:=[(2, 10), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p745529 : Nat.Prime 745529 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13313, 1)]) (.cons p2 (.cons p7 (.cons p13313 .nil))) (by decide +kernel)
private theorem p6760456973 : Nat.Prime 6760456973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2267, 1), (745529, 1)]) (.cons p2 (.cons p2267 (.cons p745529 .nil))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p18271507 : Nat.Prime 18271507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (101, 1), (2741, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p101 (.cons p2741 .nil))))) (by decide +kernel)
private theorem p6760457591 : Nat.Prime 6760457591 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (5, 1), (37, 1), (18271507, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p18271507 .nil)))) (by decide +kernel)
private theorem row20554 : Covered 20554 20555 :=
  one (certified_pair (j:=20554) (d:=309) p6760456973 p6760457591 (by decide +kernel))
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p6761115041 : Nat.Prime 6761115041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (19, 1), (541, 1), (4111, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p541 (.cons p4111 .nil))))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p14557 : Nat.Prime 14557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p1213 .nil))) (by decide +kernel)
private theorem p6761115107 : Nat.Prime 6761115107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (263, 1), (883, 1), (14557, 1)]) (.cons p2 (.cons p263 (.cons p883 (.cons p14557 .nil)))) (by decide +kernel)
private theorem row20555 : Covered 20555 20556 :=
  one (certified_pair (j:=20555) (d:=33) p6761115041 p6761115107 (by decide +kernel))
private theorem p38447 : Nat.Prime 38447 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (409, 1)]) (.cons p2 (.cons p47 (.cons p409 .nil))) (by decide +kernel)
private theorem p307577 : Nat.Prime 307577 :=
  certified_prime (a:=3) (f:=[(2, 3), (38447, 1)]) (.cons p2 (.cons p38447 .nil)) (by decide +kernel)
private theorem p6761772769 : Nat.Prime 6761772769 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 1), (229, 1), (307577, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p307577 .nil)))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p797567 : Nat.Prime 797567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (5179, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p5179 .nil)))) (by decide +kernel)
private theorem p6761773027 : Nat.Prime 6761773027 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 3), (157, 1), (797567, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p797567 .nil)))) (by decide +kernel)
private theorem row20556 : Covered 20556 20557 :=
  one (certified_pair (j:=20556) (d:=129) p6761772769 p6761773027 (by decide +kernel))
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p21017 : Nat.Prime 21017 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (71, 1)]) (.cons p2 (.cons p37 (.cons p71 .nil))) (by decide +kernel)
private theorem p845303741 : Nat.Prime 845303741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2011, 1), (21017, 1)]) (.cons p2 (.cons p5 (.cons p2011 (.cons p21017 .nil)))) (by decide +kernel)
private theorem p6762429929 : Nat.Prime 6762429929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (845303741, 1)]) (.cons p2 (.cons p845303741 .nil)) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p126019 : Nat.Prime 126019 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7001, 1)]) (.cons p2 (.cons p3 (.cons p7001 .nil))) (by decide +kernel)
private theorem p6762431579 : Nat.Prime 6762431579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (3833, 1), (126019, 1)]) (.cons p2 (.cons p7 (.cons p3833 (.cons p126019 .nil)))) (by decide +kernel)
private theorem row20557 : Covered 20557 20558 :=
  one (certified_pair (j:=20557) (d:=825) p6762429929 p6762431579 (by decide +kernel))
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p9173 : Nat.Prime 9173 :=
  certified_prime (a:=2) (f:=[(2, 2), (2293, 1)]) (.cons p2 (.cons p2293 .nil)) (by decide +kernel)
private theorem p6763087787 : Nat.Prime 6763087787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (4051, 1), (9173, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p4051 (.cons p9173 .nil))))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p699823 : Nat.Prime 699823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2287 .nil)))) (by decide +kernel)
private theorem p422693093 : Nat.Prime 422693093 :=
  certified_prime (a:=2) (f:=[(2, 2), (151, 1), (699823, 1)]) (.cons p2 (.cons p151 (.cons p699823 .nil))) (by decide +kernel)
private theorem p845386187 : Nat.Prime 845386187 :=
  certified_prime (a:=2) (f:=[(2, 1), (422693093, 1)]) (.cons p2 (.cons p422693093 .nil)) (by decide +kernel)
private theorem p6763089497 : Nat.Prime 6763089497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (845386187, 1)]) (.cons p2 (.cons p845386187 .nil)) (by decide +kernel)
private theorem row20558 : Covered 20558 20559 :=
  one (certified_pair (j:=20558) (d:=855) p6763087787 p6763089497 (by decide +kernel))
private theorem p77557 : Nat.Prime 77557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p281 .nil)))) (by decide +kernel)
private theorem p6763745971 : Nat.Prime 6763745971 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (17, 1), (19, 1), (77557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p77557 .nil)))))) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p6763747153 : Nat.Prime 6763747153 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (31, 1), (1753, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1753 (.cons p2593 .nil))))) (by decide +kernel)
private theorem row20559 : Covered 20559 20560 :=
  one (certified_pair (j:=20559) (d:=591) p6763745971 p6763747153 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p68449 : Nat.Prime 68449 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6764403977 : Nat.Prime 6764403977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (1123, 1), (68449, 1)]) (.cons p2 (.cons p11 (.cons p1123 (.cons p68449 .nil)))) (by decide +kernel)
private theorem p43543 : Nat.Prime 43543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p59 .nil)))) (by decide +kernel)
private theorem p6764405051 : Nat.Prime 6764405051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (239, 1), (43543, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p239 (.cons p43543 .nil))))) (by decide +kernel)
private theorem row20560 : Covered 20560 20561 :=
  one (certified_pair (j:=20560) (d:=537) p6764403977 p6764405051 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p10477 : Nat.Prime 10477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p6765061763 : Nat.Prime 6765061763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (499, 1), (647, 1), (10477, 1)]) (.cons p2 (.cons p499 (.cons p647 (.cons p10477 .nil)))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p270343 : Nat.Prime 270343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p653 .nil)))) (by decide +kernel)
private theorem p6765063233 : Nat.Prime 6765063233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (17, 1), (23, 1), (270343, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p270343 .nil)))) (by decide +kernel)
private theorem row20561 : Covered 20561 20562 :=
  one (certified_pair (j:=20561) (d:=735) p6765061763 p6765063233 (by decide +kernel))
private theorem p44909 : Nat.Prime 44909 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (109, 1)]) (.cons p2 (.cons p103 (.cons p109 .nil))) (by decide +kernel)
private theorem p6765720487 : Nat.Prime 6765720487 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (211, 1), (44909, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p211 (.cons p44909 .nil)))))) (by decide +kernel)
private theorem p112762009 : Nat.Prime 112762009 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1), (149, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p149 (.cons p457 .nil))))) (by decide +kernel)
private theorem p6765720541 : Nat.Prime 6765720541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (112762009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p112762009 .nil)))) (by decide +kernel)
private theorem row20562 : Covered 20562 20563 :=
  one (certified_pair (j:=20562) (d:=27) p6765720487 p6765720541 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p43801 : Nat.Prime 43801 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p6766378481 : Nat.Prime 6766378481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (1931, 1), (43801, 1)]) (.cons p2 (.cons p5 (.cons p1931 (.cons p43801 .nil)))) (by decide +kernel)
private theorem p282097 : Nat.Prime 282097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p6766378643 : Nat.Prime 6766378643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (67, 1), (179, 1), (282097, 1)]) (.cons p2 (.cons p67 (.cons p179 (.cons p282097 .nil)))) (by decide +kernel)
private theorem row20563 : Covered 20563 20564 :=
  one (certified_pair (j:=20563) (d:=81) p6766378481 p6766378643 (by decide +kernel))
private theorem p9151 : Nat.Prime 9151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p33613 : Nat.Prime 33613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p2801 .nil))) (by decide +kernel)
private theorem p6767036387 : Nat.Prime 6767036387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (9151, 1), (33613, 1)]) (.cons p2 (.cons p11 (.cons p9151 (.cons p33613 .nil)))) (by decide +kernel)
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p211469903 : Nat.Prime 211469903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (181, 1), (4909, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p181 (.cons p4909 .nil))))) (by decide +kernel)
private theorem p6767036897 : Nat.Prime 6767036897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (211469903, 1)]) (.cons p2 (.cons p211469903 .nil)) (by decide +kernel)
private theorem row20564 : Covered 20564 20565 :=
  one (certified_pair (j:=20564) (d:=255) p6767036387 p6767036897 (by decide +kernel))
private theorem p2369641 : Nat.Prime 2369641 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p6767694697 : Nat.Prime 6767694697 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (2369641, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p2369641 .nil))))) (by decide +kernel)
private theorem p75196609 : Nat.Prime 75196609 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (457, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p857 .nil)))) (by decide +kernel)
private theorem p6767694811 : Nat.Prime 6767694811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (75196609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p75196609 .nil)))) (by decide +kernel)
private theorem row20565 : Covered 20565 20566 :=
  one (certified_pair (j:=20565) (d:=57) p6767694697 p6767694811 (by decide +kernel))
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p120863441 : Nat.Prime 120863441 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (197, 1), (7669, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p7669 .nil)))) (by decide +kernel)
private theorem p6768352697 : Nat.Prime 6768352697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (120863441, 1)]) (.cons p2 (.cons p7 (.cons p120863441 .nil))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p14867 : Nat.Prime 14867 :=
  certified_prime (a:=2) (f:=[(2, 1), (7433, 1)]) (.cons p2 (.cons p7433 .nil)) (by decide +kernel)
private theorem p2527391 : Nat.Prime 2527391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (14867, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p14867 .nil)))) (by decide +kernel)
private theorem p6768353099 : Nat.Prime 6768353099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (103, 1), (2527391, 1)]) (.cons p2 (.cons p13 (.cons p103 (.cons p2527391 .nil)))) (by decide +kernel)
private theorem row20566 : Covered 20566 20567 :=
  one (certified_pair (j:=20566) (d:=201) p6768352697 p6768353099 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p138937 : Nat.Prime 138937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p827 .nil)))) (by decide +kernel)
private theorem p16672441 : Nat.Prime 16672441 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (138937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p138937 .nil)))) (by decide +kernel)
private theorem p6769011047 : Nat.Prime 6769011047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (16672441, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p16672441 .nil)))) (by decide +kernel)
private theorem p532993 : Nat.Prime 532993 :=
  certified_prime (a:=7) (f:=[(2, 9), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p6769011101 : Nat.Prime 6769011101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (127, 1), (532993, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p532993 .nil)))) (by decide +kernel)
private theorem row20567 : Covered 20567 20568 :=
  one (certified_pair (j:=20567) (d:=27) p6769011047 p6769011101 (by decide +kernel))
private theorem p144967 : Nat.Prime 144967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p653 .nil)))) (by decide +kernel)
private theorem p6769668967 : Nat.Prime 6769668967 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (181, 1), (144967, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p181 (.cons p144967 .nil))))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p38629 : Nat.Prime 38629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 .nil)))) (by decide +kernel)
private theorem p463549 : Nat.Prime 463549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (38629, 1)]) (.cons p2 (.cons p3 (.cons p38629 .nil))) (by decide +kernel)
private theorem p6769669597 : Nat.Prime 6769669597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1217, 1), (463549, 1)]) (.cons p2 (.cons p3 (.cons p1217 (.cons p463549 .nil)))) (by decide +kernel)
private theorem row20568 : Covered 20568 20569 :=
  one (certified_pair (j:=20568) (d:=315) p6769668967 p6769669597 (by decide +kernel))
private theorem p7965091 : Nat.Prime 7965091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (47, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p269 .nil)))))) (by decide +kernel)
private theorem p6770327351 : Nat.Prime 6770327351 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (17, 1), (7965091, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p7965091 .nil)))) (by decide +kernel)
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1692581923 : Nat.Prime 1692581923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (71, 1), (503, 1), (2633, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p503 (.cons p2633 .nil))))) (by decide +kernel)
private theorem p6770327693 : Nat.Prime 6770327693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1692581923, 1)]) (.cons p2 (.cons p1692581923 .nil)) (by decide +kernel)
private theorem row20569 : Covered 20569 20570 :=
  one (certified_pair (j:=20569) (d:=171) p6770327351 p6770327693 (by decide +kernel))
private theorem p15607 : Nat.Prime 15607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p156071 : Nat.Prime 156071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (15607, 1)]) (.cons p2 (.cons p5 (.cons p15607 .nil))) (by decide +kernel)
private theorem p18104237 : Nat.Prime 18104237 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (156071, 1)]) (.cons p2 (.cons p29 (.cons p156071 .nil))) (by decide +kernel)
private theorem p6770984639 : Nat.Prime 6770984639 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (17, 1), (18104237, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p18104237 .nil)))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p6770986949 : Nat.Prime 6770986949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (83, 1), (457, 1), (4057, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p457 (.cons p4057 .nil))))) (by decide +kernel)
private theorem row20570 : Covered 20570 20571 :=
  one (certified_pair (j:=20570) (d:=1155) p6770984639 p6770986949 (by decide +kernel))
private theorem p8298583 : Nat.Prime 8298583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (37, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p1289 .nil))))) (by decide +kernel)
private theorem p33194333 : Nat.Prime 33194333 :=
  certified_prime (a:=2) (f:=[(2, 2), (8298583, 1)]) (.cons p2 (.cons p8298583 .nil)) (by decide +kernel)
private theorem p6771643933 : Nat.Prime 6771643933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (33194333, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p33194333 .nil)))) (by decide +kernel)
private theorem p32381 : Nat.Prime 32381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1619, 1)]) (.cons p2 (.cons p5 (.cons p1619 .nil))) (by decide +kernel)
private theorem p376202459 : Nat.Prime 376202459 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (157, 1), (32381, 1)]) (.cons p2 (.cons p37 (.cons p157 (.cons p32381 .nil)))) (by decide +kernel)
private theorem p6771644263 : Nat.Prime 6771644263 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (376202459, 1)]) (.cons p2 (.cons p3 (.cons p376202459 .nil))) (by decide +kernel)
private theorem row20571 : Covered 20571 20572 :=
  one (certified_pair (j:=20571) (d:=165) p6771643933 p6771644263 (by decide +kernel))
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p6772302161 : Nat.Prime 6772302161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (23, 1), (31, 1), (9133, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p31 (.cons p9133 .nil)))))) (by decide +kernel)
private theorem p1183969 : Nat.Prime 1183969 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (4111, 1)]) (.cons p2 (.cons p3 (.cons p4111 .nil))) (by decide +kernel)
private theorem p260473181 : Nat.Prime 260473181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (1183969, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1183969 .nil)))) (by decide +kernel)
private theorem p6772302707 : Nat.Prime 6772302707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (260473181, 1)]) (.cons p2 (.cons p13 (.cons p260473181 .nil))) (by decide +kernel)
private theorem row20572 : Covered 20572 20573 :=
  one (certified_pair (j:=20572) (d:=273) p6772302161 p6772302707 (by decide +kernel))
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p6772960421 : Nat.Prime 6772960421 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (23, 1), (941, 1), (15647, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p941 (.cons p15647 .nil))))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p165817 : Nat.Prime 165817 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 2), (7, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p6772961183 : Nat.Prime 6772961183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (1571, 1), (165817, 1)]) (.cons p2 (.cons p13 (.cons p1571 (.cons p165817 .nil)))) (by decide +kernel)
private theorem row20573 : Covered 20573 20574 :=
  one (certified_pair (j:=20573) (d:=381) p6772960421 p6772961183 (by decide +kernel))
private theorem p6857 : Nat.Prime 6857 :=
  certified_prime (a:=3) (f:=[(2, 3), (857, 1)]) (.cons p2 (.cons p857 .nil)) (by decide +kernel)
private theorem p70558531 : Nat.Prime 70558531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 3), (6857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6857 .nil))))) (by decide +kernel)
private theorem p6773618977 : Nat.Prime 6773618977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (70558531, 1)]) (.cons p2 (.cons p3 (.cons p70558531 .nil))) (by decide +kernel)
private theorem p18211 : Nat.Prime 18211 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p607 .nil)))) (by decide +kernel)
private theorem p4479907 : Nat.Prime 4479907 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (18211, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p18211 .nil)))) (by decide +kernel)
private theorem p161276653 : Nat.Prime 161276653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4479907, 1)]) (.cons p2 (.cons p3 (.cons p4479907 .nil))) (by decide +kernel)
private theorem p6773619427 : Nat.Prime 6773619427 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (161276653, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p161276653 .nil)))) (by decide +kernel)
private theorem row20574 : Covered 20574 20575 :=
  one (certified_pair (j:=20574) (d:=225) p6773618977 p6773619427 (by decide +kernel))
private theorem p63311 : Nat.Prime 63311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p487 .nil)))) (by decide +kernel)
private theorem p6774277001 : Nat.Prime 6774277001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 3), (107, 1), (63311, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p63311 .nil)))) (by decide +kernel)
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p14231677 : Nat.Prime 14231677 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (331, 1), (3583, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p3583 .nil)))) (by decide +kernel)
private theorem p483877019 : Nat.Prime 483877019 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (14231677, 1)]) (.cons p2 (.cons p17 (.cons p14231677 .nil))) (by decide +kernel)
private theorem p6774278267 : Nat.Prime 6774278267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (483877019, 1)]) (.cons p2 (.cons p7 (.cons p483877019 .nil))) (by decide +kernel)
private theorem row20575 : Covered 20575 20576 :=
  one (certified_pair (j:=20575) (d:=633) p6774277001 p6774278267 (by decide +kernel))
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p6774935987 : Nat.Prime 6774935987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (37, 1), (197, 1), (5107, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p197 (.cons p5107 .nil)))))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p6774936209 : Nat.Prime 6774936209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (37, 1), (43, 1), (61, 1), (4363, 1)]) (.cons p2 (.cons p37 (.cons p43 (.cons p61 (.cons p4363 .nil))))) (by decide +kernel)
private theorem row20576 : Covered 20576 20577 :=
  one (certified_pair (j:=20576) (d:=111) p6774935987 p6774936209 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1894741 : Nat.Prime 1894741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1373 .nil))))) (by decide +kernel)
private theorem p6775593817 : Nat.Prime 6775593817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (149, 1), (1894741, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p1894741 .nil)))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p952967 : Nat.Prime 952967 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (43, 1), (1583, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p6775595371 : Nat.Prime 6775595371 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (79, 1), (952967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p952967 .nil))))) (by decide +kernel)
private theorem row20577 : Covered 20577 20578 :=
  one (certified_pair (j:=20577) (d:=777) p6775593817 p6775595371 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p22892741 : Nat.Prime 22892741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 3), (521, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p521 .nil)))) (by decide +kernel)
private theorem p6776251337 : Nat.Prime 6776251337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (37, 1), (22892741, 1)]) (.cons p2 (.cons p37 (.cons p22892741 .nil))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p572609 : Nat.Prime 572609 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (389, 1)]) (.cons p2 (.cons p23 (.cons p389 .nil))) (by decide +kernel)
private theorem p6776254907 : Nat.Prime 6776254907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (61, 1), (97, 1), (572609, 1)]) (.cons p2 (.cons p61 (.cons p97 (.cons p572609 .nil)))) (by decide +kernel)
private theorem row20578 : Covered 20578 20579 :=
  one (certified_pair (j:=20578) (d:=1785) p6776251337 p6776254907 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p18521 : Nat.Prime 18521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p463 .nil))) (by decide +kernel)
private theorem p2000269 : Nat.Prime 2000269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (18521, 1)]) (.cons p2 (.cons p3 (.cons p18521 .nil))) (by decide +kernel)
private theorem p6776911373 : Nat.Prime 6776911373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 2), (2000269, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2000269 .nil)))) (by decide +kernel)
private theorem p16871 : Nat.Prime 16871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p241 .nil)))) (by decide +kernel)
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p40169 : Nat.Prime 40169 :=
  certified_prime (a:=3) (f:=[(2, 3), (5021, 1)]) (.cons p2 (.cons p5021 .nil)) (by decide +kernel)
private theorem p6776911991 : Nat.Prime 6776911991 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (16871, 1), (40169, 1)]) (.cons p2 (.cons p5 (.cons p16871 (.cons p40169 .nil)))) (by decide +kernel)
private theorem row20579 : Covered 20579 20580 :=
  one (certified_pair (j:=20579) (d:=309) p6776911373 p6776911991 (by decide +kernel))
private theorem p197137 : Nat.Prime 197137 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (37, 2)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p6777570061 : Nat.Prime 6777570061 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (191, 1), (197137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p197137 .nil))))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p13441 : Nat.Prime 13441 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6777570487 : Nat.Prime 6777570487 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (2711, 1), (13441, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2711 (.cons p13441 .nil))))) (by decide +kernel)
private theorem row20580 : Covered 20580 20581 :=
  one (certified_pair (j:=20580) (d:=213) p6777570061 p6777570487 (by decide +kernel))
private theorem p77977 : Nat.Prime 77977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (19, 2)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p6778228703 : Nat.Prime 6778228703 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 2), (887, 1), (77977, 1)]) (.cons p2 (.cons p7 (.cons p887 (.cons p77977 .nil)))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p49669 : Nat.Prime 49669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4139, 1)]) (.cons p2 (.cons p3 (.cons p4139 .nil))) (by decide +kernel)
private theorem p6778229093 : Nat.Prime 6778229093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (109, 1), (313, 1), (49669, 1)]) (.cons p2 (.cons p109 (.cons p313 (.cons p49669 .nil)))) (by decide +kernel)
private theorem row20581 : Covered 20581 20582 :=
  one (certified_pair (j:=20581) (d:=195) p6778228703 p6778229093 (by decide +kernel))
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p635203 : Nat.Prime 635203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (1307, 1)]) (.cons p2 (.cons p3 (.cons p1307 .nil))) (by decide +kernel)
private theorem p6778886417 : Nat.Prime 6778886417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (23, 1), (29, 1), (635203, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p635203 .nil)))) (by decide +kernel)
private theorem p278279 : Nat.Prime 278279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p139 .nil))))) (by decide +kernel)
private theorem p556559 : Nat.Prime 556559 :=
  certified_prime (a:=11) (f:=[(2, 1), (278279, 1)]) (.cons p2 (.cons p278279 .nil)) (by decide +kernel)
private theorem p96841267 : Nat.Prime 96841267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (556559, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p556559 .nil)))) (by decide +kernel)
private theorem p6778888691 : Nat.Prime 6778888691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (96841267, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p96841267 .nil)))) (by decide +kernel)
private theorem row20582 : Covered 20582 20583 :=
  one (certified_pair (j:=20582) (d:=1137) p6778886417 p6778888691 (by decide +kernel))
private theorem p6779545741 : Nat.Prime 6779545741 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (113, 1), (157, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p113 (.cons p157 (.cons p193 .nil))))))) (by decide +kernel)
private theorem p1825403 : Nat.Prime 1825403 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (113, 1), (197, 1)]) (.cons p2 (.cons p41 (.cons p113 (.cons p197 .nil)))) (by decide +kernel)
private theorem p6779546743 : Nat.Prime 6779546743 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (619, 1), (1825403, 1)]) (.cons p2 (.cons p3 (.cons p619 (.cons p1825403 .nil)))) (by decide +kernel)
private theorem row20583 : Covered 20583 20584 :=
  one (certified_pair (j:=20583) (d:=501) p6779545741 p6779546743 (by decide +kernel))
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p139367 : Nat.Prime 139367 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (4099, 1)]) (.cons p2 (.cons p17 (.cons p4099 .nil))) (by decide +kernel)
private theorem p6780204551 : Nat.Prime 6780204551 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 2), (7, 1), (139, 1), (139367, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p139 (.cons p139367 .nil))))) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p6780205373 : Nat.Prime 6780205373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (443, 1), (1439, 1), (2659, 1)]) (.cons p2 (.cons p443 (.cons p1439 (.cons p2659 .nil)))) (by decide +kernel)
private theorem row20584 : Covered 20584 20585 :=
  one (certified_pair (j:=20584) (d:=411) p6780204551 p6780205373 (by decide +kernel))
private theorem p18481 : Nat.Prime 18481 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p36691 : Nat.Prime 36691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p6780863711 : Nat.Prime 6780863711 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (18481, 1), (36691, 1)]) (.cons p2 (.cons p5 (.cons p18481 (.cons p36691 .nil)))) (by decide +kernel)
private theorem p6780863717 : Nat.Prime 6780863717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (19, 2), (197, 2)]) (.cons p2 (.cons p11 (.cons p19 (.cons p197 .nil)))) (by decide +kernel)
private theorem row20585 : Covered 20585 20586 :=
  one (certified_pair (j:=20585) (d:=3) p6780863711 p6780863717 (by decide +kernel))
private theorem p2287963 : Nat.Prime 2287963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (7477, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p7477 .nil)))) (by decide +kernel)
private theorem p6781522333 : Nat.Prime 6781522333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (19, 1), (2287963, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p2287963 .nil))))) (by decide +kernel)
private theorem p41861251 : Nat.Prime 41861251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 4), (61, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p6781522663 : Nat.Prime 6781522663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 4), (41861251, 1)]) (.cons p2 (.cons p3 (.cons p41861251 .nil))) (by decide +kernel)
private theorem row20586 : Covered 20586 20587 :=
  one (certified_pair (j:=20586) (d:=165) p6781522333 p6781522663 (by decide +kernel))
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p142873 : Nat.Prime 142873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (5953, 1)]) (.cons p2 (.cons p3 (.cons p5953 .nil))) (by decide +kernel)
private theorem p6782181311 : Nat.Prime 6782181311 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (101, 1), (142873, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p101 (.cons p142873 .nil))))) (by decide +kernel)
private theorem p5147 : Nat.Prime 5147 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p31 (.cons p83 .nil))) (by decide +kernel)
private theorem p41177 : Nat.Prime 41177 :=
  certified_prime (a:=3) (f:=[(2, 3), (5147, 1)]) (.cons p2 (.cons p5147 .nil)) (by decide +kernel)
private theorem p6782181317 : Nat.Prime 6782181317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41177, 2)]) (.cons p2 (.cons p41177 .nil)) (by decide +kernel)
private theorem row20587 : Covered 20587 20588 :=
  one (certified_pair (j:=20587) (d:=3) p6782181311 p6782181317 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p2098651 : Nat.Prime 2098651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p823 .nil))))) (by decide +kernel)
private theorem p6782840033 : Nat.Prime 6782840033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (101, 1), (2098651, 1)]) (.cons p2 (.cons p101 (.cons p2098651 .nil))) (by decide +kernel)
private theorem p47459 : Nat.Prime 47459 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (389, 1)]) (.cons p2 (.cons p61 (.cons p389 .nil))) (by decide +kernel)
private theorem p678284029 : Nat.Prime 678284029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (397, 1), (47459, 1)]) (.cons p2 (.cons p3 (.cons p397 (.cons p47459 .nil)))) (by decide +kernel)
private theorem p6782840291 : Nat.Prime 6782840291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (678284029, 1)]) (.cons p2 (.cons p5 (.cons p678284029 .nil))) (by decide +kernel)
private theorem row20588 : Covered 20588 20589 :=
  one (certified_pair (j:=20588) (d:=129) p6782840033 p6782840291 (by decide +kernel))
private theorem p48299 : Nat.Prime 48299 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p41 .nil)))) (by decide +kernel)
private theorem p7341449 : Nat.Prime 7341449 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (48299, 1)]) (.cons p2 (.cons p19 (.cons p48299 .nil))) (by decide +kernel)
private theorem p6783498877 : Nat.Prime 6783498877 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (7341449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p7341449 .nil))))) (by decide +kernel)
private theorem p1803163 : Nat.Prime 1803163 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (43, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 (.cons p241 .nil))))) (by decide +kernel)
private theorem p6783499207 : Nat.Prime 6783499207 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (19, 1), (1803163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p1803163 .nil))))) (by decide +kernel)
private theorem row20589 : Covered 20589 20590 :=
  one (certified_pair (j:=20589) (d:=165) p6783498877 p6783499207 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p6784157201 : Nat.Prime 6784157201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (37, 1), (593, 1), (773, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p593 (.cons p773 .nil))))) (by decide +kernel)
private theorem p15889 : Nat.Prime 15889 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p11344747 : Nat.Prime 11344747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (15889, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p15889 .nil))))) (by decide +kernel)
private theorem p6784158707 : Nat.Prime 6784158707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (11344747, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p11344747 .nil)))) (by decide +kernel)
private theorem row20590 : Covered 20590 20591 :=
  one (certified_pair (j:=20590) (d:=753) p6784157201 p6784158707 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p12589 : Nat.Prime 12589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p1049 .nil))) (by decide +kernel)
private theorem p6784816373 : Nat.Prime 6784816373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (2011, 1), (12589, 1)]) (.cons p2 (.cons p67 (.cons p2011 (.cons p12589 .nil)))) (by decide +kernel)
private theorem p12517 : Nat.Prime 12517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p2603537 : Nat.Prime 2603537 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (12517, 1)]) (.cons p2 (.cons p13 (.cons p12517 .nil))) (by decide +kernel)
private theorem p6784817423 : Nat.Prime 6784817423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1303, 1), (2603537, 1)]) (.cons p2 (.cons p1303 (.cons p2603537 .nil))) (by decide +kernel)
private theorem row20591 : Covered 20591 20592 :=
  one (certified_pair (j:=20591) (d:=525) p6784816373 p6784817423 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p5799551 : Nat.Prime 5799551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (17, 1), (6823, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p6823 .nil)))) (by decide +kernel)
private theorem p6785474671 : Nat.Prime 6785474671 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (5799551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p5799551 .nil))))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p6785477077 : Nat.Prime 6785477077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 3), (883, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p883 (.cons p1867 .nil))))) (by decide +kernel)
private theorem row20592 : Covered 20592 20593 :=
  one (certified_pair (j:=20592) (d:=1203) p6785474671 p6785477077 (by decide +kernel))
private theorem p24481 : Nat.Prime 24481 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4847239 : Nat.Prime 4847239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (24481, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p24481 .nil)))) (by decide +kernel)
private theorem p135722693 : Nat.Prime 135722693 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4847239, 1)]) (.cons p2 (.cons p7 (.cons p4847239 .nil))) (by decide +kernel)
private theorem p6786134651 : Nat.Prime 6786134651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (135722693, 1)]) (.cons p2 (.cons p5 (.cons p135722693 .nil))) (by decide +kernel)
private theorem p5477 : Nat.Prime 5477 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p10220083 : Nat.Prime 10220083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1), (5477, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p5477 .nil)))) (by decide +kernel)
private theorem p6786135113 : Nat.Prime 6786135113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (83, 1), (10220083, 1)]) (.cons p2 (.cons p83 (.cons p10220083 .nil))) (by decide +kernel)
private theorem row20593 : Covered 20593 20594 :=
  one (certified_pair (j:=20593) (d:=231) p6786134651 p6786135113 (by decide +kernel))
private theorem p98717 : Nat.Prime 98717 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p37 .nil)))) (by decide +kernel)
private theorem p6786793751 : Nat.Prime 6786793751 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 5), (11, 1), (98717, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p98717 .nil)))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p23743 : Nat.Prime 23743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1319, 1)]) (.cons p2 (.cons p3 (.cons p1319 .nil))) (by decide +kernel)
private theorem p6786794093 : Nat.Prime 6786794093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (239, 1), (23743, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p239 (.cons p23743 .nil))))) (by decide +kernel)
private theorem row20594 : Covered 20594 20595 :=
  one (certified_pair (j:=20594) (d:=171) p6786793751 p6786794093 (by decide +kernel))
private theorem p79693 : Nat.Prime 79693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p229 .nil)))) (by decide +kernel)
private theorem p6787452811 : Nat.Prime 6787452811 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (167, 1), (79693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p167 (.cons p79693 .nil)))))) (by decide +kernel)
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p43867 : Nat.Prime 43867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2437, 1)]) (.cons p2 (.cons p3 (.cons p2437 .nil))) (by decide +kernel)
private theorem p6787453177 : Nat.Prime 6787453177 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (307, 1), (43867, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p307 (.cons p43867 .nil))))) (by decide +kernel)
private theorem row20595 : Covered 20595 20596 :=
  one (certified_pair (j:=20595) (d:=183) p6787452811 p6787453177 (by decide +kernel))
private theorem p84737 : Nat.Prime 84737 :=
  certified_prime (a:=3) (f:=[(2, 8), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p6788111597 : Nat.Prime 6788111597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (2861, 1), (84737, 1)]) (.cons p2 (.cons p7 (.cons p2861 (.cons p84737 .nil)))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p3394056299 : Nat.Prime 3394056299 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 2), (1657, 1), (2837, 1)]) (.cons p2 (.cons p19 (.cons p1657 (.cons p2837 .nil)))) (by decide +kernel)
private theorem p6788112599 : Nat.Prime 6788112599 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3394056299, 1)]) (.cons p2 (.cons p3394056299 .nil)) (by decide +kernel)
private theorem row20596 : Covered 20596 20597 :=
  one (certified_pair (j:=20596) (d:=501) p6788111597 p6788112599 (by decide +kernel))
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p6788770847 : Nat.Prime 6788770847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (67, 1), (277, 1), (1279, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p67 (.cons p277 (.cons p1279 .nil)))))) (by decide +kernel)
private theorem p1305533 : Nat.Prime 1305533 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (73, 1), (263, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p263 .nil)))) (by decide +kernel)
private theorem p339438581 : Nat.Prime 339438581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (1305533, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1305533 .nil)))) (by decide +kernel)
private theorem p6788771621 : Nat.Prime 6788771621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (339438581, 1)]) (.cons p2 (.cons p5 (.cons p339438581 .nil))) (by decide +kernel)
private theorem row20597 : Covered 20597 20598 :=
  one (certified_pair (j:=20597) (d:=387) p6788770847 p6788771621 (by decide +kernel))
private theorem p13729 : Nat.Prime 13729 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p59556403 : Nat.Prime 59556403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (241, 1), (13729, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p13729 .nil)))) (by decide +kernel)
private theorem p6789429943 : Nat.Prime 6789429943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (59556403, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p59556403 .nil)))) (by decide +kernel)
private theorem p317857 : Nat.Prime 317857 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p1271429 : Nat.Prime 1271429 :=
  certified_prime (a:=2) (f:=[(2, 2), (317857, 1)]) (.cons p2 (.cons p317857 .nil)) (by decide +kernel)
private theorem p6789430861 : Nat.Prime 6789430861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (89, 1), (1271429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p1271429 .nil))))) (by decide +kernel)
private theorem row20598 : Covered 20598 20599 :=
  one (certified_pair (j:=20598) (d:=459) p6789429943 p6789430861 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p179651 : Nat.Prime 179651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (3593, 1)]) (.cons p2 (.cons p5 (.cons p3593 .nil))) (by decide +kernel)
private theorem p6790089197 : Nat.Prime 6790089197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (859, 1), (179651, 1)]) (.cons p2 (.cons p11 (.cons p859 (.cons p179651 .nil)))) (by decide +kernel)
private theorem p11903 : Nat.Prime 11903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p541 .nil))) (by decide +kernel)
private theorem p71419 : Nat.Prime 71419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11903, 1)]) (.cons p2 (.cons p3 (.cons p11903 .nil))) (by decide +kernel)
private theorem p6790090007 : Nat.Prime 6790090007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (6791, 1), (71419, 1)]) (.cons p2 (.cons p7 (.cons p6791 (.cons p71419 .nil)))) (by decide +kernel)
private theorem row20599 : Covered 20599 20600 :=
  one (certified_pair (j:=20599) (d:=405) p6790089197 p6790090007 (by decide +kernel))
private theorem p8629 : Nat.Prime 8629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p5160143 : Nat.Prime 5160143 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (8629, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p8629 .nil)))) (by decide +kernel)
private theorem p6790748189 : Nat.Prime 6790748189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (47, 1), (5160143, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p5160143 .nil)))) (by decide +kernel)
private theorem p15241 : Nat.Prime 15241 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p222779 : Nat.Prime 222779 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (29, 1), (167, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p167 .nil)))) (by decide +kernel)
private theorem p6790749479 : Nat.Prime 6790749479 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (15241, 1), (222779, 1)]) (.cons p2 (.cons p15241 (.cons p222779 .nil))) (by decide +kernel)
private theorem row20600 : Covered 20600 20601 :=
  one (certified_pair (j:=20600) (d:=645) p6790748189 p6790749479 (by decide +kernel))
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p565950629 : Nat.Prime 565950629 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (457, 1), (3919, 1)]) (.cons p2 (.cons p79 (.cons p457 (.cons p3919 .nil)))) (by decide +kernel)
private theorem p6791407549 : Nat.Prime 6791407549 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (565950629, 1)]) (.cons p2 (.cons p3 (.cons p565950629 .nil))) (by decide +kernel)
private theorem p16811 : Nat.Prime 16811 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (41, 2)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p6791408647 : Nat.Prime 6791408647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (6121, 1), (16811, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6121 (.cons p16811 .nil))))) (by decide +kernel)
private theorem row20601 : Covered 20601 20602 :=
  one (certified_pair (j:=20601) (d:=549) p6791407549 p6791408647 (by decide +kernel))
private theorem p8807 : Nat.Prime 8807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p70457 : Nat.Prime 70457 :=
  certified_prime (a:=3) (f:=[(2, 3), (8807, 1)]) (.cons p2 (.cons p8807 .nil)) (by decide +kernel)
private theorem p563657 : Nat.Prime 563657 :=
  certified_prime (a:=3) (f:=[(2, 3), (70457, 1)]) (.cons p2 (.cons p70457 .nil)) (by decide +kernel)
private theorem p6792066851 : Nat.Prime 6792066851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (241, 1), (563657, 1)]) (.cons p2 (.cons p5 (.cons p241 (.cons p563657 .nil)))) (by decide +kernel)
private theorem p204679 : Nat.Prime 204679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (83, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p137 .nil)))) (by decide +kernel)
private theorem p6792067937 : Nat.Prime 6792067937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (17, 1), (61, 1), (204679, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p204679 .nil)))) (by decide +kernel)
private theorem row20602 : Covered 20602 20603 :=
  one (certified_pair (j:=20602) (d:=543) p6792066851 p6792067937 (by decide +kernel))
private theorem p178755959 : Nat.Prime 178755959 :=
  certified_prime (a:=7) (f:=[(2, 1), (59, 1), (311, 1), (4871, 1)]) (.cons p2 (.cons p59 (.cons p311 (.cons p4871 .nil)))) (by decide +kernel)
private theorem p6792726443 : Nat.Prime 6792726443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (178755959, 1)]) (.cons p2 (.cons p19 (.cons p178755959 .nil))) (by decide +kernel)
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p6792727 : Nat.Prime 6792727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (313, 1), (3617, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p3617 .nil)))) (by decide +kernel)
private theorem p6792727001 : Nat.Prime 6792727001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 3), (6792727, 1)]) (.cons p2 (.cons p5 (.cons p6792727 .nil))) (by decide +kernel)
private theorem row20603 : Covered 20603 20604 :=
  one (certified_pair (j:=20603) (d:=279) p6792726443 p6792727001 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p32141 : Nat.Prime 32141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1607, 1)]) (.cons p2 (.cons p5 (.cons p1607 .nil))) (by decide +kernel)
private theorem p35227 : Nat.Prime 35227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 .nil)))) (by decide +kernel)
private theorem p6793386043 : Nat.Prime 6793386043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (32141, 1), (35227, 1)]) (.cons p2 (.cons p3 (.cons p32141 (.cons p35227 .nil)))) (by decide +kernel)
private theorem p6793386121 : Nat.Prime 6793386121 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 3), (3, 2), (5, 1), (137, 1), (181, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p181 (.cons p761 .nil)))))) (by decide +kernel)
private theorem row20604 : Covered 20604 20605 :=
  one (certified_pair (j:=20604) (d:=39) p6793386043 p6793386121 (by decide +kernel))
private theorem p155741 : Nat.Prime 155741 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (13, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p599 .nil)))) (by decide +kernel)
private theorem p485288957 : Nat.Prime 485288957 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (41, 1), (155741, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p155741 .nil)))) (by decide +kernel)
private theorem p6794045399 : Nat.Prime 6794045399 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (7, 1), (485288957, 1)]) (.cons p2 (.cons p7 (.cons p485288957 .nil))) (by decide +kernel)
private theorem p196337 : Nat.Prime 196337 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1753, 1)]) (.cons p2 (.cons p7 (.cons p1753 .nil))) (by decide +kernel)
private theorem p6794045549 : Nat.Prime 6794045549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (211, 1), (196337, 1)]) (.cons p2 (.cons p41 (.cons p211 (.cons p196337 .nil)))) (by decide +kernel)
private theorem row20605 : Covered 20605 20606 :=
  one (certified_pair (j:=20605) (d:=75) p6794045399 p6794045549 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p243433 : Nat.Prime 243433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2921197 : Nat.Prime 2921197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (243433, 1)]) (.cons p2 (.cons p3 (.cons p243433 .nil))) (by decide +kernel)
private theorem p6794704223 : Nat.Prime 6794704223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1163, 1), (2921197, 1)]) (.cons p2 (.cons p1163 (.cons p2921197 .nil))) (by decide +kernel)
private theorem p25353379 : Nat.Prime 25353379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (653, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p653 (.cons p719 .nil)))) (by decide +kernel)
private theorem p6794705573 : Nat.Prime 6794705573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (25353379, 1)]) (.cons p2 (.cons p67 (.cons p25353379 .nil))) (by decide +kernel)
private theorem row20606 : Covered 20606 20607 :=
  one (certified_pair (j:=20606) (d:=675) p6794704223 p6794705573 (by decide +kernel))
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p334681 : Nat.Prime 334681 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (2789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2789 .nil)))) (by decide +kernel)
private theorem p283140127 : Nat.Prime 283140127 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (47, 1), (334681, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p334681 .nil)))) (by decide +kernel)
private theorem p6795363049 : Nat.Prime 6795363049 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (283140127, 1)]) (.cons p2 (.cons p3 (.cons p283140127 .nil))) (by decide +kernel)
private theorem p4699423 : Nat.Prime 4699423 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (19, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p6795365659 : Nat.Prime 6795365659 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (241, 1), (4699423, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p4699423 .nil)))) (by decide +kernel)
private theorem row20607 : Covered 20607 20608 :=
  one (certified_pair (j:=20607) (d:=1305) p6795363049 p6795365659 (by decide +kernel))
private theorem p8243 : Nat.Prime 8243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p317 .nil))) (by decide +kernel)
private theorem p679602379 : Nat.Prime 679602379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (151, 1), (8243, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p151 (.cons p8243 .nil)))))) (by decide +kernel)
private theorem p6796023791 : Nat.Prime 6796023791 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (679602379, 1)]) (.cons p2 (.cons p5 (.cons p679602379 .nil))) (by decide +kernel)
private theorem p19867 : Nat.Prime 19867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p6796023893 : Nat.Prime 6796023893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (643, 1), (19867, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p643 (.cons p19867 .nil))))) (by decide +kernel)
private theorem row20608 : Covered 20608 20609 :=
  one (certified_pair (j:=20608) (d:=51) p6796023791 p6796023893 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p497561 : Nat.Prime 497561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (1777, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1777 .nil)))) (by decide +kernel)
private theorem p3398341631 : Nat.Prime 3398341631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (683, 1), (497561, 1)]) (.cons p2 (.cons p5 (.cons p683 (.cons p497561 .nil)))) (by decide +kernel)
private theorem p6796683263 : Nat.Prime 6796683263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3398341631, 1)]) (.cons p2 (.cons p3398341631 .nil)) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p63131 : Nat.Prime 63131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p107 .nil)))) (by decide +kernel)
private theorem p6796683461 : Nat.Prime 6796683461 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (769, 1), (63131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p769 (.cons p63131 .nil))))) (by decide +kernel)
private theorem row20609 : Covered 20609 20610 :=
  one (certified_pair (j:=20609) (d:=99) p6796683263 p6796683461 (by decide +kernel))
private theorem p233201 : Nat.Prime 233201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6797342749 : Nat.Prime 6797342749 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (347, 1), (233201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p347 (.cons p233201 .nil))))) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p8782097 : Nat.Prime 8782097 :=
  certified_prime (a:=3) (f:=[(2, 4), (263, 1), (2087, 1)]) (.cons p2 (.cons p263 (.cons p2087 .nil))) (by decide +kernel)
private theorem p6797343079 : Nat.Prime 6797343079 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 2), (43, 1), (8782097, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p8782097 .nil)))) (by decide +kernel)
private theorem row20610 : Covered 20610 20611 :=
  one (certified_pair (j:=20610) (d:=165) p6797342749 p6797343079 (by decide +kernel))
private theorem p835957 : Nat.Prime 835957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (2111, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2111 .nil)))) (by decide +kernel)
private theorem p3399001163 : Nat.Prime 3399001163 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (107, 1), (835957, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p835957 .nil)))) (by decide +kernel)
private theorem p6798002327 : Nat.Prime 6798002327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3399001163, 1)]) (.cons p2 (.cons p3399001163 .nil)) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p6798002669 : Nat.Prime 6798002669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (431, 1), (1279, 1), (3083, 1)]) (.cons p2 (.cons p431 (.cons p1279 (.cons p3083 .nil)))) (by decide +kernel)
private theorem row20611 : Covered 20611 20612 :=
  one (certified_pair (j:=20611) (d:=171) p6798002327 p6798002669 (by decide +kernel))
private theorem p5669 : Nat.Prime 5669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p109 .nil))) (by decide +kernel)
private theorem p6798661631 : Nat.Prime 6798661631 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (43, 1), (2789, 1), (5669, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p2789 (.cons p5669 .nil))))) (by decide +kernel)
private theorem p26449 : Nat.Prime 26449 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p154515059 : Nat.Prime 154515059 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1), (26449, 1)]) (.cons p2 (.cons p23 (.cons p127 (.cons p26449 .nil)))) (by decide +kernel)
private theorem p6798662597 : Nat.Prime 6798662597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (154515059, 1)]) (.cons p2 (.cons p11 (.cons p154515059 .nil))) (by decide +kernel)
private theorem row20612 : Covered 20612 20613 :=
  one (certified_pair (j:=20612) (d:=483) p6798661631 p6798662597 (by decide +kernel))
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p125913343 : Nat.Prime 125913343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (241, 1), (4583, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p241 (.cons p4583 .nil))))) (by decide +kernel)
private theorem p6799320523 : Nat.Prime 6799320523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (125913343, 1)]) (.cons p2 (.cons p3 (.cons p125913343 .nil))) (by decide +kernel)
private theorem p6799323001 : Nat.Prime 6799323001 :=
  certified_prime_with_fuel (fuel:=33) (a:=41) (f:=[(2, 3), (3, 1), (5, 3), (31, 1), (113, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p113 (.cons p647 .nil)))))) (by decide +kernel)
private theorem row20613 : Covered 20613 20614 :=
  one (certified_pair (j:=20613) (d:=1239) p6799320523 p6799323001 (by decide +kernel))
private theorem p17258833 : Nat.Prime 17258833 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 5), (23, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p193 .nil)))) (by decide +kernel)
private theorem p6799980203 : Nat.Prime 6799980203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (197, 1), (17258833, 1)]) (.cons p2 (.cons p197 (.cons p17258833 .nil))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6799982681 : Nat.Prime 6799982681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (53, 1), (107, 1), (967, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p53 (.cons p107 (.cons p967 .nil)))))) (by decide +kernel)
private theorem row20614 : Covered 20614 20615 :=
  one (certified_pair (j:=20614) (d:=1239) p6799980203 p6799982681 (by decide +kernel))
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p85008013 : Nat.Prime 85008013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1031, 1), (6871, 1)]) (.cons p2 (.cons p3 (.cons p1031 (.cons p6871 .nil)))) (by decide +kernel)
private theorem p340032053 : Nat.Prime 340032053 :=
  certified_prime (a:=2) (f:=[(2, 2), (85008013, 1)]) (.cons p2 (.cons p85008013 .nil)) (by decide +kernel)
private theorem p6800641061 : Nat.Prime 6800641061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (340032053, 1)]) (.cons p2 (.cons p5 (.cons p340032053 .nil))) (by decide +kernel)
private theorem p5520001 : Nat.Prime 5520001 :=
  certified_prime (a:=37) (f:=[(2, 7), (3, 1), (5, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p485760089 : Nat.Prime 485760089 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (5520001, 1)]) (.cons p2 (.cons p11 (.cons p5520001 .nil))) (by decide +kernel)
private theorem p6800641247 : Nat.Prime 6800641247 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (485760089, 1)]) (.cons p2 (.cons p7 (.cons p485760089 .nil))) (by decide +kernel)
private theorem row20615 : Covered 20615 20616 :=
  one (certified_pair (j:=20615) (d:=93) p6800641061 p6800641247 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p245251 : Nat.Prime 245251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p6801300733 : Nat.Prime 6801300733 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (2311, 1), (245251, 1)]) (.cons p2 (.cons p3 (.cons p2311 (.cons p245251 .nil)))) (by decide +kernel)
private theorem p308701 : Nat.Prime 308701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (7, 3)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p11113237 : Nat.Prime 11113237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (308701, 1)]) (.cons p2 (.cons p3 (.cons p308701 .nil))) (by decide +kernel)
private theorem p377850059 : Nat.Prime 377850059 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (11113237, 1)]) (.cons p2 (.cons p17 (.cons p11113237 .nil))) (by decide +kernel)
private theorem p6801301063 : Nat.Prime 6801301063 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (377850059, 1)]) (.cons p2 (.cons p3 (.cons p377850059 .nil))) (by decide +kernel)
private theorem row20616 : Covered 20616 20617 :=
  one (certified_pair (j:=20616) (d:=165) p6801300733 p6801301063 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p248537 : Nat.Prime 248537 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (661, 1)]) (.cons p2 (.cons p47 (.cons p661 .nil))) (by decide +kernel)
private theorem p6801960617 : Nat.Prime 6801960617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (311, 1), (248537, 1)]) (.cons p2 (.cons p11 (.cons p311 (.cons p248537 .nil)))) (by decide +kernel)
private theorem p397543 : Nat.Prime 397543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1123 .nil)))) (by decide +kernel)
private theorem p6801960731 : Nat.Prime 6801960731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (59, 1), (397543, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p59 (.cons p397543 .nil))))) (by decide +kernel)
private theorem row20617 : Covered 20617 20618 :=
  one (certified_pair (j:=20617) (d:=57) p6801960617 p6801960731 (by decide +kernel))
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p18313 : Nat.Prime 18313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p6802620233 : Nat.Prime 6802620233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (59, 1), (787, 1), (18313, 1)]) (.cons p2 (.cons p59 (.cons p787 (.cons p18313 .nil)))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p35911 : Nat.Prime 35911 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p6802620731 : Nat.Prime 6802620731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (997, 1), (35911, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p997 (.cons p35911 .nil))))) (by decide +kernel)
private theorem row20618 : Covered 20618 20619 :=
  one (certified_pair (j:=20618) (d:=249) p6802620233 p6802620731 (by decide +kernel))
private theorem p6803280151 : Nat.Prime 6803280151 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (31, 1), (89, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 (.cons p89 (.cons p967 .nil))))))) (by decide +kernel)
private theorem p43397 : Nat.Prime 43397 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (571, 1)]) (.cons p2 (.cons p19 (.cons p571 .nil))) (by decide +kernel)
private theorem p347177 : Nat.Prime 347177 :=
  certified_prime (a:=3) (f:=[(2, 3), (43397, 1)]) (.cons p2 (.cons p43397 .nil)) (by decide +kernel)
private theorem p6803280493 : Nat.Prime 6803280493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (71, 1), (347177, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p71 (.cons p347177 .nil))))) (by decide +kernel)
private theorem row20619 : Covered 20619 20620 :=
  one (certified_pair (j:=20619) (d:=171) p6803280151 p6803280493 (by decide +kernel))
private theorem p2303297 : Nat.Prime 2303297 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p6803939339 : Nat.Prime 6803939339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (211, 1), (2303297, 1)]) (.cons p2 (.cons p7 (.cons p211 (.cons p2303297 .nil)))) (by decide +kernel)
private theorem p4452841 : Nat.Prime 4452841 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 3), (5, 1), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p6803941049 : Nat.Prime 6803941049 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (191, 1), (4452841, 1)]) (.cons p2 (.cons p191 (.cons p4452841 .nil))) (by decide +kernel)
private theorem row20620 : Covered 20620 20621 :=
  one (certified_pair (j:=20620) (d:=855) p6803939339 p6803941049 (by decide +kernel))
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p7839401 : Nat.Prime 7839401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (19, 1), (2063, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2063 .nil)))) (by decide +kernel)
private theorem p486042863 : Nat.Prime 486042863 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (7839401, 1)]) (.cons p2 (.cons p31 (.cons p7839401 .nil))) (by decide +kernel)
private theorem p6804600083 : Nat.Prime 6804600083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (486042863, 1)]) (.cons p2 (.cons p7 (.cons p486042863 .nil))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p22383553 : Nat.Prime 22383553 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (73, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p6804600113 : Nat.Prime 6804600113 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (19, 1), (22383553, 1)]) (.cons p2 (.cons p19 (.cons p22383553 .nil))) (by decide +kernel)
private theorem row20621 : Covered 20621 20622 :=
  one (certified_pair (j:=20621) (d:=15) p6804600083 p6804600113 (by decide +kernel))
private theorem p1134209953 : Nat.Prime 1134209953 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (29, 1), (79, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p79 (.cons p191 .nil))))) (by decide +kernel)
private theorem p6805259719 : Nat.Prime 6805259719 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1134209953, 1)]) (.cons p2 (.cons p3 (.cons p1134209953 .nil))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p12073 : Nat.Prime 12073 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p6805260349 : Nat.Prime 6805260349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (107, 1), (439, 1), (12073, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p439 (.cons p12073 .nil))))) (by decide +kernel)
private theorem row20622 : Covered 20622 20623 :=
  one (certified_pair (j:=20622) (d:=315) p6805259719 p6805260349 (by decide +kernel))
private theorem p10249879 : Nat.Prime 10249879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (317, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p317 .nil)))) (by decide +kernel)
private theorem p6805919657 : Nat.Prime 6805919657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (83, 1), (10249879, 1)]) (.cons p2 (.cons p83 (.cons p10249879 .nil))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p7673 : Nat.Prime 7673 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p137 .nil))) (by decide +kernel)
private theorem p179103167 : Nat.Prime 179103167 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1061, 1), (7673, 1)]) (.cons p2 (.cons p11 (.cons p1061 (.cons p7673 .nil)))) (by decide +kernel)
private theorem p6805920347 : Nat.Prime 6805920347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (179103167, 1)]) (.cons p2 (.cons p19 (.cons p179103167 .nil))) (by decide +kernel)
private theorem row20623 : Covered 20623 20624 :=
  one (certified_pair (j:=20623) (d:=345) p6805919657 p6805920347 (by decide +kernel))
private theorem p8291 : Nat.Prime 8291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p829 .nil))) (by decide +kernel)
private theorem p85082243 : Nat.Prime 85082243 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (733, 1), (8291, 1)]) (.cons p2 (.cons p7 (.cons p733 (.cons p8291 .nil)))) (by decide +kernel)
private theorem p6806579441 : Nat.Prime 6806579441 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (85082243, 1)]) (.cons p2 (.cons p5 (.cons p85082243 .nil))) (by decide +kernel)
private theorem p5101 : Nat.Prime 5101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p33359 : Nat.Prime 33359 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (1283, 1)]) (.cons p2 (.cons p13 (.cons p1283 .nil))) (by decide +kernel)
private theorem p667181 : Nat.Prime 667181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (33359, 1)]) (.cons p2 (.cons p5 (.cons p33359 .nil))) (by decide +kernel)
private theorem p6806580563 : Nat.Prime 6806580563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5101, 1), (667181, 1)]) (.cons p2 (.cons p5101 (.cons p667181 .nil))) (by decide +kernel)
private theorem row20624 : Covered 20624 20625 :=
  one (certified_pair (j:=20624) (d:=561) p6806579441 p6806580563 (by decide +kernel))
private theorem p1020269 : Nat.Prime 1020269 :=
  certified_prime (a:=2) (f:=[(2, 2), (379, 1), (673, 1)]) (.cons p2 (.cons p379 (.cons p673 .nil))) (by decide +kernel)
private theorem p2040539 : Nat.Prime 2040539 :=
  certified_prime (a:=2) (f:=[(2, 1), (1020269, 1)]) (.cons p2 (.cons p1020269 .nil)) (by decide +kernel)
private theorem p4081079 : Nat.Prime 4081079 :=
  certified_prime (a:=7) (f:=[(2, 1), (2040539, 1)]) (.cons p2 (.cons p2040539 .nil)) (by decide +kernel)
private theorem p1134539963 : Nat.Prime 1134539963 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (4081079, 1)]) (.cons p2 (.cons p139 (.cons p4081079 .nil))) (by decide +kernel)
private theorem p6807239779 : Nat.Prime 6807239779 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1134539963, 1)]) (.cons p2 (.cons p3 (.cons p1134539963 .nil))) (by decide +kernel)
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p445967 : Nat.Prime 445967 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (7193, 1)]) (.cons p2 (.cons p31 (.cons p7193 .nil))) (by decide +kernel)
private theorem p6807240289 : Nat.Prime 6807240289 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 2), (53, 1), (445967, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p445967 .nil)))) (by decide +kernel)
private theorem row20625 : Covered 20625 20626 :=
  one (certified_pair (j:=20625) (d:=255) p6807239779 p6807240289 (by decide +kernel))
private theorem p14897 : Nat.Prime 14897 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p6807899207 : Nat.Prime 6807899207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (2753, 1), (14897, 1)]) (.cons p2 (.cons p83 (.cons p2753 (.cons p14897 .nil)))) (by decide +kernel)
private theorem p386549 : Nat.Prime 386549 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (2357, 1)]) (.cons p2 (.cons p41 (.cons p2357 .nil))) (by decide +kernel)
private theorem p6807900989 : Nat.Prime 6807900989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (37, 1), (386549, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 (.cons p386549 .nil))))) (by decide +kernel)
private theorem row20626 : Covered 20626 20627 :=
  one (certified_pair (j:=20626) (d:=891) p6807899207 p6807900989 (by decide +kernel))
private theorem p119869 : Nat.Prime 119869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1427 .nil)))) (by decide +kernel)
private theorem p17021399 : Nat.Prime 17021399 :=
  certified_prime (a:=13) (f:=[(2, 1), (71, 1), (119869, 1)]) (.cons p2 (.cons p71 (.cons p119869 .nil))) (by decide +kernel)
private theorem p851069951 : Nat.Prime 851069951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (17021399, 1)]) (.cons p2 (.cons p5 (.cons p17021399 .nil))) (by decide +kernel)
private theorem p6808559609 : Nat.Prime 6808559609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (851069951, 1)]) (.cons p2 (.cons p851069951 .nil)) (by decide +kernel)
private theorem p347411 : Nat.Prime 347411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (709, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p709 .nil)))) (by decide +kernel)
private theorem p6808560779 : Nat.Prime 6808560779 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (239, 1), (347411, 1)]) (.cons p2 (.cons p41 (.cons p239 (.cons p347411 .nil)))) (by decide +kernel)
private theorem row20627 : Covered 20627 20628 :=
  one (certified_pair (j:=20627) (d:=585) p6808559609 p6808560779 (by decide +kernel))
private theorem p189145001 : Nat.Prime 189145001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 4), (11, 1), (19, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p181 .nil))))) (by decide +kernel)
private theorem p1134870007 : Nat.Prime 1134870007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (189145001, 1)]) (.cons p2 (.cons p3 (.cons p189145001 .nil))) (by decide +kernel)
private theorem p6809220043 : Nat.Prime 6809220043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1134870007, 1)]) (.cons p2 (.cons p3 (.cons p1134870007 .nil))) (by decide +kernel)
private theorem p6809220601 : Nat.Prime 6809220601 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (13, 1), (311, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p311 (.cons p401 .nil))))))) (by decide +kernel)
private theorem row20628 : Covered 20628 20629 :=
  one (certified_pair (j:=20628) (d:=279) p6809220043 p6809220601 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p89533 : Nat.Prime 89533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (829, 1)]) (.cons p2 (.cons p3 (.cons p829 .nil))) (by decide +kernel)
private theorem p6809879981 : Nat.Prime 6809879981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (3803, 1), (89533, 1)]) (.cons p2 (.cons p5 (.cons p3803 (.cons p89533 .nil)))) (by decide +kernel)
private theorem p38851 : Nat.Prime 38851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p87641 : Nat.Prime 87641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p6809880983 : Nat.Prime 6809880983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (38851, 1), (87641, 1)]) (.cons p2 (.cons p38851 (.cons p87641 .nil))) (by decide +kernel)
private theorem row20629 : Covered 20629 20630 :=
  one (certified_pair (j:=20629) (d:=501) p6809879981 p6809880983 (by decide +kernel))
private theorem p262651 : Nat.Prime 262651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p103 .nil))))) (by decide +kernel)
private theorem p6810540431 : Nat.Prime 6810540431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (2593, 1), (262651, 1)]) (.cons p2 (.cons p5 (.cons p2593 (.cons p262651 .nil)))) (by decide +kernel)
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p32125193 : Nat.Prime 32125193 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (79, 1), (4621, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p4621 .nil)))) (by decide +kernel)
private theorem p6810540917 : Nat.Prime 6810540917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (53, 1), (32125193, 1)]) (.cons p2 (.cons p53 (.cons p32125193 .nil))) (by decide +kernel)
private theorem row20630 : Covered 20630 20631 :=
  one (certified_pair (j:=20630) (d:=243) p6810540431 p6810540917 (by decide +kernel))
private theorem p365251 : Nat.Prime 365251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p487 .nil)))) (by decide +kernel)
private theorem p81085723 : Nat.Prime 81085723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (365251, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p365251 .nil)))) (by decide +kernel)
private theorem p6811200733 : Nat.Prime 6811200733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (81085723, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p81085723 .nil)))) (by decide +kernel)
private theorem p824401 : Nat.Prime 824401 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (5, 2), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p6811201063 : Nat.Prime 6811201063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 5), (17, 1), (824401, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p824401 .nil)))) (by decide +kernel)
private theorem row20631 : Covered 20631 20632 :=
  one (certified_pair (j:=20631) (d:=165) p6811200733 p6811201063 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p5333 : Nat.Prime 5333 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p10667 : Nat.Prime 10667 :=
  certified_prime (a:=2) (f:=[(2, 1), (5333, 1)]) (.cons p2 (.cons p5333 .nil)) (by decide +kernel)
private theorem p106435327 : Nat.Prime 106435327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1663, 1), (10667, 1)]) (.cons p2 (.cons p3 (.cons p1663 (.cons p10667 .nil)))) (by decide +kernel)
private theorem p6811860929 : Nat.Prime 6811860929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (106435327, 1)]) (.cons p2 (.cons p106435327 .nil)) (by decide +kernel)
private theorem p21154849 : Nat.Prime 21154849 :=
  certified_prime (a:=41) (f:=[(2, 5), (3, 1), (11, 1), (13, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p23 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p6811861379 : Nat.Prime 6811861379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (21154849, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p21154849 .nil)))) (by decide +kernel)
private theorem row20632 : Covered 20632 20633 :=
  one (certified_pair (j:=20632) (d:=225) p6811860929 p6811861379 (by decide +kernel))
private theorem p134401 : Nat.Prime 134401 :=
  certified_prime (a:=19) (f:=[(2, 8), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2150417 : Nat.Prime 2150417 :=
  certified_prime (a:=3) (f:=[(2, 4), (134401, 1)]) (.cons p2 (.cons p134401 .nil)) (by decide +kernel)
private theorem p38707507 : Nat.Prime 38707507 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (2150417, 1)]) (.cons p2 (.cons p3 (.cons p2150417 .nil))) (by decide +kernel)
private theorem p154830029 : Nat.Prime 154830029 :=
  certified_prime (a:=2) (f:=[(2, 2), (38707507, 1)]) (.cons p2 (.cons p38707507 .nil)) (by decide +kernel)
private theorem p6812521277 : Nat.Prime 6812521277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (154830029, 1)]) (.cons p2 (.cons p11 (.cons p154830029 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p36551 : Nat.Prime 36551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (17, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p309660073 : Nat.Prime 309660073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (353, 1), (36551, 1)]) (.cons p2 (.cons p3 (.cons p353 (.cons p36551 .nil)))) (by decide +kernel)
private theorem p6812521607 : Nat.Prime 6812521607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (309660073, 1)]) (.cons p2 (.cons p11 (.cons p309660073 .nil))) (by decide +kernel)
private theorem row20633 : Covered 20633 20634 :=
  one (certified_pair (j:=20633) (d:=165) p6812521277 p6812521607 (by decide +kernel))
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p56393 : Nat.Prime 56393 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1353433 : Nat.Prime 1353433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (56393, 1)]) (.cons p2 (.cons p3 (.cons p56393 .nil))) (by decide +kernel)
private theorem p6813181723 : Nat.Prime 6813181723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (839, 1), (1353433, 1)]) (.cons p2 (.cons p3 (.cons p839 (.cons p1353433 .nil)))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6813181801 : Nat.Prime 6813181801 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (17, 1), (53, 1), (4201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 (.cons p4201 .nil)))))) (by decide +kernel)
private theorem row20634 : Covered 20634 20635 :=
  one (certified_pair (j:=20634) (d:=39) p6813181723 p6813181801 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p8887 : Nat.Prime 8887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p1481 .nil))) (by decide +kernel)
private theorem p10646627 : Nat.Prime 10646627 :=
  certified_prime (a:=2) (f:=[(2, 1), (599, 1), (8887, 1)]) (.cons p2 (.cons p599 (.cons p8887 .nil))) (by decide +kernel)
private theorem p851730161 : Nat.Prime 851730161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (10646627, 1)]) (.cons p2 (.cons p5 (.cons p10646627 .nil))) (by decide +kernel)
private theorem p6813841289 : Nat.Prime 6813841289 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (851730161, 1)]) (.cons p2 (.cons p851730161 .nil)) (by decide +kernel)
private theorem p925291 : Nat.Prime 925291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (23, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p149 .nil))))) (by decide +kernel)
private theorem p486703067 : Nat.Prime 486703067 :=
  certified_prime (a:=2) (f:=[(2, 1), (263, 1), (925291, 1)]) (.cons p2 (.cons p263 (.cons p925291 .nil))) (by decide +kernel)
private theorem p6813842939 : Nat.Prime 6813842939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (486703067, 1)]) (.cons p2 (.cons p7 (.cons p486703067 .nil))) (by decide +kernel)
private theorem row20635 : Covered 20635 20636 :=
  one (certified_pair (j:=20635) (d:=825) p6813841289 p6813842939 (by decide +kernel))
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p31019 : Nat.Prime 31019 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1193, 1)]) (.cons p2 (.cons p13 (.cons p1193 .nil))) (by decide +kernel)
private theorem p486750149 : Nat.Prime 486750149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3923, 1), (31019, 1)]) (.cons p2 (.cons p3923 (.cons p31019 .nil))) (by decide +kernel)
private theorem p6814502087 : Nat.Prime 6814502087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (486750149, 1)]) (.cons p2 (.cons p7 (.cons p486750149 .nil))) (by decide +kernel)
private theorem p41551847 : Nat.Prime 41551847 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (43, 1), (3001, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p43 (.cons p3001 .nil))))) (by decide +kernel)
private theorem p6814502909 : Nat.Prime 6814502909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (41551847, 1)]) (.cons p2 (.cons p41 (.cons p41551847 .nil))) (by decide +kernel)
private theorem row20636 : Covered 20636 20637 :=
  one (certified_pair (j:=20636) (d:=411) p6814502087 p6814502909 (by decide +kernel))
private theorem p94529 : Nat.Prime 94529 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p211 .nil))) (by decide +kernel)
private theorem p141982559 : Nat.Prime 141982559 :=
  certified_prime (a:=11) (f:=[(2, 1), (751, 1), (94529, 1)]) (.cons p2 (.cons p751 (.cons p94529 .nil))) (by decide +kernel)
private theorem p283965119 : Nat.Prime 283965119 :=
  certified_prime (a:=7) (f:=[(2, 1), (141982559, 1)]) (.cons p2 (.cons p141982559 .nil)) (by decide +kernel)
private theorem p6815162857 : Nat.Prime 6815162857 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (283965119, 1)]) (.cons p2 (.cons p3 (.cons p283965119 .nil))) (by decide +kernel)
private theorem p983429 : Nat.Prime 983429 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (5231, 1)]) (.cons p2 (.cons p47 (.cons p5231 .nil))) (by decide +kernel)
private theorem p6815162971 : Nat.Prime 6815162971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (983429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p983429 .nil)))))) (by decide +kernel)
private theorem row20637 : Covered 20637 20638 :=
  one (certified_pair (j:=20637) (d:=57) p6815162857 p6815162971 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p13093 : Nat.Prime 13093 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p52057 : Nat.Prime 52057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p6815823011 : Nat.Prime 6815823011 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (13093, 1), (52057, 1)]) (.cons p2 (.cons p5 (.cons p13093 (.cons p52057 .nil)))) (by decide +kernel)
private theorem p104717 : Nat.Prime 104717 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (557, 1)]) (.cons p2 (.cons p47 (.cons p557 .nil))) (by decide +kernel)
private theorem p1884907 : Nat.Prime 1884907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (104717, 1)]) (.cons p2 (.cons p3 (.cons p104717 .nil))) (by decide +kernel)
private theorem p6815823713 : Nat.Prime 6815823713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (113, 1), (1884907, 1)]) (.cons p2 (.cons p113 (.cons p1884907 .nil))) (by decide +kernel)
private theorem row20638 : Covered 20638 20639 :=
  one (certified_pair (j:=20638) (d:=351) p6815823011 p6815823713 (by decide +kernel))
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p16619 : Nat.Prime 16619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1187, 1)]) (.cons p2 (.cons p7 (.cons p1187 .nil))) (by decide +kernel)
private theorem p199429 : Nat.Prime 199429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (16619, 1)]) (.cons p2 (.cons p3 (.cons p16619 .nil))) (by decide +kernel)
private theorem p6816483221 : Nat.Prime 6816483221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (1709, 1), (199429, 1)]) (.cons p2 (.cons p5 (.cons p1709 (.cons p199429 .nil)))) (by decide +kernel)
private theorem p45953 : Nat.Prime 45953 :=
  certified_prime (a:=3) (f:=[(2, 7), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p26836553 : Nat.Prime 26836553 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (45953, 1)]) (.cons p2 (.cons p73 (.cons p45953 .nil))) (by decide +kernel)
private theorem p6816484463 : Nat.Prime 6816484463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (127, 1), (26836553, 1)]) (.cons p2 (.cons p127 (.cons p26836553 .nil))) (by decide +kernel)
private theorem row20639 : Covered 20639 20640 :=
  one (certified_pair (j:=20639) (d:=621) p6816483221 p6816484463 (by decide +kernel))
private theorem p1136190673 : Nat.Prime 1136190673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (31, 1), (37, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 (.cons p2293 .nil))))) (by decide +kernel)
private theorem p6817144039 : Nat.Prime 6817144039 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1136190673, 1)]) (.cons p2 (.cons p3 (.cons p1136190673 .nil))) (by decide +kernel)
private theorem p8231 : Nat.Prime 8231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p823 .nil))) (by decide +kernel)
private theorem p11503 : Nat.Prime 11503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p69019 : Nat.Prime 69019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11503, 1)]) (.cons p2 (.cons p3 (.cons p11503 .nil))) (by decide +kernel)
private theorem p6817144669 : Nat.Prime 6817144669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (8231, 1), (69019, 1)]) (.cons p2 (.cons p3 (.cons p8231 (.cons p69019 .nil)))) (by decide +kernel)
private theorem row20640 : Covered 20640 20641 :=
  one (certified_pair (j:=20640) (d:=315) p6817144039 p6817144669 (by decide +kernel))
private theorem p89707957 : Nat.Prime 89707957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (619, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p619 (.cons p929 .nil))))) (by decide +kernel)
private theorem p6817804733 : Nat.Prime 6817804733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (89707957, 1)]) (.cons p2 (.cons p19 (.cons p89707957 .nil))) (by decide +kernel)
private theorem p2407417 : Nat.Prime 2407417 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 2), (829, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p829 .nil)))) (by decide +kernel)
private theorem p57778009 : Nat.Prime 57778009 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (2407417, 1)]) (.cons p2 (.cons p3 (.cons p2407417 .nil))) (by decide +kernel)
private theorem p6817805063 : Nat.Prime 6817805063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (57778009, 1)]) (.cons p2 (.cons p59 (.cons p57778009 .nil))) (by decide +kernel)
private theorem row20641 : Covered 20641 20642 :=
  one (certified_pair (j:=20641) (d:=165) p6817804733 p6817805063 (by decide +kernel))
private theorem p100511 : Nat.Prime 100511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (23, 2)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6818465219 : Nat.Prime 6818465219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (107, 1), (317, 1), (100511, 1)]) (.cons p2 (.cons p107 (.cons p317 (.cons p100511 .nil)))) (by decide +kernel)
private theorem p22003 : Nat.Prime 22003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p193 .nil)))) (by decide +kernel)
private theorem p106538527 : Nat.Prime 106538527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (269, 1), (22003, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p22003 .nil)))) (by decide +kernel)
private theorem p6818465729 : Nat.Prime 6818465729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (106538527, 1)]) (.cons p2 (.cons p106538527 .nil)) (by decide +kernel)
private theorem row20642 : Covered 20642 20643 :=
  one (certified_pair (j:=20642) (d:=255) p6818465219 p6818465729 (by decide +kernel))
private theorem p19441 : Nat.Prime 19441 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p15358391 : Nat.Prime 15358391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (79, 1), (19441, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p19441 .nil)))) (by decide +kernel)
private theorem p30716783 : Nat.Prime 30716783 :=
  certified_prime (a:=5) (f:=[(2, 1), (15358391, 1)]) (.cons p2 (.cons p15358391 .nil)) (by decide +kernel)
private theorem p6819125827 : Nat.Prime 6819125827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (30716783, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p30716783 .nil)))) (by decide +kernel)
private theorem p97841 : Nat.Prime 97841 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (1223, 1)]) (.cons p2 (.cons p5 (.cons p1223 .nil))) (by decide +kernel)
private theorem p6819126337 : Nat.Prime 6819126337 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 2), (11, 2), (97841, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97841 .nil)))) (by decide +kernel)
private theorem row20643 : Covered 20643 20644 :=
  one (certified_pair (j:=20643) (d:=255) p6819125827 p6819126337 (by decide +kernel))
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6819785561 : Nat.Prime 6819785561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (73, 1), (109, 1), (3061, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 (.cons p109 (.cons p3061 .nil)))))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p2084287 : Nat.Prime 2084287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (383, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p383 (.cons p907 .nil)))) (by decide +kernel)
private theorem p8337149 : Nat.Prime 8337149 :=
  certified_prime (a:=2) (f:=[(2, 2), (2084287, 1)]) (.cons p2 (.cons p2084287 .nil)) (by decide +kernel)
private theorem p6819787883 : Nat.Prime 6819787883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (409, 1), (8337149, 1)]) (.cons p2 (.cons p409 (.cons p8337149 .nil))) (by decide +kernel)
private theorem row20644 : Covered 20644 20645 :=
  one (certified_pair (j:=20644) (d:=1161) p6819785561 p6819787883 (by decide +kernel))
private theorem p942311 : Nat.Prime 942311 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p241 .nil))))) (by decide +kernel)
private theorem p6820447019 : Nat.Prime 6820447019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (47, 1), (942311, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p47 (.cons p942311 .nil))))) (by decide +kernel)
private theorem p106783 : Nat.Prime 106783 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1708529 : Nat.Prime 1708529 :=
  certified_prime (a:=3) (f:=[(2, 4), (106783, 1)]) (.cons p2 (.cons p106783 .nil)) (by decide +kernel)
private theorem p6820447769 : Nat.Prime 6820447769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (499, 1), (1708529, 1)]) (.cons p2 (.cons p499 (.cons p1708529 .nil))) (by decide +kernel)
private theorem row20645 : Covered 20645 20646 :=
  one (certified_pair (j:=20645) (d:=375) p6820447019 p6820447769 (by decide +kernel))
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4421 : Nat.Prime 4421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6821107849 : Nat.Prime 6821107849 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 4), (2381, 1), (4421, 1)]) (.cons p2 (.cons p3 (.cons p2381 (.cons p4421 .nil)))) (by decide +kernel)
private theorem p825001 : Nat.Prime 825001 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p87450107 : Nat.Prime 87450107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (825001, 1)]) (.cons p2 (.cons p53 (.cons p825001 .nil))) (by decide +kernel)
private theorem p6821108347 : Nat.Prime 6821108347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (87450107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p87450107 .nil)))) (by decide +kernel)
private theorem row20646 : Covered 20646 20647 :=
  one (certified_pair (j:=20646) (d:=249) p6821107849 p6821108347 (by decide +kernel))
private theorem p13147 : Nat.Prime 13147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p6821767949 : Nat.Prime 6821767949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (73, 1), (1777, 1), (13147, 1)]) (.cons p2 (.cons p73 (.cons p1777 (.cons p13147 .nil)))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p26037289 : Nat.Prime 26037289 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (23, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p6821769719 : Nat.Prime 6821769719 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (131, 1), (26037289, 1)]) (.cons p2 (.cons p131 (.cons p26037289 .nil))) (by decide +kernel)
private theorem row20647 : Covered 20647 20648 :=
  one (certified_pair (j:=20647) (d:=885) p6821767949 p6821769719 (by decide +kernel))
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p6822429347 : Nat.Prime 6822429347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (53, 1), (509, 1), (4079, 1)]) (.cons p2 (.cons p31 (.cons p53 (.cons p509 (.cons p4079 .nil))))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p19381903 : Nat.Prime 19381903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1721, 1), (1877, 1)]) (.cons p2 (.cons p3 (.cons p1721 (.cons p1877 .nil)))) (by decide +kernel)
private theorem p6822429857 : Nat.Prime 6822429857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 1), (19381903, 1)]) (.cons p2 (.cons p11 (.cons p19381903 .nil))) (by decide +kernel)
private theorem row20648 : Covered 20648 20649 :=
  one (certified_pair (j:=20648) (d:=255) p6822429347 p6822429857 (by decide +kernel))
private theorem p9321161 : Nat.Prime 9321161 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (199, 1), (1171, 1)]) (.cons p2 (.cons p5 (.cons p199 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p6823089853 : Nat.Prime 6823089853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (9321161, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p9321161 .nil)))) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p6823090951 : Nat.Prime 6823090951 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (19, 1), (61, 1), (3019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p61 (.cons p3019 .nil))))))) (by decide +kernel)
private theorem row20649 : Covered 20649 20650 :=
  one (certified_pair (j:=20649) (d:=549) p6823089853 p6823090951 (by decide +kernel))
private theorem p13879 : Nat.Prime 13879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p4302491 : Nat.Prime 4302491 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (31, 1), (13879, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p13879 .nil)))) (by decide +kernel)
private theorem p6823750727 : Nat.Prime 6823750727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (61, 1), (4302491, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p4302491 .nil)))) (by decide +kernel)
private theorem p8369 : Nat.Prime 8369 :=
  certified_prime (a:=3) (f:=[(2, 4), (523, 1)]) (.cons p2 (.cons p523 .nil)) (by decide +kernel)
private theorem p1874657 : Nat.Prime 1874657 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (8369, 1)]) (.cons p2 (.cons p7 (.cons p8369 .nil))) (by decide +kernel)
private theorem p26245199 : Nat.Prime 26245199 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (1874657, 1)]) (.cons p2 (.cons p7 (.cons p1874657 .nil))) (by decide +kernel)
private theorem p6823751741 : Nat.Prime 6823751741 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (26245199, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p26245199 .nil)))) (by decide +kernel)
private theorem row20650 : Covered 20650 20651 :=
  one (certified_pair (j:=20650) (d:=507) p6823750727 p6823751741 (by decide +kernel))
private theorem p704419 : Nat.Prime 704419 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p821 .nil))))) (by decide +kernel)
private theorem p6824411273 : Nat.Prime 6824411273 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (173, 1), (704419, 1)]) (.cons p2 (.cons p7 (.cons p173 (.cons p704419 .nil)))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p4281313 : Nat.Prime 4281313 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (23, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p277 .nil))))) (by decide +kernel)
private theorem p6824412923 : Nat.Prime 6824412923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (797, 1), (4281313, 1)]) (.cons p2 (.cons p797 (.cons p4281313 .nil))) (by decide +kernel)
private theorem row20651 : Covered 20651 20652 :=
  one (certified_pair (j:=20651) (d:=825) p6824411273 p6824412923 (by decide +kernel))
private theorem p6883 : Nat.Prime 6883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p25852549 : Nat.Prime 25852549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (313, 1), (6883, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p6883 .nil)))) (by decide +kernel)
private theorem p6825072937 : Nat.Prime 6825072937 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (25852549, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p25852549 .nil)))) (by decide +kernel)
private theorem p24151 : Nat.Prime 24151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p15166829 : Nat.Prime 15166829 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (24151, 1)]) (.cons p2 (.cons p157 (.cons p24151 .nil))) (by decide +kernel)
private theorem p6825073051 : Nat.Prime 6825073051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (15166829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15166829 .nil)))) (by decide +kernel)
private theorem row20652 : Covered 20652 20653 :=
  one (certified_pair (j:=20652) (d:=57) p6825072937 p6825073051 (by decide +kernel))
private theorem p25771 : Nat.Prime 25771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p859 .nil)))) (by decide +kernel)
private theorem p257711 : Nat.Prime 257711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (25771, 1)]) (.cons p2 (.cons p5 (.cons p25771 .nil))) (by decide +kernel)
private theorem p6825733547 : Nat.Prime 6825733547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (41, 1), (257711, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p41 (.cons p257711 .nil))))) (by decide +kernel)
private theorem p718801 : Nat.Prime 718801 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p599 .nil)))) (by decide +kernel)
private theorem p6825734297 : Nat.Prime 6825734297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1187, 1), (718801, 1)]) (.cons p2 (.cons p1187 (.cons p718801 .nil))) (by decide +kernel)
private theorem row20653 : Covered 20653 20654 :=
  one (certified_pair (j:=20653) (d:=375) p6825733547 p6825734297 (by decide +kernel))
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p7883 : Nat.Prime 7883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p563 .nil))) (by decide +kernel)
private theorem p19681 : Nat.Prime 19681 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6826394213 : Nat.Prime 6826394213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (7883, 1), (19681, 1)]) (.cons p2 (.cons p11 (.cons p7883 (.cons p19681 .nil)))) (by decide +kernel)
private theorem p362143 : Nat.Prime 362143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p59 .nil))))) (by decide +kernel)
private theorem p6826395551 : Nat.Prime 6826395551 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 2), (13, 1), (29, 1), (362143, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p362143 .nil))))) (by decide +kernel)
private theorem row20654 : Covered 20654 20655 :=
  one (certified_pair (j:=20654) (d:=669) p6826394213 p6826395551 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p88007 : Nat.Prime 88007 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (557, 1)]) (.cons p2 (.cons p79 (.cons p557 .nil))) (by decide +kernel)
private theorem p6827055019 : Nat.Prime 6827055019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1847, 1), (88007, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1847 (.cons p88007 .nil))))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p106261 : Nat.Prime 106261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p6827056729 : Nat.Prime 6827056729 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (2677, 1), (106261, 1)]) (.cons p2 (.cons p3 (.cons p2677 (.cons p106261 .nil)))) (by decide +kernel)
private theorem row20655 : Covered 20655 20656 :=
  one (certified_pair (j:=20655) (d:=855) p6827055019 p6827056729 (by decide +kernel))
private theorem p65309 : Nat.Prime 65309 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (563, 1)]) (.cons p2 (.cons p29 (.cons p563 .nil))) (by decide +kernel)
private theorem p130619 : Nat.Prime 130619 :=
  certified_prime (a:=2) (f:=[(2, 1), (65309, 1)]) (.cons p2 (.cons p65309 .nil)) (by decide +kernel)
private theorem p1706929093 : Nat.Prime 1706929093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 2), (130619, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p130619 .nil)))) (by decide +kernel)
private theorem p6827716373 : Nat.Prime 6827716373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1706929093, 1)]) (.cons p2 (.cons p1706929093 .nil)) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p21744323 : Nat.Prime 21744323 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (389, 1), (1471, 1)]) (.cons p2 (.cons p19 (.cons p389 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p6827717423 : Nat.Prime 6827717423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (157, 1), (21744323, 1)]) (.cons p2 (.cons p157 (.cons p21744323 .nil))) (by decide +kernel)
private theorem row20656 : Covered 20656 20657 :=
  one (certified_pair (j:=20656) (d:=525) p6827716373 p6827717423 (by decide +kernel))
private theorem p35938831 : Nat.Prime 35938831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (101, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p101 (.cons p409 .nil)))))) (by decide +kernel)
private theorem p6828377891 : Nat.Prime 6828377891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (35938831, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p35938831 .nil)))) (by decide +kernel)
private theorem p1240621 : Nat.Prime 1240621 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p29 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p213386813 : Nat.Prime 213386813 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (1240621, 1)]) (.cons p2 (.cons p43 (.cons p1240621 .nil))) (by decide +kernel)
private theorem p6828378017 : Nat.Prime 6828378017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (213386813, 1)]) (.cons p2 (.cons p213386813 .nil)) (by decide +kernel)
private theorem row20657 : Covered 20657 20658 :=
  one (certified_pair (j:=20657) (d:=63) p6828377891 p6828378017 (by decide +kernel))
private theorem p25292737 : Nat.Prime 25292737 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 4), (7, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p41 .nil))))) (by decide +kernel)
private theorem p6829038991 : Nat.Prime 6829038991 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (25292737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p25292737 .nil)))) (by decide +kernel)
private theorem p12973 : Nat.Prime 12973 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p6829039093 : Nat.Prime 6829039093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (12973, 1), (43867, 1)]) (.cons p2 (.cons p3 (.cons p12973 (.cons p43867 .nil)))) (by decide +kernel)
private theorem row20658 : Covered 20658 20659 :=
  one (certified_pair (j:=20658) (d:=51) p6829038991 p6829039093 (by decide +kernel))
private theorem p6829698047 : Nat.Prime 6829698047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (79, 1), (197, 1), (3719, 1)]) (.cons p2 (.cons p59 (.cons p79 (.cons p197 (.cons p3719 .nil))))) (by decide +kernel)
private theorem p75403 : Nat.Prime 75403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p71 .nil)))) (by decide +kernel)
private theorem p46146637 : Nat.Prime 46146637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (75403, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p75403 .nil)))) (by decide +kernel)
private theorem p6829702277 : Nat.Prime 6829702277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (46146637, 1)]) (.cons p2 (.cons p37 (.cons p46146637 .nil))) (by decide +kernel)
private theorem row20659 : Covered 20659 20660 :=
  one (certified_pair (j:=20659) (d:=2115) p6829698047 p6829702277 (by decide +kernel))
private theorem p66587 : Nat.Prime 66587 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (197, 1)]) (.cons p2 (.cons p13 (.cons p197 .nil))) (by decide +kernel)
private theorem p6830361287 : Nat.Prime 6830361287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (431, 1), (66587, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p431 (.cons p66587 .nil))))) (by decide +kernel)
private theorem p307397 : Nat.Prime 307397 :=
  certified_prime (a:=3) (f:=[(2, 2), (31, 1), (37, 1), (67, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6830361341 : Nat.Prime 6830361341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (101, 1), (307397, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p101 (.cons p307397 .nil))))) (by decide +kernel)
private theorem row20660 : Covered 20660 20661 :=
  one (certified_pair (j:=20660) (d:=27) p6830361287 p6830361341 (by decide +kernel))
private theorem p54214463 : Nat.Prime 54214463 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (103, 1), (113, 1), (137, 1)]) (.cons p2 (.cons p17 (.cons p103 (.cons p113 (.cons p137 .nil))))) (by decide +kernel)
private theorem p6831022339 : Nat.Prime 6831022339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (54214463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p54214463 .nil)))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6831022657 : Nat.Prime 6831022657 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 1), (43, 1), (757, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p757 (.cons p1093 .nil))))) (by decide +kernel)
private theorem row20661 : Covered 20661 20662 :=
  one (certified_pair (j:=20661) (d:=159) p6831022339 p6831022657 (by decide +kernel))
private theorem p30637 : Nat.Prime 30637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p6831683357 : Nat.Prime 6831683357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (107, 1), (521, 1), (30637, 1)]) (.cons p2 (.cons p107 (.cons p521 (.cons p30637 .nil)))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p11447 : Nat.Prime 11447 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (97, 1)]) (.cons p2 (.cons p59 (.cons p97 .nil))) (by decide +kernel)
private theorem p6831684071 : Nat.Prime 6831684071 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (37, 1), (1613, 1), (11447, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1613 (.cons p11447 .nil))))) (by decide +kernel)
private theorem row20662 : Covered 20662 20663 :=
  one (certified_pair (j:=20662) (d:=357) p6831683357 p6831684071 (by decide +kernel))
private theorem p232741 : Nat.Prime 232741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p431 .nil)))) (by decide +kernel)
private theorem p6832344797 : Nat.Prime 6832344797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (179, 1), (232741, 1)]) (.cons p2 (.cons p41 (.cons p179 (.cons p232741 .nil)))) (by decide +kernel)
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p3416172563 : Nat.Prime 3416172563 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (41, 1), (859, 1), (4409, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p859 (.cons p4409 .nil))))) (by decide +kernel)
private theorem p6832345127 : Nat.Prime 6832345127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3416172563, 1)]) (.cons p2 (.cons p3416172563 .nil)) (by decide +kernel)
private theorem row20663 : Covered 20663 20664 :=
  one (certified_pair (j:=20663) (d:=165) p6832344797 p6832345127 (by decide +kernel))
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p32069 : Nat.Prime 32069 :=
  certified_prime (a:=2) (f:=[(2, 2), (8017, 1)]) (.cons p2 (.cons p8017 .nil)) (by decide +kernel)
private theorem p49514537 : Nat.Prime 49514537 :=
  certified_prime (a:=5) (f:=[(2, 3), (193, 1), (32069, 1)]) (.cons p2 (.cons p193 (.cons p32069 .nil))) (by decide +kernel)
private theorem p6833006107 : Nat.Prime 6833006107 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (49514537, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p49514537 .nil)))) (by decide +kernel)
private theorem p1099261 : Nat.Prime 1099261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (31, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p197 .nil))))) (by decide +kernel)
private theorem p6833006377 : Nat.Prime 6833006377 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1), (1099261, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p1099261 .nil))))) (by decide +kernel)
private theorem row20664 : Covered 20664 20665 :=
  one (certified_pair (j:=20664) (d:=135) p6833006107 p6833006377 (by decide +kernel))
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p26171 : Nat.Prime 26171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2617, 1)]) (.cons p2 (.cons p5 (.cons p2617 .nil))) (by decide +kernel)
private theorem p6833666837 : Nat.Prime 6833666837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (2251, 1), (26171, 1)]) (.cons p2 (.cons p29 (.cons p2251 (.cons p26171 .nil)))) (by decide +kernel)
private theorem p6833668271 : Nat.Prime 6833668271 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (79, 1), (241, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p79 (.cons p241 (.cons p251 .nil))))))) (by decide +kernel)
private theorem row20665 : Covered 20665 20666 :=
  one (certified_pair (j:=20665) (d:=717) p6833666837 p6833668271 (by decide +kernel))
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p10331 : Nat.Prime 10331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p1033 .nil))) (by decide +kernel)
private theorem p20663 : Nat.Prime 20663 :=
  certified_prime (a:=5) (f:=[(2, 1), (10331, 1)]) (.cons p2 (.cons p10331 .nil)) (by decide +kernel)
private theorem p6834328577 : Nat.Prime 6834328577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 10), (17, 1), (19, 1), (20663, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p20663 .nil)))) (by decide +kernel)
private theorem p68171 : Nat.Prime 68171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p401 .nil)))) (by decide +kernel)
private theorem p136343 : Nat.Prime 136343 :=
  certified_prime (a:=5) (f:=[(2, 1), (68171, 1)]) (.cons p2 (.cons p68171 .nil)) (by decide +kernel)
private theorem p6834329219 : Nat.Prime 6834329219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 1), (353, 1), (136343, 1)]) (.cons p2 (.cons p71 (.cons p353 (.cons p136343 .nil)))) (by decide +kernel)
private theorem row20666 : Covered 20666 20667 :=
  one (certified_pair (j:=20666) (d:=321) p6834328577 p6834329219 (by decide +kernel))
private theorem p6834990229 : Nat.Prime 6834990229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (47, 1), (59, 1), (71, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p59 (.cons p71 (.cons p263 .nil))))))) (by decide +kernel)
private theorem p5154593 : Nat.Prime 5154593 :=
  certified_prime (a:=3) (f:=[(2, 5), (79, 1), (2039, 1)]) (.cons p2 (.cons p79 (.cons p2039 .nil))) (by decide +kernel)
private theorem p6834990319 : Nat.Prime 6834990319 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (5154593, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p5154593 .nil))))) (by decide +kernel)
private theorem row20667 : Covered 20667 20668 :=
  one (certified_pair (j:=20667) (d:=45) p6834990229 p6834990319 (by decide +kernel))
private theorem p7583 : Nat.Prime 7583 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (223, 1)]) (.cons p2 (.cons p17 (.cons p223 .nil))) (by decide +kernel)
private theorem p272989 : Nat.Prime 272989 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (7583, 1)]) (.cons p2 (.cons p3 (.cons p7583 .nil))) (by decide +kernel)
private theorem p1091957 : Nat.Prime 1091957 :=
  certified_prime (a:=2) (f:=[(2, 2), (272989, 1)]) (.cons p2 (.cons p272989 .nil)) (by decide +kernel)
private theorem p6835650821 : Nat.Prime 6835650821 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (313, 1), (1091957, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p1091957 .nil)))) (by decide +kernel)
private theorem p166739 : Nat.Prime 166739 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (13, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p333479 : Nat.Prime 333479 :=
  certified_prime (a:=11) (f:=[(2, 1), (166739, 1)]) (.cons p2 (.cons p166739 .nil)) (by decide +kernel)
private theorem p6835652543 : Nat.Prime 6835652543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (277, 1), (333479, 1)]) (.cons p2 (.cons p37 (.cons p277 (.cons p333479 .nil)))) (by decide +kernel)
private theorem row20668 : Covered 20668 20669 :=
  one (certified_pair (j:=20668) (d:=861) p6835650821 p6835652543 (by decide +kernel))
private theorem p15259627 : Nat.Prime 15259627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (29, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p31 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p244154033 : Nat.Prime 244154033 :=
  certified_prime (a:=3) (f:=[(2, 4), (15259627, 1)]) (.cons p2 (.cons p15259627 .nil)) (by decide +kernel)
private theorem p3418156463 : Nat.Prime 3418156463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (244154033, 1)]) (.cons p2 (.cons p7 (.cons p244154033 .nil))) (by decide +kernel)
private theorem p6836312927 : Nat.Prime 6836312927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3418156463, 1)]) (.cons p2 (.cons p3418156463 .nil)) (by decide +kernel)
private theorem p21817 : Nat.Prime 21817 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p6836313317 : Nat.Prime 6836313317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (19, 2), (31, 1), (21817, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p31 (.cons p21817 .nil))))) (by decide +kernel)
private theorem row20669 : Covered 20669 20670 :=
  one (certified_pair (j:=20669) (d:=195) p6836312927 p6836313317 (by decide +kernel))
private theorem p1139495713 : Nat.Prime 1139495713 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (83, 2), (1723, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p6836974279 : Nat.Prime 6836974279 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1139495713, 1)]) (.cons p2 (.cons p3 (.cons p1139495713 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p59029 : Nat.Prime 59029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4919, 1)]) (.cons p2 (.cons p3 (.cons p4919 .nil))) (by decide +kernel)
private theorem p569747909 : Nat.Prime 569747909 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (127, 1), (59029, 1)]) (.cons p2 (.cons p19 (.cons p127 (.cons p59029 .nil)))) (by decide +kernel)
private theorem p6836974909 : Nat.Prime 6836974909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (569747909, 1)]) (.cons p2 (.cons p3 (.cons p569747909 .nil))) (by decide +kernel)
private theorem row20670 : Covered 20670 20671 :=
  one (certified_pair (j:=20670) (d:=315) p6836974279 p6836974909 (by decide +kernel))
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p7770041 : Nat.Prime 7770041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (47, 1), (4133, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p4133 .nil)))) (by decide +kernel)
private theorem p854704511 : Nat.Prime 854704511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (7770041, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7770041 .nil)))) (by decide +kernel)
private theorem p6837636089 : Nat.Prime 6837636089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (854704511, 1)]) (.cons p2 (.cons p854704511 .nil)) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p6837636107 : Nat.Prime 6837636107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (53, 1), (293, 1), (4493, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p293 (.cons p4493 .nil))))) (by decide +kernel)
private theorem row20671 : Covered 20671 20672 :=
  one (certified_pair (j:=20671) (d:=9) p6837636089 p6837636107 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7064357 : Nat.Prime 7064357 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1), (1861, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p1861 .nil)))) (by decide +kernel)
private theorem p6838297577 : Nat.Prime 6838297577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 2), (7064357, 1)]) (.cons p2 (.cons p11 (.cons p7064357 .nil))) (by decide +kernel)
private theorem p8623 : Nat.Prime 8623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p11329 : Nat.Prime 11329 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p6838297691 : Nat.Prime 6838297691 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (8623, 1), (11329, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p8623 (.cons p11329 .nil))))) (by decide +kernel)
private theorem row20672 : Covered 20672 20673 :=
  one (certified_pair (j:=20672) (d:=57) p6838297577 p6838297691 (by decide +kernel))
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p6838959007 : Nat.Prime 6838959007 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (2917, 1), (3947, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2917 (.cons p3947 .nil))))) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p10853 : Nat.Prime 10853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2713, 1)]) (.cons p2 (.cons p2713 .nil)) (by decide +kernel)
private theorem p1041889 : Nat.Prime 1041889 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (10853, 1)]) (.cons p2 (.cons p3 (.cons p10853 .nil))) (by decide +kernel)
private theorem p6838959397 : Nat.Prime 6838959397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (547, 1), (1041889, 1)]) (.cons p2 (.cons p3 (.cons p547 (.cons p1041889 .nil)))) (by decide +kernel)
private theorem row20673 : Covered 20673 20674 :=
  one (certified_pair (j:=20673) (d:=195) p6838959007 p6838959397 (by decide +kernel))
private theorem p133087 : Nat.Prime 133087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p541 .nil)))) (by decide +kernel)
private theorem p532349 : Nat.Prime 532349 :=
  certified_prime (a:=2) (f:=[(2, 2), (133087, 1)]) (.cons p2 (.cons p133087 .nil)) (by decide +kernel)
private theorem p6839619953 : Nat.Prime 6839619953 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (11, 1), (73, 1), (532349, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p532349 .nil)))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p98981 : Nat.Prime 98981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p197963 : Nat.Prime 197963 :=
  certified_prime (a:=2) (f:=[(2, 1), (98981, 1)]) (.cons p2 (.cons p98981 .nil)) (by decide +kernel)
private theorem p6839621651 : Nat.Prime 6839621651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (691, 1), (197963, 1)]) (.cons p2 (.cons p5 (.cons p691 (.cons p197963 .nil)))) (by decide +kernel)
private theorem row20674 : Covered 20674 20675 :=
  one (certified_pair (j:=20674) (d:=849) p6839619953 p6839621651 (by decide +kernel))
private theorem p16057 : Nat.Prime 16057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p22800941 : Nat.Prime 22800941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (71, 1), (16057, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p16057 .nil)))) (by decide +kernel)
private theorem p684028231 : Nat.Prime 684028231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (22800941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p22800941 .nil)))) (by decide +kernel)
private theorem p6840282311 : Nat.Prime 6840282311 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (684028231, 1)]) (.cons p2 (.cons p5 (.cons p684028231 .nil))) (by decide +kernel)
private theorem p55163569 : Nat.Prime 55163569 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (23, 1), (29, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p1723 .nil))))) (by decide +kernel)
private theorem p6840282557 : Nat.Prime 6840282557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (55163569, 1)]) (.cons p2 (.cons p31 (.cons p55163569 .nil))) (by decide +kernel)
private theorem row20675 : Covered 20675 20676 :=
  one (certified_pair (j:=20675) (d:=123) p6840282311 p6840282557 (by decide +kernel))
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p14699 : Nat.Prime 14699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7349, 1)]) (.cons p2 (.cons p7349 .nil)) (by decide +kernel)
private theorem p6840943999 : Nat.Prime 6840943999 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (1583, 1), (14699, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1583 (.cons p14699 .nil))))) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p2864717 : Nat.Prime 2864717 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (4001, 1)]) (.cons p2 (.cons p179 (.cons p4001 .nil))) (by decide +kernel)
private theorem p6840944197 : Nat.Prime 6840944197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (199, 1), (2864717, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p2864717 .nil)))) (by decide +kernel)
private theorem row20676 : Covered 20676 20677 :=
  one (certified_pair (j:=20676) (d:=99) p6840943999 p6840944197 (by decide +kernel))
private theorem p9431 : Nat.Prime 9431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p51817 : Nat.Prime 51817 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p127 .nil)))) (by decide +kernel)
private theorem p6841605779 : Nat.Prime 6841605779 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (9431, 1), (51817, 1)]) (.cons p2 (.cons p7 (.cons p9431 (.cons p51817 .nil)))) (by decide +kernel)
private theorem p1077079 : Nat.Prime 1077079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p2017 .nil)))) (by decide +kernel)
private theorem p6841605809 : Nat.Prime 6841605809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (397, 1), (1077079, 1)]) (.cons p2 (.cons p397 (.cons p1077079 .nil))) (by decide +kernel)
private theorem row20677 : Covered 20677 20678 :=
  one (certified_pair (j:=20677) (d:=15) p6841605779 p6841605809 (by decide +kernel))
private theorem p6842267483 : Nat.Prime 6842267483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (179, 1), (353, 1), (1867, 1)]) (.cons p2 (.cons p29 (.cons p179 (.cons p353 (.cons p1867 .nil))))) (by decide +kernel)
private theorem p206341 : Nat.Prime 206341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p181 .nil))))) (by decide +kernel)
private theorem p6842267561 : Nat.Prime 6842267561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (829, 1), (206341, 1)]) (.cons p2 (.cons p5 (.cons p829 (.cons p206341 .nil)))) (by decide +kernel)
private theorem row20678 : Covered 20678 20679 :=
  one (certified_pair (j:=20678) (d:=39) p6842267483 p6842267561 (by decide +kernel))
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p6842929153 : Nat.Prime 6842929153 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 12), (3, 1), (157, 1), (3547, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p3547 .nil)))) (by decide +kernel)
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p367307 : Nat.Prime 367307 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (4271, 1)]) (.cons p2 (.cons p43 (.cons p4271 .nil))) (by decide +kernel)
private theorem p6842929411 : Nat.Prime 6842929411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (23, 1), (367307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p367307 .nil))))) (by decide +kernel)
private theorem row20679 : Covered 20679 20680 :=
  one (certified_pair (j:=20679) (d:=129) p6842929153 p6842929411 (by decide +kernel))
private theorem p49277 : Nat.Prime 49277 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (127, 1)]) (.cons p2 (.cons p97 (.cons p127 .nil))) (by decide +kernel)
private theorem p21386219 : Nat.Prime 21386219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (49277, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p49277 .nil)))) (by decide +kernel)
private theorem p1710897521 : Nat.Prime 1710897521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (21386219, 1)]) (.cons p2 (.cons p5 (.cons p21386219 .nil))) (by decide +kernel)
private theorem p3421795043 : Nat.Prime 3421795043 :=
  certified_prime (a:=2) (f:=[(2, 1), (1710897521, 1)]) (.cons p2 (.cons p1710897521 .nil)) (by decide +kernel)
private theorem p6843590087 : Nat.Prime 6843590087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3421795043, 1)]) (.cons p2 (.cons p3421795043 .nil)) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p7438687 : Nat.Prime 7438687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (191, 1), (6491, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p6491 .nil)))) (by decide +kernel)
private theorem p342179603 : Nat.Prime 342179603 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (7438687, 1)]) (.cons p2 (.cons p23 (.cons p7438687 .nil))) (by decide +kernel)
private theorem p6843592061 : Nat.Prime 6843592061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (342179603, 1)]) (.cons p2 (.cons p5 (.cons p342179603 .nil))) (by decide +kernel)
private theorem row20680 : Covered 20680 20681 :=
  one (certified_pair (j:=20680) (d:=987) p6843590087 p6843592061 (by decide +kernel))
private theorem p8533981 : Nat.Prime 8533981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (13, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p521 .nil)))))) (by decide +kernel)
private theorem p6844252763 : Nat.Prime 6844252763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (401, 1), (8533981, 1)]) (.cons p2 (.cons p401 (.cons p8533981 .nil))) (by decide +kernel)
private theorem p1189891 : Nat.Prime 1189891 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 4), (5, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p113 .nil))))) (by decide +kernel)
private theorem p6844253033 : Nat.Prime 6844253033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (719, 1), (1189891, 1)]) (.cons p2 (.cons p719 (.cons p1189891 .nil))) (by decide +kernel)
private theorem row20681 : Covered 20681 20682 :=
  one (certified_pair (j:=20681) (d:=135) p6844252763 p6844253033 (by decide +kernel))
private theorem p570409549 : Nat.Prime 570409549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (41, 1), (149, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p149 (.cons p251 .nil)))))) (by decide +kernel)
private theorem p6844914589 : Nat.Prime 6844914589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (570409549, 1)]) (.cons p2 (.cons p3 (.cons p570409549 .nil))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p22369003 : Nat.Prime 22369003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (811, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p811 (.cons p4597 .nil)))) (by decide +kernel)
private theorem p6844914919 : Nat.Prime 6844914919 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (22369003, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p22369003 .nil)))) (by decide +kernel)
private theorem row20682 : Covered 20682 20683 :=
  one (certified_pair (j:=20682) (d:=165) p6844914589 p6844914919 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p26329139 : Nat.Prime 26329139 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (281, 1), (4259, 1)]) (.cons p2 (.cons p11 (.cons p281 (.cons p4259 .nil)))) (by decide +kernel)
private theorem p6845576141 : Nat.Prime 6845576141 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (5, 1), (13, 1), (26329139, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p26329139 .nil)))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p11443 : Nat.Prime 11443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p68659 : Nat.Prime 68659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11443, 1)]) (.cons p2 (.cons p3 (.cons p11443 .nil))) (by decide +kernel)
private theorem p33230957 : Nat.Prime 33230957 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (68659, 1)]) (.cons p2 (.cons p11 (.cons p68659 .nil))) (by decide +kernel)
private theorem p6845577143 : Nat.Prime 6845577143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (103, 1), (33230957, 1)]) (.cons p2 (.cons p103 (.cons p33230957 .nil))) (by decide +kernel)
private theorem row20683 : Covered 20683 20684 :=
  one (certified_pair (j:=20683) (d:=501) p6845576141 p6845577143 (by decide +kernel))
private theorem p54727 : Nat.Prime 54727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1303 .nil)))) (by decide +kernel)
private theorem p62549 : Nat.Prime 62549 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (823, 1)]) (.cons p2 (.cons p19 (.cons p823 .nil))) (by decide +kernel)
private theorem p6846238247 : Nat.Prime 6846238247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (54727, 1), (62549, 1)]) (.cons p2 (.cons p54727 (.cons p62549 .nil))) (by decide +kernel)
private theorem p6043 : Nat.Prime 6043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p132947 : Nat.Prime 132947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (6043, 1)]) (.cons p2 (.cons p11 (.cons p6043 .nil))) (by decide +kernel)
private theorem p41745359 : Nat.Prime 41745359 :=
  certified_prime (a:=13) (f:=[(2, 1), (157, 1), (132947, 1)]) (.cons p2 (.cons p157 (.cons p132947 .nil))) (by decide +kernel)
private theorem p6846238877 : Nat.Prime 6846238877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (41745359, 1)]) (.cons p2 (.cons p41 (.cons p41745359 .nil))) (by decide +kernel)
private theorem row20684 : Covered 20684 20685 :=
  one (certified_pair (j:=20684) (d:=315) p6846238247 p6846238877 (by decide +kernel))
private theorem p6846900481 : Nat.Prime 6846900481 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 8), (3, 2), (5, 1), (7, 1), (197, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p197 (.cons p431 .nil)))))) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p424693 : Nat.Prime 424693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p251 .nil)))) (by decide +kernel)
private theorem p6846900547 : Nat.Prime 6846900547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (2687, 1), (424693, 1)]) (.cons p2 (.cons p3 (.cons p2687 (.cons p424693 .nil)))) (by decide +kernel)
private theorem row20685 : Covered 20685 20686 :=
  one (certified_pair (j:=20685) (d:=33) p6846900481 p6846900547 (by decide +kernel))
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p311252833 : Nat.Prime 311252833 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (11, 1), (19, 1), (5171, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p5171 .nil))))) (by decide +kernel)
private theorem p6847562327 : Nat.Prime 6847562327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (311252833, 1)]) (.cons p2 (.cons p11 (.cons p311252833 .nil))) (by decide +kernel)
private theorem p364853 : Nat.Prime 364853 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (1721, 1)]) (.cons p2 (.cons p53 (.cons p1721 .nil))) (by decide +kernel)
private theorem p4378237 : Nat.Prime 4378237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (364853, 1)]) (.cons p2 (.cons p3 (.cons p364853 .nil))) (by decide +kernel)
private theorem p6847562669 : Nat.Prime 6847562669 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (17, 1), (23, 1), (4378237, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p4378237 .nil)))) (by decide +kernel)
private theorem row20686 : Covered 20686 20687 :=
  one (certified_pair (j:=20686) (d:=171) p6847562327 p6847562669 (by decide +kernel))
private theorem p3808801 : Nat.Prime 3808801 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (5, 2), (23, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6848224199 : Nat.Prime 6848224199 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (29, 1), (31, 1), (3808801, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p3808801 .nil)))) (by decide +kernel)
private theorem p60089 : Nat.Prime 60089 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4086053 : Nat.Prime 4086053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (60089, 1)]) (.cons p2 (.cons p17 (.cons p60089 .nil))) (by decide +kernel)
private theorem p6848224829 : Nat.Prime 6848224829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (419, 1), (4086053, 1)]) (.cons p2 (.cons p419 (.cons p4086053 .nil))) (by decide +kernel)
private theorem row20687 : Covered 20687 20688 :=
  one (certified_pair (j:=20687) (d:=315) p6848224199 p6848224829 (by decide +kernel))
private theorem p2329553 : Nat.Prime 2329553 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (79, 1), (97, 1)]) (.cons p2 (.cons p19 (.cons p79 (.cons p97 .nil)))) (by decide +kernel)
private theorem p6848885821 : Nat.Prime 6848885821 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (2329553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2329553 .nil))))) (by decide +kernel)
private theorem p33199 : Nat.Prime 33199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p503 .nil)))) (by decide +kernel)
private theorem p6848887303 : Nat.Prime 6848887303 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (73, 1), (157, 1), (33199, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p157 (.cons p33199 .nil))))) (by decide +kernel)
private theorem row20688 : Covered 20688 20689 :=
  one (certified_pair (j:=20688) (d:=741) p6848885821 p6848887303 (by decide +kernel))
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p2638501 : Nat.Prime 2638501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (1759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1759 .nil)))) (by decide +kernel)
private theorem p6849548597 : Nat.Prime 6849548597 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (11, 1), (59, 1), (2638501, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p2638501 .nil)))) (by decide +kernel)
private theorem p338383 : Nat.Prime 338383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1709 .nil)))) (by decide +kernel)
private theorem p6849548687 : Nat.Prime 6849548687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (349, 1), (338383, 1)]) (.cons p2 (.cons p29 (.cons p349 (.cons p338383 .nil)))) (by decide +kernel)
private theorem row20689 : Covered 20689 20690 :=
  one (certified_pair (j:=20689) (d:=45) p6849548597 p6849548687 (by decide +kernel))
private theorem p9319 : Nat.Prime 9319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p40295357 : Nat.Prime 40295357 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (47, 1), (9319, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p9319 .nil)))) (by decide +kernel)
private theorem p6850210691 : Nat.Prime 6850210691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (40295357, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p40295357 .nil)))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1114943 : Nat.Prime 1114943 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1), (2221, 1)]) (.cons p2 (.cons p251 (.cons p2221 .nil))) (by decide +kernel)
private theorem p6689659 : Nat.Prime 6689659 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (1114943, 1)]) (.cons p2 (.cons p3 (.cons p1114943 .nil))) (by decide +kernel)
private theorem p6850210817 : Nat.Prime 6850210817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 10), (6689659, 1)]) (.cons p2 (.cons p6689659 .nil)) (by decide +kernel)
private theorem row20690 : Covered 20690 20691 :=
  one (certified_pair (j:=20690) (d:=63) p6850210691 p6850210817 (by decide +kernel))
private theorem p6850872757 : Nat.Prime 6850872757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 5), (7, 1), (13, 1), (73, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p73 (.cons p1061 .nil)))))) (by decide +kernel)
private theorem p454543 : Nat.Prime 454543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (71, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 (.cons p97 .nil))))) (by decide +kernel)
private theorem p7272689 : Nat.Prime 7272689 :=
  certified_prime (a:=3) (f:=[(2, 4), (454543, 1)]) (.cons p2 (.cons p454543 .nil)) (by decide +kernel)
private theorem p6850873039 : Nat.Prime 6850873039 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (157, 1), (7272689, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p7272689 .nil)))) (by decide +kernel)
private theorem row20691 : Covered 20691 20692 :=
  one (certified_pair (j:=20691) (d:=141) p6850872757 p6850873039 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p26111 : Nat.Prime 26111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p835553 : Nat.Prime 835553 :=
  certified_prime (a:=3) (f:=[(2, 5), (26111, 1)]) (.cons p2 (.cons p26111 .nil)) (by decide +kernel)
private theorem p16711061 : Nat.Prime 16711061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (835553, 1)]) (.cons p2 (.cons p5 (.cons p835553 .nil))) (by decide +kernel)
private theorem p6851535011 : Nat.Prime 6851535011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (16711061, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p16711061 .nil)))) (by decide +kernel)
private theorem p9309151 : Nat.Prime 9309151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (137, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p151 .nil))))) (by decide +kernel)
private theorem p6851535137 : Nat.Prime 6851535137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (23, 1), (9309151, 1)]) (.cons p2 (.cons p23 (.cons p9309151 .nil))) (by decide +kernel)
private theorem row20692 : Covered 20692 20693 :=
  one (certified_pair (j:=20692) (d:=63) p6851535011 p6851535137 (by decide +kernel))
private theorem p7529887 : Nat.Prime 7529887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p4597 .nil))))) (by decide +kernel)
private theorem p6852197171 : Nat.Prime 6852197171 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (7529887, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p7529887 .nil))))) (by decide +kernel)
private theorem p27793 : Nat.Prime 27793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p6852197393 : Nat.Prime 6852197393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (811, 1), (27793, 1)]) (.cons p2 (.cons p19 (.cons p811 (.cons p27793 .nil)))) (by decide +kernel)
private theorem row20693 : Covered 20693 20694 :=
  one (certified_pair (j:=20693) (d:=111) p6852197171 p6852197393 (by decide +kernel))
private theorem p6852859501 : Nat.Prime 6852859501 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 2), (3, 1), (5, 3), (29, 1), (263, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p263 (.cons p599 .nil)))))) (by decide +kernel)
private theorem p21569 : Nat.Prime 21569 :=
  certified_prime (a:=3) (f:=[(2, 6), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p6852859543 : Nat.Prime 6852859543 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (929, 1), (21569, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p929 (.cons p21569 .nil))))) (by decide +kernel)
private theorem row20694 : Covered 20694 20695 :=
  one (certified_pair (j:=20694) (d:=21) p6852859501 p6852859543 (by decide +kernel))
private theorem p254437 : Nat.Prime 254437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p233 .nil))))) (by decide +kernel)
private theorem p1017749 : Nat.Prime 1017749 :=
  certified_prime (a:=2) (f:=[(2, 2), (254437, 1)]) (.cons p2 (.cons p254437 .nil)) (by decide +kernel)
private theorem p6853521767 : Nat.Prime 6853521767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (37, 1), (1017749, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p1017749 .nil))))) (by decide +kernel)
private theorem p26759 : Nat.Prime 26759 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (787, 1)]) (.cons p2 (.cons p17 (.cons p787 .nil))) (by decide +kernel)
private theorem p1016843 : Nat.Prime 1016843 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (26759, 1)]) (.cons p2 (.cons p19 (.cons p26759 .nil))) (by decide +kernel)
private theorem p6853521821 : Nat.Prime 6853521821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (337, 1), (1016843, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p1016843 .nil)))) (by decide +kernel)
private theorem row20695 : Covered 20695 20696 :=
  one (certified_pair (j:=20695) (d:=27) p6853521767 p6853521821 (by decide +kernel))
private theorem p24169 : Nat.Prime 24169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6854183387 : Nat.Prime 6854183387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (439, 1), (24169, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p439 (.cons p24169 .nil))))) (by decide +kernel)
private theorem p10313 : Nat.Prime 10313 :=
  certified_prime (a:=3) (f:=[(2, 3), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p83077 : Nat.Prime 83077 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p6854184809 : Nat.Prime 6854184809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (10313, 1), (83077, 1)]) (.cons p2 (.cons p10313 (.cons p83077 .nil))) (by decide +kernel)
private theorem row20696 : Covered 20696 20697 :=
  one (certified_pair (j:=20696) (d:=711) p6854183387 p6854184809 (by decide +kernel))
private theorem p116579 : Nat.Prime 116579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (757, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p757 .nil)))) (by decide +kernel)
private theorem p6854845201 : Nat.Prime 6854845201 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (5, 2), (7, 2), (116579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p116579 .nil))))) (by decide +kernel)
private theorem p1107049 : Nat.Prime 1107049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (193, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p239 .nil)))) (by decide +kernel)
private theorem p26569177 : Nat.Prime 26569177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1107049, 1)]) (.cons p2 (.cons p3 (.cons p1107049 .nil))) (by decide +kernel)
private theorem p6854847667 : Nat.Prime 6854847667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (26569177, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p26569177 .nil)))) (by decide +kernel)
private theorem row20697 : Covered 20697 20698 :=
  one (certified_pair (j:=20697) (d:=1233) p6854845201 p6854847667 (by decide +kernel))
private theorem p26987 : Nat.Prime 26987 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (131, 1)]) (.cons p2 (.cons p103 (.cons p131 .nil))) (by decide +kernel)
private theorem p6855507611 : Nat.Prime 6855507611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (191, 1), (26987, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p191 (.cons p26987 .nil)))))) (by decide +kernel)
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p856938749 : Nat.Prime 856938749 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (2707, 1), (2729, 1)]) (.cons p2 (.cons p29 (.cons p2707 (.cons p2729 .nil)))) (by decide +kernel)
private theorem p6855509993 : Nat.Prime 6855509993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (856938749, 1)]) (.cons p2 (.cons p856938749 .nil)) (by decide +kernel)
private theorem row20698 : Covered 20698 20699 :=
  one (certified_pair (j:=20698) (d:=1191) p6855507611 p6855509993 (by decide +kernel))
private theorem p16229 : Nat.Prime 16229 :=
  certified_prime (a:=2) (f:=[(2, 2), (4057, 1)]) (.cons p2 (.cons p4057 .nil)) (by decide +kernel)
private theorem p2661557 : Nat.Prime 2661557 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (16229, 1)]) (.cons p2 (.cons p41 (.cons p16229 .nil))) (by decide +kernel)
private theorem p6856170833 : Nat.Prime 6856170833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (23, 1), (2661557, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p2661557 .nil)))) (by decide +kernel)
private theorem p40330421 : Nat.Prime 40330421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (181, 1), (857, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p181 (.cons p857 .nil))))) (by decide +kernel)
private theorem p6856171571 : Nat.Prime 6856171571 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (40330421, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p40330421 .nil)))) (by decide +kernel)
private theorem row20699 : Covered 20699 20700 :=
  one (certified_pair (j:=20699) (d:=369) p6856170833 p6856171571 (by decide +kernel))
private theorem p25395679 : Nat.Prime 25395679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (73, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p73 (.cons p251 .nil)))))) (by decide +kernel)
private theorem p6856833331 : Nat.Prime 6856833331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (25395679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p25395679 .nil)))) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p18119 : Nat.Prime 18119 :=
  certified_prime (a:=17) (f:=[(2, 1), (9059, 1)]) (.cons p2 (.cons p9059 .nil)) (by decide +kernel)
private theorem p326143 : Nat.Prime 326143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (18119, 1)]) (.cons p2 (.cons p3 (.cons p18119 .nil))) (by decide +kernel)
private theorem p1956859 : Nat.Prime 1956859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (326143, 1)]) (.cons p2 (.cons p3 (.cons p326143 .nil))) (by decide +kernel)
private theorem p6856833937 : Nat.Prime 6856833937 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (73, 1), (1956859, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1956859 .nil)))) (by decide +kernel)
private theorem row20700 : Covered 20700 20701 :=
  one (certified_pair (j:=20700) (d:=303) p6856833331 p6856833937 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p53951 : Nat.Prime 53951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (13, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p6857495807 : Nat.Prime 6857495807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (1297, 1), (53951, 1)]) (.cons p2 (.cons p7 (.cons p1297 (.cons p53951 .nil)))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p504821 : Nat.Prime 504821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (587, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p587 .nil)))) (by decide +kernel)
private theorem p1009643 : Nat.Prime 1009643 :=
  certified_prime (a:=2) (f:=[(2, 1), (504821, 1)]) (.cons p2 (.cons p504821 .nil)) (by decide +kernel)
private theorem p6057859 : Nat.Prime 6057859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1009643, 1)]) (.cons p2 (.cons p3 (.cons p1009643 .nil))) (by decide +kernel)
private theorem p6857496389 : Nat.Prime 6857496389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (283, 1), (6057859, 1)]) (.cons p2 (.cons p283 (.cons p6057859 .nil))) (by decide +kernel)
private theorem row20701 : Covered 20701 20702 :=
  one (certified_pair (j:=20701) (d:=291) p6857495807 p6857496389 (by decide +kernel))
private theorem p10301 : Nat.Prime 10301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p41611 : Nat.Prime 41611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p73 .nil))))) (by decide +kernel)
private theorem p3429079289 : Nat.Prime 3429079289 :=
  certified_prime (a:=3) (f:=[(2, 3), (10301, 1), (41611, 1)]) (.cons p2 (.cons p10301 (.cons p41611 .nil))) (by decide +kernel)
private theorem p6858158579 : Nat.Prime 6858158579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3429079289, 1)]) (.cons p2 (.cons p3429079289 .nil)) (by decide +kernel)
private theorem p216373 : Nat.Prime 216373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p73 .nil))))) (by decide +kernel)
private theorem p6858158609 : Nat.Prime 6858158609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (283, 1), (216373, 1)]) (.cons p2 (.cons p7 (.cons p283 (.cons p216373 .nil)))) (by decide +kernel)
private theorem row20702 : Covered 20702 20703 :=
  one (certified_pair (j:=20702) (d:=15) p6858158579 p6858158609 (by decide +kernel))
private theorem p17861513 : Nat.Prime 17861513 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (137, 1), (379, 1)]) (.cons p2 (.cons p43 (.cons p137 (.cons p379 .nil)))) (by decide +kernel)
private theorem p6858820993 : Nat.Prime 6858820993 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 7), (3, 1), (17861513, 1)]) (.cons p2 (.cons p3 (.cons p17861513 .nil))) (by decide +kernel)
private theorem p609673 : Nat.Prime 609673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p191 .nil))))) (by decide +kernel)
private theorem p6858821251 : Nat.Prime 6858821251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 4), (609673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p609673 .nil)))) (by decide +kernel)
private theorem row20703 : Covered 20703 20704 :=
  one (certified_pair (j:=20703) (d:=129) p6858820993 p6858821251 (by decide +kernel))
private theorem p5431 : Nat.Prime 5431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p244981549 : Nat.Prime 244981549 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (7, 1), (179, 1), (5431, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p179 (.cons p5431 .nil))))) (by decide +kernel)
private theorem p6859483373 : Nat.Prime 6859483373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (244981549, 1)]) (.cons p2 (.cons p7 (.cons p244981549 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p13513 : Nat.Prime 13513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p563 .nil))) (by decide +kernel)
private theorem p459443 : Nat.Prime 459443 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (13513, 1)]) (.cons p2 (.cons p17 (.cons p13513 .nil))) (by decide +kernel)
private theorem p6859483991 : Nat.Prime 6859483991 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (1493, 1), (459443, 1)]) (.cons p2 (.cons p5 (.cons p1493 (.cons p459443 .nil)))) (by decide +kernel)
private theorem row20704 : Covered 20704 20705 :=
  one (certified_pair (j:=20704) (d:=309) p6859483373 p6859483991 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p1914103 : Nat.Prime 1914103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (2473, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2473 .nil)))) (by decide +kernel)
private theorem p7656413 : Nat.Prime 7656413 :=
  certified_prime (a:=2) (f:=[(2, 2), (1914103, 1)]) (.cons p2 (.cons p1914103 .nil)) (by decide +kernel)
private theorem p428759129 : Nat.Prime 428759129 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (7656413, 1)]) (.cons p2 (.cons p7 (.cons p7656413 .nil))) (by decide +kernel)
private theorem p3430073033 : Nat.Prime 3430073033 :=
  certified_prime (a:=3) (f:=[(2, 3), (428759129, 1)]) (.cons p2 (.cons p428759129 .nil)) (by decide +kernel)
private theorem p6860146067 : Nat.Prime 6860146067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3430073033, 1)]) (.cons p2 (.cons p3430073033 .nil)) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p10723 : Nat.Prime 10723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1787, 1)]) (.cons p2 (.cons p3 (.cons p1787 .nil))) (by decide +kernel)
private theorem p6860146481 : Nat.Prime 6860146481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (727, 1), (10723, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p727 (.cons p10723 .nil))))) (by decide +kernel)
private theorem row20705 : Covered 20705 20706 :=
  one (certified_pair (j:=20705) (d:=207) p6860146067 p6860146481 (by decide +kernel))
private theorem p6860808793 : Nat.Prime 6860808793 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (359, 1), (433, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p433 (.cons p613 .nil))))) (by decide +kernel)
private theorem p37991 : Nat.Prime 37991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p131 .nil)))) (by decide +kernel)
private theorem p75983 : Nat.Prime 75983 :=
  certified_prime (a:=5) (f:=[(2, 1), (37991, 1)]) (.cons p2 (.cons p37991 .nil)) (by decide +kernel)
private theorem p6860809003 : Nat.Prime 6860809003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (149, 1), (75983, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p149 (.cons p75983 .nil))))) (by decide +kernel)
private theorem row20706 : Covered 20706 20707 :=
  one (certified_pair (j:=20706) (d:=105) p6860808793 p6860809003 (by decide +kernel))
private theorem p9613 : Nat.Prime 9613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p6861471011 : Nat.Prime 6861471011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (137, 1), (521, 1), (9613, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p521 (.cons p9613 .nil))))) (by decide +kernel)
private theorem p6861472097 : Nat.Prime 6861472097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (47, 2), (113, 1), (859, 1)]) (.cons p2 (.cons p47 (.cons p113 (.cons p859 .nil)))) (by decide +kernel)
private theorem row20707 : Covered 20707 20708 :=
  one (certified_pair (j:=20707) (d:=543) p6861471011 p6861472097 (by decide +kernel))
private theorem p15679 : Nat.Prime 15679 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p36500713 : Nat.Prime 36500713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (97, 1), (15679, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p15679 .nil)))) (by decide +kernel)
private theorem p3431067023 : Nat.Prime 3431067023 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (36500713, 1)]) (.cons p2 (.cons p47 (.cons p36500713 .nil))) (by decide +kernel)
private theorem p6862134047 : Nat.Prime 6862134047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3431067023, 1)]) (.cons p2 (.cons p3431067023 .nil)) (by decide +kernel)
private theorem p54193 : Nat.Prime 54193 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p1129 .nil))) (by decide +kernel)
private theorem p1715533609 : Nat.Prime 1715533609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1319, 1), (54193, 1)]) (.cons p2 (.cons p3 (.cons p1319 (.cons p54193 .nil)))) (by decide +kernel)
private theorem p6862134437 : Nat.Prime 6862134437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1715533609, 1)]) (.cons p2 (.cons p1715533609 .nil)) (by decide +kernel)
private theorem row20708 : Covered 20708 20709 :=
  one (certified_pair (j:=20708) (d:=195) p6862134047 p6862134437 (by decide +kernel))
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p30983 : Nat.Prime 30983 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2213, 1)]) (.cons p2 (.cons p7 (.cons p2213 .nil))) (by decide +kernel)
private theorem p6862796467 : Nat.Prime 6862796467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (67, 1), (30983, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p67 (.cons p30983 .nil)))))) (by decide +kernel)
private theorem p494723 : Nat.Prime 494723 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1), (277, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p277 .nil)))) (by decide +kernel)
private theorem p6862797457 : Nat.Prime 6862797457 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (17, 2), (494723, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p494723 .nil)))) (by decide +kernel)
private theorem row20709 : Covered 20709 20710 :=
  one (certified_pair (j:=20709) (d:=495) p6862796467 p6862797457 (by decide +kernel))
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p6863458961 : Nat.Prime 6863458961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (719, 1), (7019, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p719 (.cons p7019 .nil))))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5813 : Nat.Prime 5813 :=
  certified_prime (a:=2) (f:=[(2, 2), (1453, 1)]) (.cons p2 (.cons p1453 .nil)) (by decide +kernel)
private theorem p244147 : Nat.Prime 244147 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (5813, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5813 .nil)))) (by decide +kernel)
private theorem p3431730233 : Nat.Prime 3431730233 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (251, 1), (244147, 1)]) (.cons p2 (.cons p7 (.cons p251 (.cons p244147 .nil)))) (by decide +kernel)
private theorem p6863460467 : Nat.Prime 6863460467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3431730233, 1)]) (.cons p2 (.cons p3431730233 .nil)) (by decide +kernel)
private theorem row20710 : Covered 20710 20711 :=
  one (certified_pair (j:=20710) (d:=753) p6863458961 p6863460467 (by decide +kernel))
private theorem p1716030493 : Nat.Prime 1716030493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (97, 1), (223, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 (.cons p223 (.cons p601 .nil)))))) (by decide +kernel)
private theorem p6864121973 : Nat.Prime 6864121973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1716030493, 1)]) (.cons p2 (.cons p1716030493 .nil)) (by decide +kernel)
private theorem p3432061511 : Nat.Prime 3432061511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (139, 1), (239, 1), (10331, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p239 (.cons p10331 .nil))))) (by decide +kernel)
private theorem p6864123023 : Nat.Prime 6864123023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3432061511, 1)]) (.cons p2 (.cons p3432061511 .nil)) (by decide +kernel)
private theorem row20711 : Covered 20711 20712 :=
  one (certified_pair (j:=20711) (d:=525) p6864121973 p6864123023 (by decide +kernel))
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p6864784621 : Nat.Prime 6864784621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 2), (149, 1), (2657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p149 (.cons p2657 .nil)))))) (by decide +kernel)
private theorem p368243 : Nat.Prime 368243 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (907, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p907 .nil)))) (by decide +kernel)
private theorem p6864786007 : Nat.Prime 6864786007 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (239, 1), (368243, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p239 (.cons p368243 .nil))))) (by decide +kernel)
private theorem row20712 : Covered 20712 20713 :=
  one (certified_pair (j:=20712) (d:=693) p6864784621 p6864786007 (by decide +kernel))
private theorem p14281 : Nat.Prime 14281 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p79830791 : Nat.Prime 79830791 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (13, 1), (43, 1), (14281, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 (.cons p14281 .nil))))) (by decide +kernel)
private theorem p6865448027 : Nat.Prime 6865448027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (79830791, 1)]) (.cons p2 (.cons p43 (.cons p79830791 .nil))) (by decide +kernel)
private theorem p6865448297 : Nat.Prime 6865448297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (23, 1), (47, 2), (127, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 (.cons p47 (.cons p127 .nil)))))) (by decide +kernel)
private theorem row20713 : Covered 20713 20714 :=
  one (certified_pair (j:=20713) (d:=135) p6865448027 p6865448297 (by decide +kernel))
private theorem p833873 : Nat.Prime 833873 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (19, 1), (211, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p211 .nil)))) (by decide +kernel)
private theorem p6866110283 : Nat.Prime 6866110283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (179, 1), (833873, 1)]) (.cons p2 (.cons p23 (.cons p179 (.cons p833873 .nil)))) (by decide +kernel)
private theorem p21023 : Nat.Prime 21023 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p23 (.cons p457 .nil))) (by decide +kernel)
private theorem p6866111801 : Nat.Prime 6866111801 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (5, 2), (23, 1), (71, 1), (21023, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p71 (.cons p21023 .nil))))) (by decide +kernel)
private theorem row20714 : Covered 20714 20715 :=
  one (certified_pair (j:=20714) (d:=759) p6866110283 p6866111801 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p484531 : Nat.Prime 484531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p521 .nil))))) (by decide +kernel)
private theorem p1144462223 : Nat.Prime 1144462223 :=
  certified_prime (a:=5) (f:=[(2, 1), (1181, 1), (484531, 1)]) (.cons p2 (.cons p1181 (.cons p484531 .nil))) (by decide +kernel)
private theorem p6866773339 : Nat.Prime 6866773339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1144462223, 1)]) (.cons p2 (.cons p3 (.cons p1144462223 .nil))) (by decide +kernel)
private theorem p6911 : Nat.Prime 6911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p691 .nil))) (by decide +kernel)
private theorem p1382201 : Nat.Prime 1382201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (6911, 1)]) (.cons p2 (.cons p5 (.cons p6911 .nil))) (by decide +kernel)
private theorem p6866774569 : Nat.Prime 6866774569 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 3), (23, 1), (1382201, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1382201 .nil)))) (by decide +kernel)
private theorem row20715 : Covered 20715 20716 :=
  one (certified_pair (j:=20715) (d:=615) p6866773339 p6866774569 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p18517 : Nat.Prime 18517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1543, 1)]) (.cons p2 (.cons p3 (.cons p1543 .nil))) (by decide +kernel)
private theorem p201983437 : Nat.Prime 201983437 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (101, 1), (18517, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p18517 .nil)))) (by decide +kernel)
private theorem p6867436859 : Nat.Prime 6867436859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (201983437, 1)]) (.cons p2 (.cons p17 (.cons p201983437 .nil))) (by decide +kernel)
private theorem p7621 : Nat.Prime 7621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p4877441 : Nat.Prime 4877441 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7621, 1)]) (.cons p2 (.cons p5 (.cons p7621 .nil))) (by decide +kernel)
private theorem p858429617 : Nat.Prime 858429617 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (4877441, 1)]) (.cons p2 (.cons p11 (.cons p4877441 .nil))) (by decide +kernel)
private theorem p6867436937 : Nat.Prime 6867436937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (858429617, 1)]) (.cons p2 (.cons p858429617 .nil)) (by decide +kernel)
private theorem row20716 : Covered 20716 20717 :=
  one (certified_pair (j:=20716) (d:=39) p6867436859 p6867436937 (by decide +kernel))
private theorem p6868099811 : Nat.Prime 6868099811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (109, 1), (139, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p109 (.cons p139 (.cons p317 .nil))))))) (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p136099 : Nat.Prime 136099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7561, 1)]) (.cons p2 (.cons p3 (.cons p7561 .nil))) (by decide +kernel)
private theorem p6868099937 : Nat.Prime 6868099937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (19, 1), (83, 1), (136099, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p136099 .nil)))) (by decide +kernel)
private theorem row20717 : Covered 20717 20718 :=
  one (certified_pair (j:=20717) (d:=63) p6868099811 p6868099937 (by decide +kernel))
private theorem p6868762627 : Nat.Prime 6868762627 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (61, 1), (827, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 (.cons p827 (.cons p2063 .nil)))))) (by decide +kernel)
private theorem p13931 : Nat.Prime 13931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p199 .nil)))) (by decide +kernel)
private theorem p6868763137 : Nat.Prime 6868763137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 9), (3, 2), (107, 1), (13931, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p13931 .nil)))) (by decide +kernel)
private theorem row20718 : Covered 20718 20719 :=
  one (certified_pair (j:=20718) (d:=255) p6868762627 p6868763137 (by decide +kernel))
private theorem p686942569 : Nat.Prime 686942569 :=
  certified_prime (a:=28) (f:=[(2, 3), (3, 2), (13, 1), (19, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p107 .nil))))) (by decide +kernel)
private theorem p6869425691 : Nat.Prime 6869425691 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (686942569, 1)]) (.cons p2 (.cons p5 (.cons p686942569 .nil))) (by decide +kernel)
private theorem p11551 : Nat.Prime 11551 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p27699299 : Nat.Prime 27699299 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (109, 1), (11551, 1)]) (.cons p2 (.cons p11 (.cons p109 (.cons p11551 .nil)))) (by decide +kernel)
private theorem p6869426153 : Nat.Prime 6869426153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (31, 1), (27699299, 1)]) (.cons p2 (.cons p31 (.cons p27699299 .nil))) (by decide +kernel)
private theorem row20719 : Covered 20719 20720 :=
  one (certified_pair (j:=20719) (d:=231) p6869425691 p6869426153 (by decide +kernel))
private theorem p23041 : Nat.Prime 23041 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p6870088889 : Nat.Prime 6870088889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (47, 1), (61, 1), (23041, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p61 (.cons p23041 .nil))))) (by decide +kernel)
private theorem p84761 : Nat.Prime 84761 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p169523 : Nat.Prime 169523 :=
  certified_prime (a:=2) (f:=[(2, 1), (84761, 1)]) (.cons p2 (.cons p84761 .nil)) (by decide +kernel)
private theorem p6870089099 : Nat.Prime 6870089099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (881, 1), (169523, 1)]) (.cons p2 (.cons p23 (.cons p881 (.cons p169523 .nil)))) (by decide +kernel)
private theorem row20720 : Covered 20720 20721 :=
  one (certified_pair (j:=20720) (d:=105) p6870088889 p6870089099 (by decide +kernel))
private theorem p2982097 : Nat.Prime 2982097 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 5), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p17892583 : Nat.Prime 17892583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2982097, 1)]) (.cons p2 (.cons p3 (.cons p2982097 .nil))) (by decide +kernel)
private theorem p71570333 : Nat.Prime 71570333 :=
  certified_prime (a:=2) (f:=[(2, 2), (17892583, 1)]) (.cons p2 (.cons p17892583 .nil)) (by decide +kernel)
private theorem p6870751969 : Nat.Prime 6870751969 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 5), (3, 1), (71570333, 1)]) (.cons p2 (.cons p3 (.cons p71570333 .nil))) (by decide +kernel)
private theorem p2446849 : Nat.Prime 2446849 :=
  certified_prime (a:=7) (f:=[(2, 9), (3, 4), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p29362189 : Nat.Prime 29362189 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (2446849, 1)]) (.cons p2 (.cons p3 (.cons p2446849 .nil))) (by decide +kernel)
private theorem p6870752227 : Nat.Prime 6870752227 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (29362189, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29362189 .nil)))) (by decide +kernel)
private theorem row20721 : Covered 20721 20722 :=
  one (certified_pair (j:=20721) (d:=129) p6870751969 p6870752227 (by decide +kernel))
private theorem p36165343 : Nat.Prime 36165343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (727, 1), (8291, 1)]) (.cons p2 (.cons p3 (.cons p727 (.cons p8291 .nil)))) (by decide +kernel)
private theorem p6871415171 : Nat.Prime 6871415171 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (19, 1), (36165343, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p36165343 .nil)))) (by decide +kernel)
private theorem p49523 : Nat.Prime 49523 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2251, 1)]) (.cons p2 (.cons p11 (.cons p2251 .nil))) (by decide +kernel)
private theorem p6871415297 : Nat.Prime 6871415297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 9), (271, 1), (49523, 1)]) (.cons p2 (.cons p271 (.cons p49523 .nil))) (by decide +kernel)
private theorem row20722 : Covered 20722 20723 :=
  one (certified_pair (j:=20722) (d:=63) p6871415171 p6871415297 (by decide +kernel))
private theorem p7951 : Nat.Prime 7951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p238531 : Nat.Prime 238531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7951 .nil)))) (by decide +kernel)
private theorem p6872078111 : Nat.Prime 6872078111 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 1), (5, 1), (43, 1), (67, 1), (238531, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p67 (.cons p238531 .nil))))) (by decide +kernel)
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p223061 : Nat.Prime 223061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (587, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p587 .nil)))) (by decide +kernel)
private theorem p446123 : Nat.Prime 446123 :=
  certified_prime (a:=2) (f:=[(2, 1), (223061, 1)]) (.cons p2 (.cons p223061 .nil)) (by decide +kernel)
private theorem p6872078693 : Nat.Prime 6872078693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3851, 1), (446123, 1)]) (.cons p2 (.cons p3851 (.cons p446123 .nil))) (by decide +kernel)
private theorem row20723 : Covered 20723 20724 :=
  one (certified_pair (j:=20723) (d:=291) p6872078111 p6872078693 (by decide +kernel))
private theorem p117809 : Nat.Prime 117809 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (199, 1)]) (.cons p2 (.cons p37 (.cons p199 .nil))) (by decide +kernel)
private theorem p6872741443 : Nat.Prime 6872741443 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (463, 1), (117809, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p463 (.cons p117809 .nil))))) (by decide +kernel)
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p6872741761 : Nat.Prime 6872741761 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (1289, 1), (2777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1289 (.cons p2777 .nil))))) (by decide +kernel)
private theorem row20724 : Covered 20724 20725 :=
  one (certified_pair (j:=20724) (d:=159) p6872741443 p6872741761 (by decide +kernel))
private theorem p28753 : Nat.Prime 28753 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p599 .nil))) (by decide +kernel)
private theorem p6873404651 : Nat.Prime 6873404651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (683, 1), (28753, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p683 (.cons p28753 .nil))))) (by decide +kernel)
private theorem p8821 : Nat.Prime 8821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p88211 : Nat.Prime 88211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (8821, 1)]) (.cons p2 (.cons p5 (.cons p8821 .nil))) (by decide +kernel)
private theorem p1764221 : Nat.Prime 1764221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (88211, 1)]) (.cons p2 (.cons p5 (.cons p88211 .nil))) (by decide +kernel)
private theorem p6873405017 : Nat.Prime 6873405017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (487, 1), (1764221, 1)]) (.cons p2 (.cons p487 (.cons p1764221 .nil))) (by decide +kernel)
private theorem row20725 : Covered 20725 20726 :=
  one (certified_pair (j:=20725) (d:=183) p6873404651 p6873405017 (by decide +kernel))
private theorem p215353 : Nat.Prime 215353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (997, 1)]) (.cons p2 (.cons p3 (.cons p997 .nil))) (by decide +kernel)
private theorem p245502421 : Nat.Prime 245502421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (215353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p215353 .nil))))) (by decide +kernel)
private theorem p6874067789 : Nat.Prime 6874067789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (245502421, 1)]) (.cons p2 (.cons p7 (.cons p245502421 .nil))) (by decide +kernel)
private theorem p8377 : Nat.Prime 8377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p50263 : Nat.Prime 50263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8377, 1)]) (.cons p2 (.cons p3 (.cons p8377 .nil))) (by decide +kernel)
private theorem p6874068407 : Nat.Prime 6874068407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (59, 1), (61, 1), (50263, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p61 (.cons p50263 .nil))))) (by decide +kernel)
private theorem row20726 : Covered 20726 20727 :=
  one (certified_pair (j:=20726) (d:=309) p6874067789 p6874068407 (by decide +kernel))
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p6874731307 : Nat.Prime 6874731307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (31, 1), (409, 1), (3347, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p409 (.cons p3347 .nil))))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p162293 : Nat.Prime 162293 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (3121, 1)]) (.cons p2 (.cons p13 (.cons p3121 .nil))) (by decide +kernel)
private theorem p6874731481 : Nat.Prime 6874731481 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (353, 1), (162293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p353 (.cons p162293 .nil))))) (by decide +kernel)
private theorem row20727 : Covered 20727 20728 :=
  one (certified_pair (j:=20727) (d:=87) p6874731307 p6874731481 (by decide +kernel))
private theorem p491099573 : Nat.Prime 491099573 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (101, 1), (167, 1), (251, 1)]) (.cons p2 (.cons p29 (.cons p101 (.cons p167 (.cons p251 .nil))))) (by decide +kernel)
private theorem p6875394023 : Nat.Prime 6875394023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (491099573, 1)]) (.cons p2 (.cons p7 (.cons p491099573 .nil))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p13967 : Nat.Prime 13967 :=
  certified_prime (a:=5) (f:=[(2, 1), (6983, 1)]) (.cons p2 (.cons p6983 .nil)) (by decide +kernel)
private theorem p6875395421 : Nat.Prime 6875395421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (151, 1), (163, 1), (13967, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p163 (.cons p13967 .nil))))) (by decide +kernel)
private theorem row20728 : Covered 20728 20729 :=
  one (certified_pair (j:=20728) (d:=699) p6875394023 p6875395421 (by decide +kernel))
private theorem p6876057707 : Nat.Prime 6876057707 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (151, 1), (193, 1), (887, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p151 (.cons p193 (.cons p887 .nil)))))) (by decide +kernel)
private theorem p55921 : Nat.Prime 55921 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p559211 : Nat.Prime 559211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (55921, 1)]) (.cons p2 (.cons p5 (.cons p55921 .nil))) (by decide +kernel)
private theorem p6876058457 : Nat.Prime 6876058457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (53, 1), (559211, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p559211 .nil)))) (by decide +kernel)
private theorem row20729 : Covered 20729 20730 :=
  one (certified_pair (j:=20729) (d:=375) p6876057707 p6876058457 (by decide +kernel))
private theorem p791519 : Nat.Prime 791519 :=
  certified_prime (a:=19) (f:=[(2, 1), (7, 1), (13, 1), (4349, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p4349 .nil)))) (by decide +kernel)
private theorem p1583039 : Nat.Prime 1583039 :=
  certified_prime (a:=19) (f:=[(2, 1), (791519, 1)]) (.cons p2 (.cons p791519 .nil)) (by decide +kernel)
private theorem p6876721417 : Nat.Prime 6876721417 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (181, 1), (1583039, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p1583039 .nil)))) (by decide +kernel)
private theorem p53507 : Nat.Prime 53507 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (863, 1)]) (.cons p2 (.cons p31 (.cons p863 .nil))) (by decide +kernel)
private theorem p3638477 : Nat.Prime 3638477 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (53507, 1)]) (.cons p2 (.cons p17 (.cons p53507 .nil))) (by decide +kernel)
private theorem p6876721531 : Nat.Prime 6876721531 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (3638477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3638477 .nil))))) (by decide +kernel)
private theorem row20730 : Covered 20730 20731 :=
  one (certified_pair (j:=20730) (d:=57) p6876721417 p6876721531 (by decide +kernel))
private theorem p7793 : Nat.Prime 7793 :=
  certified_prime (a:=3) (f:=[(2, 4), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p3438692423 : Nat.Prime 3438692423 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1), (647, 1), (7793, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p647 (.cons p7793 .nil))))) (by decide +kernel)
private theorem p6877384847 : Nat.Prime 6877384847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3438692423, 1)]) (.cons p2 (.cons p3438692423 .nil)) (by decide +kernel)
private theorem p11593 : Nat.Prime 11593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p21187 : Nat.Prime 21187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 .nil)))) (by decide +kernel)
private theorem p6877384949 : Nat.Prime 6877384949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11593, 1), (21187, 1)]) (.cons p2 (.cons p7 (.cons p11593 (.cons p21187 .nil)))) (by decide +kernel)
private theorem row20731 : Covered 20731 20732 :=
  one (certified_pair (j:=20731) (d:=51) p6877384847 p6877384949 (by decide +kernel))
private theorem p454777 : Nat.Prime 454777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (2707, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2707 .nil)))) (by decide +kernel)
private theorem p6878047349 : Nat.Prime 6878047349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (199, 1), (454777, 1)]) (.cons p2 (.cons p19 (.cons p199 (.cons p454777 .nil)))) (by decide +kernel)
private theorem p136991 : Nat.Prime 136991 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p103 .nil))))) (by decide +kernel)
private theorem p1643893 : Nat.Prime 1643893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (136991, 1)]) (.cons p2 (.cons p3 (.cons p136991 .nil))) (by decide +kernel)
private theorem p6575573 : Nat.Prime 6575573 :=
  certified_prime (a:=2) (f:=[(2, 2), (1643893, 1)]) (.cons p2 (.cons p1643893 .nil)) (by decide +kernel)
private theorem p6878049359 : Nat.Prime 6878049359 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (523, 1), (6575573, 1)]) (.cons p2 (.cons p523 (.cons p6575573 .nil))) (by decide +kernel)
private theorem row20732 : Covered 20732 20733 :=
  one (certified_pair (j:=20732) (d:=1005) p6878047349 p6878049359 (by decide +kernel))
private theorem p13831 : Nat.Prime 13831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 .nil)))) (by decide +kernel)
private theorem p3734371 : Nat.Prime 3734371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (13831, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13831 .nil)))) (by decide +kernel)
private theorem p6878711383 : Nat.Prime 6878711383 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (307, 1), (3734371, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p3734371 .nil)))) (by decide +kernel)
private theorem p286613 : Nat.Prime 286613 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (907, 1)]) (.cons p2 (.cons p79 (.cons p907 .nil))) (by decide +kernel)
private theorem p22929041 : Nat.Prime 22929041 :=
  certified_prime (a:=13) (f:=[(2, 4), (5, 1), (286613, 1)]) (.cons p2 (.cons p5 (.cons p286613 .nil))) (by decide +kernel)
private theorem p6878712301 : Nat.Prime 6878712301 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (22929041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p22929041 .nil)))) (by decide +kernel)
private theorem row20733 : Covered 20733 20734 :=
  one (certified_pair (j:=20733) (d:=459) p6878711383 p6878712301 (by decide +kernel))
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p1329091 : Nat.Prime 1329091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (6329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6329 .nil))))) (by decide +kernel)
private theorem p6879375017 : Nat.Prime 6879375017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (647, 1), (1329091, 1)]) (.cons p2 (.cons p647 (.cons p1329091 .nil))) (by decide +kernel)
private theorem p12619 : Nat.Prime 12619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (701, 1)]) (.cons p2 (.cons p3 (.cons p701 .nil))) (by decide +kernel)
private theorem p4164271 : Nat.Prime 4164271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (12619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p12619 .nil))))) (by decide +kernel)
private theorem p491383979 : Nat.Prime 491383979 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (4164271, 1)]) (.cons p2 (.cons p59 (.cons p4164271 .nil))) (by decide +kernel)
private theorem p6879375707 : Nat.Prime 6879375707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (491383979, 1)]) (.cons p2 (.cons p7 (.cons p491383979 .nil))) (by decide +kernel)
private theorem row20734 : Covered 20734 20735 :=
  one (certified_pair (j:=20734) (d:=345) p6879375017 p6879375707 (by decide +kernel))
private theorem p6880038731 : Nat.Prime 6880038731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (173, 1), (439, 1), (9059, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p439 (.cons p9059 .nil))))) (by decide +kernel)
private theorem p224603 : Nat.Prime 224603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (61, 1), (263, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p263 .nil)))) (by decide +kernel)
private theorem p6880039097 : Nat.Prime 6880039097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (547, 1), (224603, 1)]) (.cons p2 (.cons p7 (.cons p547 (.cons p224603 .nil)))) (by decide +kernel)
private theorem row20735 : Covered 20735 20736 :=
  one (certified_pair (j:=20735) (d:=183) p6880038731 p6880039097 (by decide +kernel))
private theorem p8161 : Nat.Prime 8161 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p95565311 : Nat.Prime 95565311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1171, 1), (8161, 1)]) (.cons p2 (.cons p5 (.cons p1171 (.cons p8161 .nil)))) (by decide +kernel)
private theorem p1146783733 : Nat.Prime 1146783733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (95565311, 1)]) (.cons p2 (.cons p3 (.cons p95565311 .nil))) (by decide +kernel)
private theorem p6880702399 : Nat.Prime 6880702399 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (1146783733, 1)]) (.cons p2 (.cons p3 (.cons p1146783733 .nil))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p573391883 : Nat.Prime 573391883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (71, 1), (307, 1), (1879, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p307 (.cons p1879 .nil))))) (by decide +kernel)
private theorem p6880702597 : Nat.Prime 6880702597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (573391883, 1)]) (.cons p2 (.cons p3 (.cons p573391883 .nil))) (by decide +kernel)
private theorem row20736 : Covered 20736 20737 :=
  one (certified_pair (j:=20736) (d:=99) p6880702399 p6880702597 (by decide +kernel))
private theorem p20269 : Nat.Prime 20269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (563, 1)]) (.cons p2 (.cons p3 (.cons p563 .nil))) (by decide +kernel)
private theorem p169751 : Nat.Prime 169751 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 3), (7, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p6881366039 : Nat.Prime 6881366039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (20269, 1), (169751, 1)]) (.cons p2 (.cons p20269 (.cons p169751 .nil))) (by decide +kernel)
private theorem p1720341547 : Nat.Prime 1720341547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (757, 1), (4919, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p757 (.cons p4919 .nil)))))) (by decide +kernel)
private theorem p6881366189 : Nat.Prime 6881366189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1720341547, 1)]) (.cons p2 (.cons p1720341547 .nil)) (by decide +kernel)
private theorem row20737 : Covered 20737 20738 :=
  one (certified_pair (j:=20737) (d:=75) p6881366039 p6881366189 (by decide +kernel))
private theorem p1424261 : Nat.Prime 1424261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (59, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p59 (.cons p71 .nil))))) (by decide +kernel)
private theorem p6882029153 : Nat.Prime 6882029153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (151, 1), (1424261, 1)]) (.cons p2 (.cons p151 (.cons p1424261 .nil))) (by decide +kernel)
private theorem p11282017 : Nat.Prime 11282017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (17, 1), (31, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p223 .nil))))) (by decide +kernel)
private theorem p6882030371 : Nat.Prime 6882030371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (11282017, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p11282017 .nil)))) (by decide +kernel)
private theorem row20738 : Covered 20738 20739 :=
  one (certified_pair (j:=20738) (d:=609) p6882029153 p6882030371 (by decide +kernel))
private theorem p73453 : Nat.Prime 73453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6121, 1)]) (.cons p2 (.cons p3 (.cons p6121 .nil))) (by decide +kernel)
private theorem p6882693007 : Nat.Prime 6882693007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (97, 1), (73453, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p97 (.cons p73453 .nil)))))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p45553 : Nat.Prime 45553 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p6882693877 : Nat.Prime 6882693877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (1399, 1), (45553, 1)]) (.cons p2 (.cons p3 (.cons p1399 (.cons p45553 .nil)))) (by decide +kernel)
private theorem row20739 : Covered 20739 20740 :=
  one (certified_pair (j:=20739) (d:=435) p6882693007 p6882693877 (by decide +kernel))
private theorem p1193369 : Nat.Prime 1193369 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (71, 1), (191, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p191 .nil)))) (by decide +kernel)
private theorem p2386739 : Nat.Prime 2386739 :=
  certified_prime (a:=2) (f:=[(2, 1), (1193369, 1)]) (.cons p2 (.cons p1193369 .nil)) (by decide +kernel)
private theorem p4773479 : Nat.Prime 4773479 :=
  certified_prime (a:=7) (f:=[(2, 1), (2386739, 1)]) (.cons p2 (.cons p2386739 .nil)) (by decide +kernel)
private theorem p6883356719 : Nat.Prime 6883356719 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (103, 1), (4773479, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p4773479 .nil)))) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p489431 : Nat.Prime 489431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (2879, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2879 .nil)))) (by decide +kernel)
private theorem p1720839397 : Nat.Prime 1720839397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (293, 1), (489431, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p489431 .nil)))) (by decide +kernel)
private theorem p6883357589 : Nat.Prime 6883357589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1720839397, 1)]) (.cons p2 (.cons p1720839397 .nil)) (by decide +kernel)
private theorem row20740 : Covered 20740 20741 :=
  one (certified_pair (j:=20740) (d:=435) p6883356719 p6883357589 (by decide +kernel))
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p101235599 : Nat.Prime 101235599 :=
  certified_prime (a:=11) (f:=[(2, 1), (83, 1), (179, 1), (3407, 1)]) (.cons p2 (.cons p83 (.cons p179 (.cons p3407 .nil)))) (by decide +kernel)
private theorem p6884020733 : Nat.Prime 6884020733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (101235599, 1)]) (.cons p2 (.cons p17 (.cons p101235599 .nil))) (by decide +kernel)
private theorem p112103 : Nat.Prime 112103 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (2437, 1)]) (.cons p2 (.cons p23 (.cons p2437 .nil))) (by decide +kernel)
private theorem p181158449 : Nat.Prime 181158449 :=
  certified_prime (a:=3) (f:=[(2, 4), (101, 1), (112103, 1)]) (.cons p2 (.cons p101 (.cons p112103 .nil))) (by decide +kernel)
private theorem p6884021063 : Nat.Prime 6884021063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (181158449, 1)]) (.cons p2 (.cons p19 (.cons p181158449 .nil))) (by decide +kernel)
private theorem row20741 : Covered 20741 20742 :=
  one (certified_pair (j:=20741) (d:=165) p6884020733 p6884021063 (by decide +kernel))
private theorem p1204037 : Nat.Prime 1204037 :=
  certified_prime (a:=2) (f:=[(2, 2), (241, 1), (1249, 1)]) (.cons p2 (.cons p241 (.cons p1249 .nil))) (by decide +kernel)
private theorem p6884683567 : Nat.Prime 6884683567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (953, 1), (1204037, 1)]) (.cons p2 (.cons p3 (.cons p953 (.cons p1204037 .nil)))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p9209 : Nat.Prime 9209 :=
  certified_prime (a:=3) (f:=[(2, 3), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p184181 : Nat.Prime 184181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (9209, 1)]) (.cons p2 (.cons p5 (.cons p9209 .nil))) (by decide +kernel)
private theorem p6884685781 : Nat.Prime 6884685781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (89, 1), (184181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 (.cons p184181 .nil)))))) (by decide +kernel)
private theorem row20742 : Covered 20742 20743 :=
  one (certified_pair (j:=20742) (d:=1107) p6884683567 p6884685781 (by decide +kernel))
private theorem p422881 : Nat.Prime 422881 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p881 .nil)))) (by decide +kernel)
private theorem p6885348443 : Nat.Prime 6885348443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (1163, 1), (422881, 1)]) (.cons p2 (.cons p7 (.cons p1163 (.cons p422881 .nil)))) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p7247 : Nat.Prime 7247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3623, 1)]) (.cons p2 (.cons p3623 .nil)) (by decide +kernel)
private theorem p57977 : Nat.Prime 57977 :=
  certified_prime (a:=3) (f:=[(2, 3), (7247, 1)]) (.cons p2 (.cons p7247 .nil)) (by decide +kernel)
private theorem p6885348521 : Nat.Prime 6885348521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (2969, 1), (57977, 1)]) (.cons p2 (.cons p5 (.cons p2969 (.cons p57977 .nil)))) (by decide +kernel)
private theorem row20743 : Covered 20743 20744 :=
  one (certified_pair (j:=20743) (d:=39) p6885348443 p6885348521 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p64483 : Nat.Prime 64483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p977 .nil)))) (by decide +kernel)
private theorem p4255879 : Nat.Prime 4255879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (64483, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p64483 .nil)))) (by decide +kernel)
private theorem p6886012223 : Nat.Prime 6886012223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (809, 1), (4255879, 1)]) (.cons p2 (.cons p809 (.cons p4255879 .nil))) (by decide +kernel)
private theorem p284311 : Nat.Prime 284311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 7), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6886012421 : Nat.Prime 6886012421 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (173, 1), (284311, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p173 (.cons p284311 .nil))))) (by decide +kernel)
private theorem row20744 : Covered 20744 20745 :=
  one (certified_pair (j:=20744) (d:=99) p6886012223 p6886012421 (by decide +kernel))
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p47533 : Nat.Prime 47533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p233 .nil)))) (by decide +kernel)
private theorem p6886676107 : Nat.Prime 6886676107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (2683, 1), (47533, 1)]) (.cons p2 (.cons p3 (.cons p2683 (.cons p47533 .nil)))) (by decide +kernel)
private theorem p474289 : Nat.Prime 474289 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (41, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p241 .nil)))) (by decide +kernel)
private theorem p6886676281 : Nat.Prime 6886676281 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (11, 2), (474289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p474289 .nil))))) (by decide +kernel)
private theorem row20745 : Covered 20745 20746 :=
  one (certified_pair (j:=20745) (d:=87) p6886676107 p6886676281 (by decide +kernel))
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p22361489 : Nat.Prime 22361489 :=
  certified_prime (a:=3) (f:=[(2, 4), (859, 1), (1627, 1)]) (.cons p2 (.cons p859 (.cons p1627 .nil))) (by decide +kernel)
private theorem p6887338613 : Nat.Prime 6887338613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (22361489, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p22361489 .nil)))) (by decide +kernel)
private theorem p6887341583 : Nat.Prime 6887341583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (103, 2), (1283, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p103 (.cons p1283 .nil))))) (by decide +kernel)
private theorem row20746 : Covered 20746 20747 :=
  one (certified_pair (j:=20746) (d:=1485) p6887338613 p6887341583 (by decide +kernel))
private theorem p264923231 : Nat.Prime 264923231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (229, 1), (809, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p229 (.cons p809 .nil)))))) (by decide +kernel)
private theorem p6888004007 : Nat.Prime 6888004007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (264923231, 1)]) (.cons p2 (.cons p13 (.cons p264923231 .nil))) (by decide +kernel)
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p6888004061 : Nat.Prime 6888004061 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (73, 1), (101, 1), (6673, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 (.cons p101 (.cons p6673 .nil)))))) (by decide +kernel)
private theorem row20747 : Covered 20747 20748 :=
  one (certified_pair (j:=20747) (d:=27) p6888004007 p6888004061 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p29131 : Nat.Prime 29131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p971 .nil)))) (by decide +kernel)
private theorem p3437459 : Nat.Prime 3437459 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (29131, 1)]) (.cons p2 (.cons p59 (.cons p29131 .nil))) (by decide +kernel)
private theorem p6888667837 : Nat.Prime 6888667837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (167, 1), (3437459, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p3437459 .nil)))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p512321 : Nat.Prime 512321 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (1601, 1)]) (.cons p2 (.cons p5 (.cons p1601 .nil))) (by decide +kernel)
private theorem p6888668167 : Nat.Prime 6888668167 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 4), (83, 1), (512321, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p512321 .nil)))) (by decide +kernel)
private theorem row20748 : Covered 20748 20749 :=
  one (certified_pair (j:=20748) (d:=165) p6888667837 p6888668167 (by decide +kernel))
private theorem p20753 : Nat.Prime 20753 :=
  certified_prime (a:=3) (f:=[(2, 4), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p41507 : Nat.Prime 41507 :=
  certified_prime (a:=2) (f:=[(2, 1), (20753, 1)]) (.cons p2 (.cons p20753 .nil)) (by decide +kernel)
private theorem p6889331861 : Nat.Prime 6889331861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (193, 1), (41507, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p193 (.cons p41507 .nil))))) (by decide +kernel)
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1209079 : Nat.Prime 1209079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (5167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5167 .nil)))) (by decide +kernel)
private theorem p6889332143 : Nat.Prime 6889332143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (37, 1), (1209079, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p37 (.cons p1209079 .nil))))) (by decide +kernel)
private theorem row20749 : Covered 20749 20750 :=
  one (certified_pair (j:=20749) (d:=141) p6889331861 p6889332143 (by decide +kernel))
private theorem p1250453 : Nat.Prime 1250453 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (37, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 (.cons p71 .nil))))) (by decide +kernel)
private theorem p6889996031 : Nat.Prime 6889996031 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (29, 1), (1250453, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p1250453 .nil))))) (by decide +kernel)
private theorem p6889996037 : Nat.Prime 6889996037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 6), (11, 4)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem row20750 : Covered 20750 20751 :=
  one (certified_pair (j:=20750) (d:=3) p6889996031 p6889996037 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p13883 : Nat.Prime 13883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p631 .nil))) (by decide +kernel)
private theorem p83299 : Nat.Prime 83299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13883, 1)]) (.cons p2 (.cons p3 (.cons p13883 .nil))) (by decide +kernel)
private theorem p6890659879 : Nat.Prime 6890659879 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (811, 1), (83299, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p811 (.cons p83299 .nil))))) (by decide +kernel)
private theorem p40829 : Nat.Prime 40829 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (173, 1)]) (.cons p2 (.cons p59 (.cons p173 .nil))) (by decide +kernel)
private theorem p326633 : Nat.Prime 326633 :=
  certified_prime (a:=3) (f:=[(2, 3), (40829, 1)]) (.cons p2 (.cons p40829 .nil)) (by decide +kernel)
private theorem p653267 : Nat.Prime 653267 :=
  certified_prime (a:=2) (f:=[(2, 1), (326633, 1)]) (.cons p2 (.cons p326633 .nil)) (by decide +kernel)
private theorem p6890660317 : Nat.Prime 6890660317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (293, 1), (653267, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p653267 .nil)))) (by decide +kernel)
private theorem row20751 : Covered 20751 20752 :=
  one (certified_pair (j:=20751) (d:=219) p6890659879 p6890660317 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p36277 : Nat.Prime 36277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3023, 1)]) (.cons p2 (.cons p3 (.cons p3023 .nil))) (by decide +kernel)
private theorem p47491 : Nat.Prime 47491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p6891324029 : Nat.Prime 6891324029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (36277, 1), (47491, 1)]) (.cons p2 (.cons p36277 (.cons p47491 .nil))) (by decide +kernel)
private theorem p2266883 : Nat.Prime 2266883 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (61, 1), (1093, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p181350641 : Nat.Prime 181350641 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (2266883, 1)]) (.cons p2 (.cons p5 (.cons p2266883 .nil))) (by decide +kernel)
private theorem p6891324359 : Nat.Prime 6891324359 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (19, 1), (181350641, 1)]) (.cons p2 (.cons p19 (.cons p181350641 .nil))) (by decide +kernel)
private theorem row20752 : Covered 20752 20753 :=
  one (certified_pair (j:=20752) (d:=165) p6891324029 p6891324359 (by decide +kernel))
private theorem p33469 : Nat.Prime 33469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2789, 1)]) (.cons p2 (.cons p3 (.cons p2789 .nil))) (by decide +kernel)
private theorem p133877 : Nat.Prime 133877 :=
  certified_prime (a:=2) (f:=[(2, 2), (33469, 1)]) (.cons p2 (.cons p33469 .nil)) (by decide +kernel)
private theorem p53015293 : Nat.Prime 53015293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (133877, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p133877 .nil)))) (by decide +kernel)
private theorem p6891988091 : Nat.Prime 6891988091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (53015293, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53015293 .nil)))) (by decide +kernel)
private theorem p21977 : Nat.Prime 21977 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (67, 1)]) (.cons p2 (.cons p41 (.cons p67 .nil))) (by decide +kernel)
private theorem p7691951 : Nat.Prime 7691951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7, 1), (21977, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p21977 .nil)))) (by decide +kernel)
private theorem p15383903 : Nat.Prime 15383903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7691951, 1)]) (.cons p2 (.cons p7691951 .nil)) (by decide +kernel)
private theorem p861498569 : Nat.Prime 861498569 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (15383903, 1)]) (.cons p2 (.cons p7 (.cons p15383903 .nil))) (by decide +kernel)
private theorem p6891988553 : Nat.Prime 6891988553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (861498569, 1)]) (.cons p2 (.cons p861498569 .nil)) (by decide +kernel)
private theorem row20753 : Covered 20753 20754 :=
  one (certified_pair (j:=20753) (d:=231) p6891988091 p6891988553 (by decide +kernel))
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p6892652467 : Nat.Prime 6892652467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (751, 1), (3167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p751 (.cons p3167 .nil)))))) (by decide +kernel)
private theorem p69337 : Nat.Prime 69337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p6892652497 : Nat.Prime 6892652497 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (19, 1), (109, 1), (69337, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p109 (.cons p69337 .nil))))) (by decide +kernel)
private theorem row20754 : Covered 20754 20755 :=
  one (certified_pair (j:=20754) (d:=15) p6892652467 p6892652497 (by decide +kernel))
private theorem p6803 : Nat.Prime 6803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p19 (.cons p179 .nil))) (by decide +kernel)
private theorem p23029 : Nat.Prime 23029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p101 .nil)))) (by decide +kernel)
private theorem p6893316629 : Nat.Prime 6893316629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (6803, 1), (23029, 1)]) (.cons p2 (.cons p11 (.cons p6803 (.cons p23029 .nil)))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p15183517 : Nat.Prime 15183517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (263, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p263 (.cons p283 .nil))))) (by decide +kernel)
private theorem p6893316719 : Nat.Prime 6893316719 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (227, 1), (15183517, 1)]) (.cons p2 (.cons p227 (.cons p15183517 .nil))) (by decide +kernel)
private theorem row20755 : Covered 20755 20756 :=
  one (certified_pair (j:=20755) (d:=45) p6893316629 p6893316719 (by decide +kernel))
private theorem p905197 : Nat.Prime 905197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (241, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p313 .nil)))) (by decide +kernel)
private theorem p14483153 : Nat.Prime 14483153 :=
  certified_prime (a:=3) (f:=[(2, 4), (905197, 1)]) (.cons p2 (.cons p905197 .nil)) (by decide +kernel)
private theorem p6893980829 : Nat.Prime 6893980829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (14483153, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p14483153 .nil)))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p7798621 : Nat.Prime 7798621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (59, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p2203 .nil))))) (by decide +kernel)
private theorem p3446990483 : Nat.Prime 3446990483 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (7798621, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p7798621 .nil)))) (by decide +kernel)
private theorem p6893980967 : Nat.Prime 6893980967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3446990483, 1)]) (.cons p2 (.cons p3446990483 .nil)) (by decide +kernel)
private theorem row20756 : Covered 20756 20757 :=
  one (certified_pair (j:=20756) (d:=69) p6893980829 p6893980967 (by decide +kernel))
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p45599 : Nat.Prime 45599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (3257, 1)]) (.cons p2 (.cons p7 (.cons p3257 .nil))) (by decide +kernel)
private theorem p91199 : Nat.Prime 91199 :=
  certified_prime (a:=11) (f:=[(2, 1), (45599, 1)]) (.cons p2 (.cons p45599 .nil)) (by decide +kernel)
private theorem p16415821 : Nat.Prime 16415821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (91199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p91199 .nil)))) (by decide +kernel)
private theorem p6894644821 : Nat.Prime 6894644821 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (16415821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p16415821 .nil))))) (by decide +kernel)
private theorem p2127977 : Nat.Prime 2127977 :=
  certified_prime (a:=3) (f:=[(2, 3), (461, 1), (577, 1)]) (.cons p2 (.cons p461 (.cons p577 .nil))) (by decide +kernel)
private theorem p1149107581 : Nat.Prime 1149107581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (2127977, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2127977 .nil)))) (by decide +kernel)
private theorem p6894645487 : Nat.Prime 6894645487 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1149107581, 1)]) (.cons p2 (.cons p3 (.cons p1149107581 .nil))) (by decide +kernel)
private theorem row20757 : Covered 20757 20758 :=
  one (certified_pair (j:=20757) (d:=333) p6894644821 p6894645487 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p56099 : Nat.Prime 56099 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4007, 1)]) (.cons p2 (.cons p7 (.cons p4007 .nil))) (by decide +kernel)
private theorem p112199 : Nat.Prime 112199 :=
  certified_prime (a:=19) (f:=[(2, 1), (56099, 1)]) (.cons p2 (.cons p56099 .nil)) (by decide +kernel)
private theorem p897593 : Nat.Prime 897593 :=
  certified_prime (a:=3) (f:=[(2, 3), (112199, 1)]) (.cons p2 (.cons p112199 .nil)) (by decide +kernel)
private theorem p6895309427 : Nat.Prime 6895309427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (167, 1), (897593, 1)]) (.cons p2 (.cons p23 (.cons p167 (.cons p897593 .nil)))) (by decide +kernel)
private theorem p6895309457 : Nat.Prime 6895309457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (103, 1), (163, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p103 (.cons p163 (.cons p193 .nil)))))) (by decide +kernel)
private theorem row20758 : Covered 20758 20759 :=
  one (certified_pair (j:=20758) (d:=15) p6895309427 p6895309457 (by decide +kernel))
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p11423 : Nat.Prime 11423 :=
  certified_prime (a:=5) (f:=[(2, 1), (5711, 1)]) (.cons p2 (.cons p5711 .nil)) (by decide +kernel)
private theorem p6895973717 : Nat.Prime 6895973717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (4079, 1), (11423, 1)]) (.cons p2 (.cons p37 (.cons p4079 (.cons p11423 .nil)))) (by decide +kernel)
private theorem p1969153 : Nat.Prime 1969153 :=
  certified_prime (a:=15) (f:=[(2, 10), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p6895973807 : Nat.Prime 6895973807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (103, 1), (1969153, 1)]) (.cons p2 (.cons p17 (.cons p103 (.cons p1969153 .nil)))) (by decide +kernel)
private theorem row20759 : Covered 20759 20760 :=
  one (certified_pair (j:=20759) (d:=45) p6895973717 p6895973807 (by decide +kernel))
private theorem p3731947 : Nat.Prime 3731947 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (107, 1), (5813, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p5813 .nil)))) (by decide +kernel)
private theorem p6896638057 : Nat.Prime 6896638057 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (3731947, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p3731947 .nil))))) (by decide +kernel)
private theorem p76629313 : Nat.Prime 76629313 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (173, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p769 .nil)))) (by decide +kernel)
private theorem p6896638171 : Nat.Prime 6896638171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (76629313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p76629313 .nil)))) (by decide +kernel)
private theorem row20760 : Covered 20760 20761 :=
  one (certified_pair (j:=20760) (d:=57) p6896638057 p6896638171 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p12757 : Nat.Prime 12757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p3448650839 : Nat.Prime 3448650839 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (7951, 1), (12757, 1)]) (.cons p2 (.cons p17 (.cons p7951 (.cons p12757 .nil)))) (by decide +kernel)
private theorem p6897301679 : Nat.Prime 6897301679 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3448650839, 1)]) (.cons p2 (.cons p3448650839 .nil)) (by decide +kernel)
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p177949 : Nat.Prime 177949 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (4943, 1)]) (.cons p2 (.cons p3 (.cons p4943 .nil))) (by decide +kernel)
private theorem p90753991 : Nat.Prime 90753991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (177949, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p177949 .nil))))) (by decide +kernel)
private theorem p6897303317 : Nat.Prime 6897303317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (90753991, 1)]) (.cons p2 (.cons p19 (.cons p90753991 .nil))) (by decide +kernel)
private theorem row20761 : Covered 20761 20762 :=
  one (certified_pair (j:=20761) (d:=819) p6897301679 p6897303317 (by decide +kernel))
private theorem p1149661 : Nat.Prime 1149661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (2129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2129 .nil)))) (by decide +kernel)
private theorem p34489831 : Nat.Prime 34489831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (1149661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1149661 .nil)))) (by decide +kernel)
private theorem p344898311 : Nat.Prime 344898311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (34489831, 1)]) (.cons p2 (.cons p5 (.cons p34489831 .nil))) (by decide +kernel)
private theorem p6897966221 : Nat.Prime 6897966221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (344898311, 1)]) (.cons p2 (.cons p5 (.cons p344898311 .nil))) (by decide +kernel)
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p38752627 : Nat.Prime 38752627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1), (14321, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p14321 .nil))))) (by decide +kernel)
private theorem p6897967607 : Nat.Prime 6897967607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (89, 1), (38752627, 1)]) (.cons p2 (.cons p89 (.cons p38752627 .nil))) (by decide +kernel)
private theorem row20762 : Covered 20762 20763 :=
  one (certified_pair (j:=20762) (d:=693) p6897966221 p6897967607 (by decide +kernel))
private theorem p365471 : Nat.Prime 365471 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p227 .nil))))) (by decide +kernel)
private theorem p9502247 : Nat.Prime 9502247 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (365471, 1)]) (.cons p2 (.cons p13 (.cons p365471 .nil))) (by decide +kernel)
private theorem p6898631323 : Nat.Prime 6898631323 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (9502247, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9502247 .nil)))) (by decide +kernel)
private theorem p52501 : Nat.Prime 52501 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6898631401 : Nat.Prime 6898631401 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 3), (3, 2), (5, 2), (73, 1), (52501, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p52501 .nil))))) (by decide +kernel)
private theorem row20763 : Covered 20763 20764 :=
  one (certified_pair (j:=20763) (d:=39) p6898631323 p6898631401 (by decide +kernel))
private theorem p12239 : Nat.Prime 12239 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (211, 1)]) (.cons p2 (.cons p29 (.cons p211 .nil))) (by decide +kernel)
private theorem p281857 : Nat.Prime 281857 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p6899295647 : Nat.Prime 6899295647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (12239, 1), (281857, 1)]) (.cons p2 (.cons p12239 (.cons p281857 .nil))) (by decide +kernel)
private theorem p18679 : Nat.Prime 18679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p336223 : Nat.Prime 336223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (18679, 1)]) (.cons p2 (.cons p3 (.cons p18679 .nil))) (by decide +kernel)
private theorem p90780211 : Nat.Prime 90780211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (336223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p336223 .nil)))) (by decide +kernel)
private theorem p6899296037 : Nat.Prime 6899296037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (90780211, 1)]) (.cons p2 (.cons p19 (.cons p90780211 .nil))) (by decide +kernel)
private theorem row20764 : Covered 20764 20765 :=
  one (certified_pair (j:=20764) (d:=195) p6899295647 p6899296037 (by decide +kernel))
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p59107 : Nat.Prime 59107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9851, 1)]) (.cons p2 (.cons p3 (.cons p9851 .nil))) (by decide +kernel)
private theorem p236429 : Nat.Prime 236429 :=
  certified_prime (a:=2) (f:=[(2, 2), (59107, 1)]) (.cons p2 (.cons p59107 .nil)) (by decide +kernel)
private theorem p472859 : Nat.Prime 472859 :=
  certified_prime (a:=2) (f:=[(2, 1), (236429, 1)]) (.cons p2 (.cons p236429 .nil)) (by decide +kernel)
private theorem p5674309 : Nat.Prime 5674309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (472859, 1)]) (.cons p2 (.cons p3 (.cons p472859 .nil))) (by decide +kernel)
private theorem p22697237 : Nat.Prime 22697237 :=
  certified_prime (a:=2) (f:=[(2, 2), (5674309, 1)]) (.cons p2 (.cons p5674309 .nil)) (by decide +kernel)
private theorem p181577897 : Nat.Prime 181577897 :=
  certified_prime (a:=3) (f:=[(2, 3), (22697237, 1)]) (.cons p2 (.cons p22697237 .nil)) (by decide +kernel)
private theorem p6899960087 : Nat.Prime 6899960087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (181577897, 1)]) (.cons p2 (.cons p19 (.cons p181577897 .nil))) (by decide +kernel)
private theorem p175393 : Nat.Prime 175393 :=
  certified_prime (a:=15) (f:=[(2, 5), (3, 3), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p6899960621 : Nat.Prime 6899960621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (281, 1), (175393, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p281 (.cons p175393 .nil))))) (by decide +kernel)
private theorem row20765 : Covered 20765 20766 :=
  one (certified_pair (j:=20765) (d:=267) p6899960087 p6899960621 (by decide +kernel))
private theorem p31947337 : Nat.Prime 31947337 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (577, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p577 (.cons p769 .nil)))) (by decide +kernel)
private theorem p6900624793 : Nat.Prime 6900624793 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (31947337, 1)]) (.cons p2 (.cons p3 (.cons p31947337 .nil))) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p50004529 : Nat.Prime 50004529 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (43, 1), (3461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p3461 .nil))))) (by decide +kernel)
private theorem p6900625003 : Nat.Prime 6900625003 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (50004529, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p50004529 .nil)))) (by decide +kernel)
private theorem row20766 : Covered 20766 20767 :=
  one (certified_pair (j:=20766) (d:=105) p6900624793 p6900625003 (by decide +kernel))
private theorem p6901288967 : Nat.Prime 6901288967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 2), (13, 1), (23, 1), (127, 1), (751, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23 (.cons p127 (.cons p751 .nil)))))) (by decide +kernel)
private theorem p13271711 : Nat.Prime 13271711 :=
  certified_prime (a:=26) (f:=[(2, 1), (5, 1), (397, 1), (3343, 1)]) (.cons p2 (.cons p5 (.cons p397 (.cons p3343 .nil)))) (by decide +kernel)
private theorem p26543423 : Nat.Prime 26543423 :=
  certified_prime (a:=5) (f:=[(2, 1), (13271711, 1)]) (.cons p2 (.cons p13271711 .nil)) (by decide +kernel)
private theorem p6901289981 : Nat.Prime 6901289981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (26543423, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p26543423 .nil)))) (by decide +kernel)
private theorem row20767 : Covered 20767 20768 :=
  one (certified_pair (j:=20767) (d:=507) p6901288967 p6901289981 (by decide +kernel))
private theorem p254647 : Nat.Prime 254647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p47 .nil))))) (by decide +kernel)
private theorem p7130117 : Nat.Prime 7130117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (254647, 1)]) (.cons p2 (.cons p7 (.cons p254647 .nil))) (by decide +kernel)
private theorem p6901953257 : Nat.Prime 6901953257 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (11, 2), (7130117, 1)]) (.cons p2 (.cons p11 (.cons p7130117 .nil))) (by decide +kernel)
private theorem p466853 : Nat.Prime 466853 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (919, 1)]) (.cons p2 (.cons p127 (.cons p919 .nil))) (by decide +kernel)
private theorem p44817889 : Nat.Prime 44817889 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (466853, 1)]) (.cons p2 (.cons p3 (.cons p466853 .nil))) (by decide +kernel)
private theorem p6901954907 : Nat.Prime 6901954907 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (44817889, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p44817889 .nil)))) (by decide +kernel)
private theorem row20768 : Covered 20768 20769 :=
  one (certified_pair (j:=20768) (d:=825) p6901953257 p6901954907 (by decide +kernel))
private theorem p6902617861 : Nat.Prime 6902617861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (643, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p643 (.cons p2593 .nil)))))) (by decide +kernel)
private theorem p1828993 : Nat.Prime 1828993 :=
  certified_prime (a:=15) (f:=[(2, 7), (3, 1), (11, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p433 .nil)))) (by decide +kernel)
private theorem p6902619583 : Nat.Prime 6902619583 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (37, 1), (1828993, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p1828993 .nil))))) (by decide +kernel)
private theorem row20769 : Covered 20769 20770 :=
  one (certified_pair (j:=20769) (d:=861) p6902617861 p6902619583 (by decide +kernel))
private theorem p2857319 : Nat.Prime 2857319 :=
  certified_prime (a:=11) (f:=[(2, 1), (47, 1), (113, 1), (269, 1)]) (.cons p2 (.cons p47 (.cons p113 (.cons p269 .nil)))) (by decide +kernel)
private theorem p3451641353 : Nat.Prime 3451641353 :=
  certified_prime (a:=3) (f:=[(2, 3), (151, 1), (2857319, 1)]) (.cons p2 (.cons p151 (.cons p2857319 .nil))) (by decide +kernel)
private theorem p6903282707 : Nat.Prime 6903282707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3451641353, 1)]) (.cons p2 (.cons p3451641353 .nil)) (by decide +kernel)
private theorem p1120663 : Nat.Prime 1120663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (20753, 1)]) (.cons p2 (.cons p3 (.cons p20753 .nil))) (by decide +kernel)
private theorem p6903284081 : Nat.Prime 6903284081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (11, 1), (1120663, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1120663 .nil))))) (by decide +kernel)
private theorem row20770 : Covered 20770 20771 :=
  one (certified_pair (j:=20770) (d:=687) p6903282707 p6903284081 (by decide +kernel))
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p42989 : Nat.Prime 42989 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (977, 1)]) (.cons p2 (.cons p11 (.cons p977 .nil))) (by decide +kernel)
private theorem p6903947423 : Nat.Prime 6903947423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (1361, 1), (42989, 1)]) (.cons p2 (.cons p59 (.cons p1361 (.cons p42989 .nil)))) (by decide +kernel)
private theorem p6257 : Nat.Prime 6257 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (23, 1)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p6903948773 : Nat.Prime 6903948773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (157, 1), (251, 1), (6257, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p251 (.cons p6257 .nil))))) (by decide +kernel)
private theorem row20771 : Covered 20771 20772 :=
  one (certified_pair (j:=20771) (d:=675) p6903947423 p6903948773 (by decide +kernel))
private theorem p14071 : Nat.Prime 14071 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 .nil))))) (by decide +kernel)
private theorem p6904611559 : Nat.Prime 6904611559 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (13, 1), (233, 1), (14071, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p233 (.cons p14071 .nil))))) (by decide +kernel)
private theorem p78809 : Nat.Prime 78809 :=
  certified_prime (a:=3) (f:=[(2, 3), (9851, 1)]) (.cons p2 (.cons p9851 .nil)) (by decide +kernel)
private theorem p6904614109 : Nat.Prime 6904614109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (149, 1), (78809, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p78809 .nil))))) (by decide +kernel)
private theorem row20772 : Covered 20772 20773 :=
  one (certified_pair (j:=20772) (d:=1275) p6904611559 p6904614109 (by decide +kernel))
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p93314549 : Nat.Prime 93314549 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (503, 1), (2441, 1)]) (.cons p2 (.cons p19 (.cons p503 (.cons p2441 .nil)))) (by decide +kernel)
private theorem p6905276627 : Nat.Prime 6905276627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (93314549, 1)]) (.cons p2 (.cons p37 (.cons p93314549 .nil))) (by decide +kernel)
private theorem p80279 : Nat.Prime 80279 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p89 .nil)))) (by decide +kernel)
private theorem p61654273 : Nat.Prime 61654273 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (80279, 1)]) (.cons p2 (.cons p3 (.cons p80279 .nil))) (by decide +kernel)
private theorem p6905278577 : Nat.Prime 6905278577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (61654273, 1)]) (.cons p2 (.cons p7 (.cons p61654273 .nil))) (by decide +kernel)
private theorem row20773 : Covered 20773 20774 :=
  one (certified_pair (j:=20773) (d:=975) p6905276627 p6905278577 (by decide +kernel))
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p462307 : Nat.Prime 462307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (5927, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5927 .nil)))) (by decide +kernel)
private theorem p6905941967 : Nat.Prime 6905941967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (97, 1), (462307, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p97 (.cons p462307 .nil))))) (by decide +kernel)
private theorem p230567 : Nat.Prime 230567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (43, 1), (383, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p383 .nil)))) (by decide +kernel)
private theorem p132806593 : Nat.Prime 132806593 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (230567, 1)]) (.cons p2 (.cons p3 (.cons p230567 .nil))) (by decide +kernel)
private theorem p6905942837 : Nat.Prime 6905942837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (132806593, 1)]) (.cons p2 (.cons p13 (.cons p132806593 .nil))) (by decide +kernel)
private theorem row20774 : Covered 20774 20775 :=
  one (certified_pair (j:=20774) (d:=435) p6905941967 p6905942837 (by decide +kernel))
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p6906607219 : Nat.Prime 6906607219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (71, 1), (127, 1), (6079, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p127 (.cons p6079 .nil)))))) (by decide +kernel)
private theorem p234727 : Nat.Prime 234727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p71 .nil))))) (by decide +kernel)
private theorem p6906607249 : Nat.Prime 6906607249 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (613, 1), (234727, 1)]) (.cons p2 (.cons p3 (.cons p613 (.cons p234727 .nil)))) (by decide +kernel)
private theorem row20775 : Covered 20775 20776 :=
  one (certified_pair (j:=20775) (d:=15) p6906607219 p6906607249 (by decide +kernel))
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7927 : Nat.Prime 7927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p6167207 : Nat.Prime 6167207 :=
  certified_prime (a:=5) (f:=[(2, 1), (389, 1), (7927, 1)]) (.cons p2 (.cons p389 (.cons p7927 .nil))) (by decide +kernel)
private theorem p123344141 : Nat.Prime 123344141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6167207, 1)]) (.cons p2 (.cons p5 (.cons p6167207 .nil))) (by decide +kernel)
private theorem p6907271897 : Nat.Prime 6907271897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (123344141, 1)]) (.cons p2 (.cons p7 (.cons p123344141 .nil))) (by decide +kernel)
private theorem p21058757 : Nat.Prime 21058757 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (379, 1), (479, 1)]) (.cons p2 (.cons p29 (.cons p379 (.cons p479 .nil)))) (by decide +kernel)
private theorem p3453636149 : Nat.Prime 3453636149 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (21058757, 1)]) (.cons p2 (.cons p41 (.cons p21058757 .nil))) (by decide +kernel)
private theorem p6907272299 : Nat.Prime 6907272299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3453636149, 1)]) (.cons p2 (.cons p3453636149 .nil)) (by decide +kernel)
private theorem row20776 : Covered 20776 20777 :=
  one (certified_pair (j:=20776) (d:=201) p6907271897 p6907272299 (by decide +kernel))
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p6907936487 : Nat.Prime 6907936487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (79, 1), (887, 1), (4481, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p887 (.cons p4481 .nil))))) (by decide +kernel)
private theorem p110527 : Nat.Prime 110527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 2), (109, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109 .nil)))) (by decide +kernel)
private theorem p6907937501 : Nat.Prime 6907937501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 6), (110527, 1)]) (.cons p2 (.cons p5 (.cons p110527 .nil))) (by decide +kernel)
private theorem row20777 : Covered 20777 20778 :=
  one (certified_pair (j:=20777) (d:=507) p6907936487 p6907937501 (by decide +kernel))
private theorem p7607 : Nat.Prime 7607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3803, 1)]) (.cons p2 (.cons p3803 .nil)) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10091 : Nat.Prime 10091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p1009 .nil))) (by decide +kernel)
private theorem p6908601331 : Nat.Prime 6908601331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7607, 1), (10091, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7607 (.cons p10091 .nil))))) (by decide +kernel)
private theorem p13921 : Nat.Prime 13921 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p6908602513 : Nat.Prime 6908602513 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 2), (211, 1), (13921, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 (.cons p13921 .nil))))) (by decide +kernel)
private theorem row20778 : Covered 20778 20779 :=
  one (certified_pair (j:=20778) (d:=591) p6908601331 p6908602513 (by decide +kernel))
private theorem p36364561 : Nat.Prime 36364561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (277, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 (.cons p547 .nil))))) (by decide +kernel)
private theorem p6909266591 : Nat.Prime 6909266591 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (36364561, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p36364561 .nil)))) (by decide +kernel)
private theorem p1727316793 : Nat.Prime 1727316793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (29, 1), (313, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p313 (.cons p881 .nil))))) (by decide +kernel)
private theorem p6909267173 : Nat.Prime 6909267173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1727316793, 1)]) (.cons p2 (.cons p1727316793 .nil)) (by decide +kernel)
private theorem row20779 : Covered 20779 20780 :=
  one (certified_pair (j:=20779) (d:=291) p6909266591 p6909267173 (by decide +kernel))
private theorem p10139 : Nat.Prime 10139 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (137, 1)]) (.cons p2 (.cons p37 (.cons p137 .nil))) (by decide +kernel)
private theorem p49356653 : Nat.Prime 49356653 :=
  certified_prime (a:=2) (f:=[(2, 2), (1217, 1), (10139, 1)]) (.cons p2 (.cons p1217 (.cons p10139 .nil))) (by decide +kernel)
private theorem p6909931421 : Nat.Prime 6909931421 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (49356653, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p49356653 .nil)))) (by decide +kernel)
private theorem p1109851 : Nat.Prime 1109851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p151 .nil))))) (by decide +kernel)
private theorem p6909932327 : Nat.Prime 6909932327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (283, 1), (1109851, 1)]) (.cons p2 (.cons p11 (.cons p283 (.cons p1109851 .nil)))) (by decide +kernel)
private theorem row20780 : Covered 20780 20781 :=
  one (certified_pair (j:=20780) (d:=453) p6909931421 p6909932327 (by decide +kernel))
private theorem p10781 : Nat.Prime 10781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p21563 : Nat.Prime 21563 :=
  certified_prime (a:=2) (f:=[(2, 1), (10781, 1)]) (.cons p2 (.cons p10781 .nil)) (by decide +kernel)
private theorem p6910596493 : Nat.Prime 6910596493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (1571, 1), (21563, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1571 (.cons p21563 .nil))))) (by decide +kernel)
private theorem p9677 : Nat.Prime 9677 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (59, 1)]) (.cons p2 (.cons p41 (.cons p59 .nil))) (by decide +kernel)
private theorem p6910597303 : Nat.Prime 6910597303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 3), (347, 1), (9677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p347 (.cons p9677 .nil))))) (by decide +kernel)
private theorem row20781 : Covered 20781 20782 :=
  one (certified_pair (j:=20781) (d:=405) p6910596493 p6910597303 (by decide +kernel))
private theorem p15426923 : Nat.Prime 15426923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (53, 1), (1223, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p53 (.cons p1223 .nil))))) (by decide +kernel)
private theorem p3455630753 : Nat.Prime 3455630753 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (15426923, 1)]) (.cons p2 (.cons p7 (.cons p15426923 .nil))) (by decide +kernel)
private theorem p6911261507 : Nat.Prime 6911261507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3455630753, 1)]) (.cons p2 (.cons p3455630753 .nil)) (by decide +kernel)
private theorem p617077 : Nat.Prime 617077 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (61, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p281 .nil)))) (by decide +kernel)
private theorem p6911262401 : Nat.Prime 6911262401 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 6), (5, 2), (7, 1), (617077, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p617077 .nil)))) (by decide +kernel)
private theorem row20782 : Covered 20782 20783 :=
  one (certified_pair (j:=20782) (d:=447) p6911261507 p6911262401 (by decide +kernel))
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p6911926823 : Nat.Prime 6911926823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (71, 2), (113, 1), (6067, 1)]) (.cons p2 (.cons p71 (.cons p113 (.cons p6067 .nil)))) (by decide +kernel)
private theorem p7052987 : Nat.Prime 7052987 :=
  certified_prime (a:=2) (f:=[(2, 1), (677, 1), (5209, 1)]) (.cons p2 (.cons p677 (.cons p5209 .nil))) (by decide +kernel)
private theorem p6911927261 : Nat.Prime 6911927261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (7052987, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7052987 .nil)))) (by decide +kernel)
private theorem row20783 : Covered 20783 20784 :=
  one (certified_pair (j:=20783) (d:=219) p6911926823 p6911927261 (by decide +kernel))
private theorem p51307 : Nat.Prime 51307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p503 .nil)))) (by decide +kernel)
private theorem p6912592111 : Nat.Prime 6912592111 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (499, 1), (51307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p499 (.cons p51307 .nil))))) (by decide +kernel)
private theorem p7639 : Nat.Prime 7639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6912592213 : Nat.Prime 6912592213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (1033, 1), (7639, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1033 (.cons p7639 .nil))))) (by decide +kernel)
private theorem row20784 : Covered 20784 20785 :=
  one (certified_pair (j:=20784) (d:=51) p6912592111 p6912592213 (by decide +kernel))
private theorem p6913257161 : Nat.Prime 6913257161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (107, 1), (151, 1), (563, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p107 (.cons p151 (.cons p563 .nil)))))) (by decide +kernel)
private theorem p2767517 : Nat.Prime 2767517 :=
  certified_prime (a:=2) (f:=[(2, 2), (683, 1), (1013, 1)]) (.cons p2 (.cons p683 (.cons p1013 .nil))) (by decide +kernel)
private theorem p6913257467 : Nat.Prime 6913257467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1249, 1), (2767517, 1)]) (.cons p2 (.cons p1249 (.cons p2767517 .nil))) (by decide +kernel)
private theorem row20785 : Covered 20785 20786 :=
  one (certified_pair (j:=20785) (d:=153) p6913257161 p6913257467 (by decide +kernel))
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p864240287 : Nat.Prime 864240287 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (13, 1), (751, 1), (6323, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p751 (.cons p6323 .nil))))) (by decide +kernel)
private theorem p6913922297 : Nat.Prime 6913922297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (864240287, 1)]) (.cons p2 (.cons p864240287 .nil)) (by decide +kernel)
private theorem p7757 : Nat.Prime 7757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p277 .nil))) (by decide +kernel)
private theorem p445657 : Nat.Prime 445657 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (31, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p599 .nil)))) (by decide +kernel)
private theorem p6913922699 : Nat.Prime 6913922699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7757, 1), (445657, 1)]) (.cons p2 (.cons p7757 (.cons p445657 .nil))) (by decide +kernel)
private theorem row20786 : Covered 20786 20787 :=
  one (certified_pair (j:=20786) (d:=201) p6913922297 p6913922699 (by decide +kernel))
private theorem p18433 : Nat.Prime 18433 :=
  certified_prime (a:=5) (f:=[(2, 11), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p6914586961 : Nat.Prime 6914586961 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 4), (3, 2), (5, 1), (521, 1), (18433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p521 (.cons p18433 .nil))))) (by decide +kernel)
private theorem p454967 : Nat.Prime 454967 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (2087, 1)]) (.cons p2 (.cons p109 (.cons p2087 .nil))) (by decide +kernel)
private theorem p6914588467 : Nat.Prime 6914588467 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (149, 1), (454967, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p149 (.cons p454967 .nil))))) (by decide +kernel)
private theorem row20787 : Covered 20787 20788 :=
  one (certified_pair (j:=20787) (d:=753) p6914586961 p6914588467 (by decide +kernel))
private theorem p48353 : Nat.Prime 48353 :=
  certified_prime (a:=3) (f:=[(2, 5), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p58603837 : Nat.Prime 58603837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1), (48353, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p48353 .nil)))) (by decide +kernel)
private theorem p6915252767 : Nat.Prime 6915252767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (58603837, 1)]) (.cons p2 (.cons p59 (.cons p58603837 .nil))) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p20789 : Nat.Prime 20789 :=
  certified_prime (a:=2) (f:=[(2, 2), (5197, 1)]) (.cons p2 (.cons p5197 .nil)) (by decide +kernel)
private theorem p41162221 : Nat.Prime 41162221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (20789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p20789 .nil))))) (by decide +kernel)
private theorem p246973327 : Nat.Prime 246973327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41162221, 1)]) (.cons p2 (.cons p3 (.cons p41162221 .nil))) (by decide +kernel)
private theorem p6915253157 : Nat.Prime 6915253157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (246973327, 1)]) (.cons p2 (.cons p7 (.cons p246973327 .nil))) (by decide +kernel)
private theorem row20788 : Covered 20788 20789 :=
  one (certified_pair (j:=20788) (d:=195) p6915252767 p6915253157 (by decide +kernel))
private theorem p8273 : Nat.Prime 8273 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p16547 : Nat.Prime 16547 :=
  certified_prime (a:=2) (f:=[(2, 1), (8273, 1)]) (.cons p2 (.cons p8273 .nil)) (by decide +kernel)
private theorem p6915917933 : Nat.Prime 6915917933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (23, 1), (59, 1), (16547, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p59 (.cons p16547 .nil)))))) (by decide +kernel)
private theorem p53591 : Nat.Prime 53591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p233 .nil)))) (by decide +kernel)
private theorem p6915918551 : Nat.Prime 6915918551 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (29, 1), (89, 1), (53591, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p89 (.cons p53591 .nil))))) (by decide +kernel)
private theorem row20789 : Covered 20789 20790 :=
  one (certified_pair (j:=20789) (d:=309) p6915917933 p6915918551 (by decide +kernel))
private theorem p19661 : Nat.Prime 19661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (983, 1)]) (.cons p2 (.cons p5 (.cons p983 .nil))) (by decide +kernel)
private theorem p13723379 : Nat.Prime 13723379 :=
  certified_prime (a:=2) (f:=[(2, 1), (349, 1), (19661, 1)]) (.cons p2 (.cons p349 (.cons p19661 .nil))) (by decide +kernel)
private theorem p6916583017 : Nat.Prime 6916583017 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (7, 1), (13723379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13723379 .nil)))) (by decide +kernel)
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p6916584091 : Nat.Prime 6916584091 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (3371, 1), (5261, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p3371 (.cons p5261 .nil)))))) (by decide +kernel)
private theorem row20790 : Covered 20790 20791 :=
  one (certified_pair (j:=20790) (d:=537) p6916583017 p6916584091 (by decide +kernel))
private theorem p432328051 : Nat.Prime 432328051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (7, 1), (11, 1), (4159, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p4159 .nil)))))) (by decide +kernel)
private theorem p6917248817 : Nat.Prime 6917248817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (432328051, 1)]) (.cons p2 (.cons p432328051 .nil)) (by decide +kernel)
private theorem p35671 : Nat.Prime 35671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p24239 : Nat.Prime 24239 :=
  certified_prime (a:=13) (f:=[(2, 1), (12119, 1)]) (.cons p2 (.cons p12119 .nil)) (by decide +kernel)
private theorem p48479 : Nat.Prime 48479 :=
  certified_prime (a:=7) (f:=[(2, 1), (24239, 1)]) (.cons p2 (.cons p24239 .nil)) (by decide +kernel)
private theorem p96959 : Nat.Prime 96959 :=
  certified_prime (a:=7) (f:=[(2, 1), (48479, 1)]) (.cons p2 (.cons p48479 .nil)) (by decide +kernel)
private theorem p6917248979 : Nat.Prime 6917248979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (35671, 1), (96959, 1)]) (.cons p2 (.cons p35671 (.cons p96959 .nil))) (by decide +kernel)
private theorem row20791 : Covered 20791 20792 :=
  one (certified_pair (j:=20791) (d:=81) p6917248817 p6917248979 (by decide +kernel))
private theorem p6917914229 : Nat.Prime 6917914229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (107, 1), (1033, 1), (15647, 1)]) (.cons p2 (.cons p107 (.cons p1033 (.cons p15647 .nil)))) (by decide +kernel)
private theorem p359111 : Nat.Prime 359111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (35911, 1)]) (.cons p2 (.cons p5 (.cons p35911 .nil))) (by decide +kernel)
private theorem p494136737 : Nat.Prime 494136737 :=
  certified_prime (a:=3) (f:=[(2, 5), (43, 1), (359111, 1)]) (.cons p2 (.cons p43 (.cons p359111 .nil))) (by decide +kernel)
private theorem p6917914319 : Nat.Prime 6917914319 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (494136737, 1)]) (.cons p2 (.cons p7 (.cons p494136737 .nil))) (by decide +kernel)
private theorem row20792 : Covered 20792 20793 :=
  one (certified_pair (j:=20792) (d:=45) p6917914229 p6917914319 (by decide +kernel))
private theorem p161047 : Nat.Prime 161047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (23, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p389 .nil)))) (by decide +kernel)
private theorem p6918579121 : Nat.Prime 6918579121 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (179, 1), (161047, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 (.cons p161047 .nil))))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p195407 : Nat.Prime 195407 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (2383, 1)]) (.cons p2 (.cons p41 (.cons p2383 .nil))) (by decide +kernel)
private theorem p6918580243 : Nat.Prime 6918580243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (281, 1), (195407, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p281 (.cons p195407 .nil))))) (by decide +kernel)
private theorem row20793 : Covered 20793 20794 :=
  one (certified_pair (j:=20793) (d:=561) p6918579121 p6918580243 (by decide +kernel))
private theorem p61778971 : Nat.Prime 61778971 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (11, 2), (31, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p6919244753 : Nat.Prime 6919244753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (61778971, 1)]) (.cons p2 (.cons p7 (.cons p61778971 .nil))) (by decide +kernel)
private theorem p11657 : Nat.Prime 11657 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (47, 1)]) (.cons p2 (.cons p31 (.cons p47 .nil))) (by decide +kernel)
private theorem p59357 : Nat.Prime 59357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p71 .nil)))) (by decide +kernel)
private theorem p6919245491 : Nat.Prime 6919245491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11657, 1), (59357, 1)]) (.cons p2 (.cons p5 (.cons p11657 (.cons p59357 .nil)))) (by decide +kernel)
private theorem row20794 : Covered 20794 20795 :=
  one (certified_pair (j:=20794) (d:=369) p6919244753 p6919245491 (by decide +kernel))
private theorem p60077 : Nat.Prime 60077 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (653, 1)]) (.cons p2 (.cons p23 (.cons p653 .nil))) (by decide +kernel)
private theorem p6919909169 : Nat.Prime 6919909169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (23, 1), (313, 1), (60077, 1)]) (.cons p2 (.cons p23 (.cons p313 (.cons p60077 .nil)))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p317923 : Nat.Prime 317923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (4817, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4817 .nil)))) (by decide +kernel)
private theorem p6919912019 : Nat.Prime 6919912019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (10883, 1), (317923, 1)]) (.cons p2 (.cons p10883 (.cons p317923 .nil))) (by decide +kernel)
private theorem row20795 : Covered 20795 20796 :=
  one (certified_pair (j:=20795) (d:=1425) p6919909169 p6919912019 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p18379 : Nat.Prime 18379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p31379 : Nat.Prime 31379 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (541, 1)]) (.cons p2 (.cons p29 (.cons p541 .nil))) (by decide +kernel)
private theorem p1153429283 : Nat.Prime 1153429283 :=
  certified_prime (a:=2) (f:=[(2, 1), (18379, 1), (31379, 1)]) (.cons p2 (.cons p18379 (.cons p31379 .nil))) (by decide +kernel)
private theorem p6920575699 : Nat.Prime 6920575699 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1153429283, 1)]) (.cons p2 (.cons p3 (.cons p1153429283 .nil))) (by decide +kernel)
private theorem p72161 : Nat.Prime 72161 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p144323 : Nat.Prime 144323 :=
  certified_prime (a:=2) (f:=[(2, 1), (72161, 1)]) (.cons p2 (.cons p72161 .nil)) (by decide +kernel)
private theorem p6920576497 : Nat.Prime 6920576497 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 4), (37, 1), (144323, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p144323 .nil)))) (by decide +kernel)
private theorem row20796 : Covered 20796 20797 :=
  one (certified_pair (j:=20796) (d:=399) p6920575699 p6920576497 (by decide +kernel))
private theorem p18706057 : Nat.Prime 18706057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (149, 1), (5231, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p5231 .nil)))) (by decide +kernel)
private theorem p6921241091 : Nat.Prime 6921241091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (18706057, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p18706057 .nil)))) (by decide +kernel)
private theorem p299569 : Nat.Prime 299569 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (79, 2)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p6921242177 : Nat.Prime 6921242177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (19, 2), (299569, 1)]) (.cons p2 (.cons p19 (.cons p299569 .nil))) (by decide +kernel)
private theorem row20797 : Covered 20797 20798 :=
  one (certified_pair (j:=20797) (d:=543) p6921241091 p6921242177 (by decide +kernel))
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1551997 : Nat.Prime 1551997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (19, 1), (2269, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2269 .nil)))) (by decide +kernel)
private theorem p15519971 : Nat.Prime 15519971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1551997, 1)]) (.cons p2 (.cons p5 (.cons p1551997 .nil))) (by decide +kernel)
private theorem p6921907067 : Nat.Prime 6921907067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (223, 1), (15519971, 1)]) (.cons p2 (.cons p223 (.cons p15519971 .nil))) (by decide +kernel)
private theorem p8059 : Nat.Prime 8059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6921907337 : Nat.Prime 6921907337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (101, 1), (1063, 1), (8059, 1)]) (.cons p2 (.cons p101 (.cons p1063 (.cons p8059 .nil)))) (by decide +kernel)
private theorem row20798 : Covered 20798 20799 :=
  one (certified_pair (j:=20798) (d:=135) p6921907067 p6921907337 (by decide +kernel))
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p41389 : Nat.Prime 41389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (3449, 1)]) (.cons p2 (.cons p3 (.cons p3449 .nil))) (by decide +kernel)
private theorem p496669 : Nat.Prime 496669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41389, 1)]) (.cons p2 (.cons p3 (.cons p41389 .nil))) (by decide +kernel)
private theorem p6922572523 : Nat.Prime 6922572523 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (101, 1), (496669, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p101 (.cons p496669 .nil))))) (by decide +kernel)
private theorem p648181 : Nat.Prime 648181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p277 .nil))))) (by decide +kernel)
private theorem p6922573081 : Nat.Prime 6922573081 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (89, 1), (648181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p648181 .nil))))) (by decide +kernel)
private theorem row20799 : Covered 20799 20800 :=
  one (certified_pair (j:=20799) (d:=279) p6922572523 p6922573081 (by decide +kernel))
private theorem p10399 : Nat.Prime 10399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p1733 .nil))) (by decide +kernel)
private theorem p36438097 : Nat.Prime 36438097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (73, 1), (10399, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p10399 .nil)))) (by decide +kernel)
private theorem p6923238431 : Nat.Prime 6923238431 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (36438097, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p36438097 .nil)))) (by decide +kernel)
private theorem p41603 : Nat.Prime 41603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p61 .nil)))) (by decide +kernel)
private theorem p6923238437 : Nat.Prime 6923238437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41603, 2)]) (.cons p2 (.cons p41603 .nil)) (by decide +kernel)
private theorem row20800 : Covered 20800 20801 :=
  one (certified_pair (j:=20800) (d:=3) p6923238431 p6923238437 (by decide +kernel))
private theorem p17317 : Nat.Prime 17317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p796583 : Nat.Prime 796583 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (17317, 1)]) (.cons p2 (.cons p23 (.cons p17317 .nil))) (by decide +kernel)
private theorem p1593167 : Nat.Prime 1593167 :=
  certified_prime (a:=5) (f:=[(2, 1), (796583, 1)]) (.cons p2 (.cons p796583 .nil)) (by decide +kernel)
private theorem p6923903783 : Nat.Prime 6923903783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41, 1), (53, 1), (1593167, 1)]) (.cons p2 (.cons p41 (.cons p53 (.cons p1593167 .nil)))) (by decide +kernel)
private theorem p543307 : Nat.Prime 543307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (31, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p127 .nil))))) (by decide +kernel)
private theorem p1730976103 : Nat.Prime 1730976103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (59, 1), (543307, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p543307 .nil)))) (by decide +kernel)
private theorem p6923904413 : Nat.Prime 6923904413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1730976103, 1)]) (.cons p2 (.cons p1730976103 .nil)) (by decide +kernel)
private theorem row20801 : Covered 20801 20802 :=
  one (certified_pair (j:=20801) (d:=315) p6923903783 p6923904413 (by decide +kernel))
private theorem p3053161 : Nat.Prime 3053161 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (11, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p257 .nil))))) (by decide +kernel)
private theorem p18318967 : Nat.Prime 18318967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3053161, 1)]) (.cons p2 (.cons p3 (.cons p3053161 .nil))) (by decide +kernel)
private theorem p6924569527 : Nat.Prime 6924569527 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (3, 3), (7, 1), (18318967, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p18318967 .nil)))) (by decide +kernel)
private theorem p16487 : Nat.Prime 16487 :=
  certified_prime (a:=5) (f:=[(2, 1), (8243, 1)]) (.cons p2 (.cons p8243 .nil)) (by decide +kernel)
private theorem p230819 : Nat.Prime 230819 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (16487, 1)]) (.cons p2 (.cons p7 (.cons p16487 .nil))) (by decide +kernel)
private theorem p115409501 : Nat.Prime 115409501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (230819, 1)]) (.cons p2 (.cons p5 (.cons p230819 .nil))) (by decide +kernel)
private theorem p6924570061 : Nat.Prime 6924570061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (115409501, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p115409501 .nil)))) (by decide +kernel)
private theorem row20802 : Covered 20802 20803 :=
  one (certified_pair (j:=20802) (d:=267) p6924569527 p6924570061 (by decide +kernel))
private theorem p29850151 : Nat.Prime 29850151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (79, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p79 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p6925235033 : Nat.Prime 6925235033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (29850151, 1)]) (.cons p2 (.cons p29 (.cons p29850151 .nil))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p6925236011 : Nat.Prime 6925236011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (31, 1), (223, 1), (1301, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p223 (.cons p1301 .nil))))))) (by decide +kernel)
private theorem row20803 : Covered 20803 20804 :=
  one (certified_pair (j:=20803) (d:=489) p6925235033 p6925236011 (by decide +kernel))
private theorem p6925900913 : Nat.Prime 6925900913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (17, 1), (263, 1), (13831, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p263 (.cons p13831 .nil))))) (by decide +kernel)
private theorem p17393 : Nat.Prime 17393 :=
  certified_prime (a:=3) (f:=[(2, 4), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p765293 : Nat.Prime 765293 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17393, 1)]) (.cons p2 (.cons p11 (.cons p17393 .nil))) (by decide +kernel)
private theorem p6925901651 : Nat.Prime 6925901651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (181, 1), (765293, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p765293 .nil)))) (by decide +kernel)
private theorem row20804 : Covered 20804 20805 :=
  one (certified_pair (j:=20804) (d:=369) p6925900913 p6925901651 (by decide +kernel))
private theorem p14767 : Nat.Prime 14767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p413477 : Nat.Prime 413477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (14767, 1)]) (.cons p2 (.cons p7 (.cons p14767 .nil))) (by decide +kernel)
private theorem p288606947 : Nat.Prime 288606947 :=
  certified_prime (a:=2) (f:=[(2, 1), (349, 1), (413477, 1)]) (.cons p2 (.cons p349 (.cons p413477 .nil))) (by decide +kernel)
private theorem p6926566729 : Nat.Prime 6926566729 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (288606947, 1)]) (.cons p2 (.cons p3 (.cons p288606947 .nil))) (by decide +kernel)
private theorem p42756589 : Nat.Prime 42756589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (383, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 (.cons p443 .nil))))) (by decide +kernel)
private theorem p6926567419 : Nat.Prime 6926567419 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (42756589, 1)]) (.cons p2 (.cons p3 (.cons p42756589 .nil))) (by decide +kernel)
private theorem row20805 : Covered 20805 20806 :=
  one (certified_pair (j:=20805) (d:=345) p6926566729 p6926567419 (by decide +kernel))
private theorem p3151607 : Nat.Prime 3151607 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1), (421, 1)]) (.cons p2 (.cons p19 (.cons p197 (.cons p421 .nil)))) (by decide +kernel)
private theorem p6927232187 : Nat.Prime 6927232187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (157, 1), (3151607, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p3151607 .nil)))) (by decide +kernel)
private theorem p9463 : Nat.Prime 9463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p719189 : Nat.Prime 719189 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (9463, 1)]) (.cons p2 (.cons p19 (.cons p9463 .nil))) (by decide +kernel)
private theorem p1438379 : Nat.Prime 1438379 :=
  certified_prime (a:=2) (f:=[(2, 1), (719189, 1)]) (.cons p2 (.cons p719189 .nil)) (by decide +kernel)
private theorem p20137307 : Nat.Prime 20137307 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1438379, 1)]) (.cons p2 (.cons p7 (.cons p1438379 .nil))) (by decide +kernel)
private theorem p6927233609 : Nat.Prime 6927233609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (43, 1), (20137307, 1)]) (.cons p2 (.cons p43 (.cons p20137307 .nil))) (by decide +kernel)
private theorem row20806 : Covered 20806 20807 :=
  one (certified_pair (j:=20806) (d:=711) p6927232187 p6927233609 (by decide +kernel))
private theorem p226817 : Nat.Prime 226817 :=
  certified_prime (a:=3) (f:=[(2, 9), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p865987307 : Nat.Prime 865987307 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (83, 1), (226817, 1)]) (.cons p2 (.cons p23 (.cons p83 (.cons p226817 .nil)))) (by decide +kernel)
private theorem p6927898457 : Nat.Prime 6927898457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (865987307, 1)]) (.cons p2 (.cons p865987307 .nil)) (by decide +kernel)
private theorem p179479 : Nat.Prime 179479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p717917 : Nat.Prime 717917 :=
  certified_prime (a:=2) (f:=[(2, 2), (179479, 1)]) (.cons p2 (.cons p179479 .nil)) (by decide +kernel)
private theorem p6927899051 : Nat.Prime 6927899051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (193, 1), (717917, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p717917 .nil)))) (by decide +kernel)
private theorem row20807 : Covered 20807 20808 :=
  one (certified_pair (j:=20807) (d:=297) p6927898457 p6927899051 (by decide +kernel))
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8693 : Nat.Prime 8693 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (53, 1)]) (.cons p2 (.cons p41 (.cons p53 .nil))) (by decide +kernel)
private theorem p67927103 : Nat.Prime 67927103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3907, 1), (8693, 1)]) (.cons p2 (.cons p3907 (.cons p8693 .nil))) (by decide +kernel)
private theorem p6928564507 : Nat.Prime 6928564507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (67927103, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67927103 .nil)))) (by decide +kernel)
private theorem p2170603 : Nat.Prime 2170603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (23, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p107 .nil))))) (by decide +kernel)
private theorem p6928564777 : Nat.Prime 6928564777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (2170603, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p2170603 .nil))))) (by decide +kernel)
private theorem row20808 : Covered 20808 20809 :=
  one (certified_pair (j:=20808) (d:=135) p6928564507 p6928564777 (by decide +kernel))
private theorem p25087 : Nat.Prime 25087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p113 .nil)))) (by decide +kernel)
private theorem p6929230097 : Nat.Prime 6929230097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (61, 1), (283, 1), (25087, 1)]) (.cons p2 (.cons p61 (.cons p283 (.cons p25087 .nil)))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p89599 : Nat.Prime 89599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p137 .nil)))) (by decide +kernel)
private theorem p2508773 : Nat.Prime 2508773 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (89599, 1)]) (.cons p2 (.cons p7 (.cons p89599 .nil))) (by decide +kernel)
private theorem p6929231027 : Nat.Prime 6929231027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1381, 1), (2508773, 1)]) (.cons p2 (.cons p1381 (.cons p2508773 .nil))) (by decide +kernel)
private theorem row20809 : Covered 20809 20810 :=
  one (certified_pair (j:=20809) (d:=465) p6929230097 p6929231027 (by decide +kernel))
private theorem p9161 : Nat.Prime 9161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p229 .nil))) (by decide +kernel)
private theorem p2363539 : Nat.Prime 2363539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (9161, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p9161 .nil)))) (by decide +kernel)
private theorem p6929896349 : Nat.Prime 6929896349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (733, 1), (2363539, 1)]) (.cons p2 (.cons p733 (.cons p2363539 .nil))) (by decide +kernel)
private theorem p7188689 : Nat.Prime 7188689 :=
  certified_prime (a:=6) (f:=[(2, 4), (13, 1), (17, 1), (19, 1), (107, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p19 (.cons p107 .nil))))) (by decide +kernel)
private theorem p14377379 : Nat.Prime 14377379 :=
  certified_prime (a:=2) (f:=[(2, 1), (7188689, 1)]) (.cons p2 (.cons p7188689 .nil)) (by decide +kernel)
private theorem p6929896679 : Nat.Prime 6929896679 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 1), (241, 1), (14377379, 1)]) (.cons p2 (.cons p241 (.cons p14377379 .nil))) (by decide +kernel)
private theorem row20810 : Covered 20810 20811 :=
  one (certified_pair (j:=20810) (d:=165) p6929896349 p6929896679 (by decide +kernel))
private theorem p6930561529 : Nat.Prime 6930561529 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 4), (11, 2), (157, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p157 (.cons p563 .nil))))) (by decide +kernel)
private theorem p9461 : Nat.Prime 9461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2743691 : Nat.Prime 2743691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (9461, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p9461 .nil)))) (by decide +kernel)
private theorem p6930563467 : Nat.Prime 6930563467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (421, 1), (2743691, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p2743691 .nil)))) (by decide +kernel)
private theorem row20811 : Covered 20811 20812 :=
  one (certified_pair (j:=20811) (d:=969) p6930561529 p6930563467 (by decide +kernel))
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p8741 : Nat.Prime 8741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6931228397 : Nat.Prime 6931228397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (137, 1), (1447, 1), (8741, 1)]) (.cons p2 (.cons p137 (.cons p1447 (.cons p8741 .nil)))) (by decide +kernel)
private theorem p494381 : Nat.Prime 494381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (1301, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1301 .nil)))) (by decide +kernel)
private theorem p988763 : Nat.Prime 988763 :=
  certified_prime (a:=2) (f:=[(2, 1), (494381, 1)]) (.cons p2 (.cons p494381 .nil)) (by decide +kernel)
private theorem p6931228631 : Nat.Prime 6931228631 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (701, 1), (988763, 1)]) (.cons p2 (.cons p5 (.cons p701 (.cons p988763 .nil)))) (by decide +kernel)
private theorem row20812 : Covered 20812 20813 :=
  one (certified_pair (j:=20812) (d:=117) p6931228397 p6931228631 (by decide +kernel))
private theorem p120647 : Nat.Prime 120647 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (337, 1)]) (.cons p2 (.cons p179 (.cons p337 .nil))) (by decide +kernel)
private theorem p15201523 : Nat.Prime 15201523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (120647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p120647 .nil)))) (by decide +kernel)
private theorem p1732973623 : Nat.Prime 1732973623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (15201523, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p15201523 .nil)))) (by decide +kernel)
private theorem p6931894493 : Nat.Prime 6931894493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1732973623, 1)]) (.cons p2 (.cons p1732973623 .nil)) (by decide +kernel)
private theorem p163411 : Nat.Prime 163411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p419 .nil))))) (by decide +kernel)
private theorem p693189463 : Nat.Prime 693189463 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (101, 1), (163411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p163411 .nil))))) (by decide +kernel)
private theorem p6931894631 : Nat.Prime 6931894631 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (693189463, 1)]) (.cons p2 (.cons p5 (.cons p693189463 .nil))) (by decide +kernel)
private theorem row20813 : Covered 20813 20814 :=
  one (certified_pair (j:=20813) (d:=69) p6931894493 p6931894631 (by decide +kernel))
private theorem p2650061 : Nat.Prime 2650061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (23, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p823 .nil))))) (by decide +kernel)
private theorem p6932559577 : Nat.Prime 6932559577 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (109, 1), (2650061, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p2650061 .nil)))) (by decide +kernel)
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p34757 : Nat.Prime 34757 :=
  certified_prime (a:=2) (f:=[(2, 2), (8689, 1)]) (.cons p2 (.cons p8689 .nil)) (by decide +kernel)
private theorem p6932561707 : Nat.Prime 6932561707 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (1583, 1), (34757, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1583 (.cons p34757 .nil))))) (by decide +kernel)
private theorem row20814 : Covered 20814 20815 :=
  one (certified_pair (j:=20814) (d:=1065) p6932559577 p6932561707 (by decide +kernel))
private theorem p14689039 : Nat.Prime 14689039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (26903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p26903 .nil))))) (by decide +kernel)
private theorem p6933226409 : Nat.Prime 6933226409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (59, 1), (14689039, 1)]) (.cons p2 (.cons p59 (.cons p14689039 .nil))) (by decide +kernel)
private theorem p298691 : Nat.Prime 298691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p251 .nil))))) (by decide +kernel)
private theorem p597383 : Nat.Prime 597383 :=
  certified_prime (a:=5) (f:=[(2, 1), (298691, 1)]) (.cons p2 (.cons p298691 .nil)) (by decide +kernel)
private theorem p6933227099 : Nat.Prime 6933227099 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (829, 1), (597383, 1)]) (.cons p2 (.cons p7 (.cons p829 (.cons p597383 .nil)))) (by decide +kernel)
private theorem row20815 : Covered 20815 20816 :=
  one (certified_pair (j:=20815) (d:=345) p6933226409 p6933227099 (by decide +kernel))
private theorem p33599 : Nat.Prime 33599 :=
  certified_prime (a:=11) (f:=[(2, 1), (107, 1), (157, 1)]) (.cons p2 (.cons p107 (.cons p157 .nil))) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p51593 : Nat.Prime 51593 :=
  certified_prime (a:=3) (f:=[(2, 3), (6449, 1)]) (.cons p2 (.cons p6449 .nil)) (by decide +kernel)
private theorem p6933892829 : Nat.Prime 6933892829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (33599, 1), (51593, 1)]) (.cons p2 (.cons p33599 (.cons p51593 .nil))) (by decide +kernel)
private theorem p32369 : Nat.Prime 32369 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p6933892967 : Nat.Prime 6933892967 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (107, 1), (32369, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p107 (.cons p32369 .nil)))))) (by decide +kernel)
private theorem row20816 : Covered 20816 20817 :=
  one (certified_pair (j:=20816) (d:=69) p6933892829 p6933892967 (by decide +kernel))
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p13877 : Nat.Prime 13877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3469, 1)]) (.cons p2 (.cons p3469 .nil)) (by decide +kernel)
private theorem p55036183 : Nat.Prime 55036183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (661, 1), (13877, 1)]) (.cons p2 (.cons p3 (.cons p661 (.cons p13877 .nil)))) (by decide +kernel)
private theorem p6934559059 : Nat.Prime 6934559059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (55036183, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p55036183 .nil)))) (by decide +kernel)
private theorem p6733 : Nat.Prime 6733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6934559089 : Nat.Prime 6934559089 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (43, 1), (499, 1), (6733, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p499 (.cons p6733 .nil))))) (by decide +kernel)
private theorem row20817 : Covered 20817 20818 :=
  one (certified_pair (j:=20817) (d:=15) p6934559059 p6934559089 (by decide +kernel))
private theorem p23059 : Nat.Prime 23059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p6935224841 : Nat.Prime 6935224841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (73, 1), (103, 1), (23059, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p103 (.cons p23059 .nil))))) (by decide +kernel)
private theorem p54983 : Nat.Prime 54983 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (743, 1)]) (.cons p2 (.cons p37 (.cons p743 .nil))) (by decide +kernel)
private theorem p63067 : Nat.Prime 63067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p457 .nil)))) (by decide +kernel)
private theorem p6935225723 : Nat.Prime 6935225723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (54983, 1), (63067, 1)]) (.cons p2 (.cons p54983 (.cons p63067 .nil))) (by decide +kernel)
private theorem row20818 : Covered 20818 20819 :=
  one (certified_pair (j:=20818) (d:=441) p6935224841 p6935225723 (by decide +kernel))
private theorem p108373301 : Nat.Prime 108373301 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 2), (7, 2), (17, 1), (1301, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p1301 .nil))))) (by decide +kernel)
private theorem p866986409 : Nat.Prime 866986409 :=
  certified_prime (a:=3) (f:=[(2, 3), (108373301, 1)]) (.cons p2 (.cons p108373301 .nil)) (by decide +kernel)
private theorem p6935891273 : Nat.Prime 6935891273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (866986409, 1)]) (.cons p2 (.cons p866986409 .nil)) (by decide +kernel)
private theorem p1003747 : Nat.Prime 1003747 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (173, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p967 .nil)))) (by decide +kernel)
private theorem p6935891771 : Nat.Prime 6935891771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (691, 1), (1003747, 1)]) (.cons p2 (.cons p5 (.cons p691 (.cons p1003747 .nil)))) (by decide +kernel)
private theorem row20819 : Covered 20819 20820 :=
  one (certified_pair (j:=20819) (d:=249) p6935891273 p6935891771 (by decide +kernel))
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p6936557629 : Nat.Prime 6936557629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (13, 1), (127, 1), (4547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p127 (.cons p4547 .nil))))))) (by decide +kernel)
private theorem p1297523 : Nat.Prime 1297523 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1), (421, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p421 .nil)))) (by decide +kernel)
private theorem p6936557959 : Nat.Prime 6936557959 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 5), (11, 1), (1297523, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1297523 .nil)))) (by decide +kernel)
private theorem row20820 : Covered 20820 20821 :=
  one (certified_pair (j:=20820) (d:=165) p6936557629 p6936557959 (by decide +kernel))
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p2701411 : Nat.Prime 2701411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p1699 .nil))))) (by decide +kernel)
private theorem p32416933 : Nat.Prime 32416933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2701411, 1)]) (.cons p2 (.cons p3 (.cons p2701411 .nil))) (by decide +kernel)
private theorem p6937223663 : Nat.Prime 6937223663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (107, 1), (32416933, 1)]) (.cons p2 (.cons p107 (.cons p32416933 .nil))) (by decide +kernel)
private theorem p735187 : Nat.Prime 735187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (6449, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6449 .nil)))) (by decide +kernel)
private theorem p6937224533 : Nat.Prime 6937224533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (337, 1), (735187, 1)]) (.cons p2 (.cons p7 (.cons p337 (.cons p735187 .nil)))) (by decide +kernel)
private theorem row20821 : Covered 20821 20822 :=
  one (certified_pair (j:=20821) (d:=435) p6937223663 p6937224533 (by decide +kernel))
private theorem p14627 : Nat.Prime 14627 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (103, 1)]) (.cons p2 (.cons p71 (.cons p103 .nil))) (by decide +kernel)
private theorem p643589 : Nat.Prime 643589 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (14627, 1)]) (.cons p2 (.cons p11 (.cons p14627 .nil))) (by decide +kernel)
private theorem p9010247 : Nat.Prime 9010247 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (643589, 1)]) (.cons p2 (.cons p7 (.cons p643589 .nil))) (by decide +kernel)
private theorem p6937890191 : Nat.Prime 6937890191 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (9010247, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p9010247 .nil))))) (by decide +kernel)
private theorem p2125579 : Nat.Prime 2125579 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p8502317 : Nat.Prime 8502317 :=
  certified_prime (a:=2) (f:=[(2, 2), (2125579, 1)]) (.cons p2 (.cons p2125579 .nil)) (by decide +kernel)
private theorem p1734472669 : Nat.Prime 1734472669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (8502317, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p8502317 .nil)))) (by decide +kernel)
private theorem p6937890677 : Nat.Prime 6937890677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1734472669, 1)]) (.cons p2 (.cons p1734472669 .nil)) (by decide +kernel)
private theorem row20822 : Covered 20822 20823 :=
  one (certified_pair (j:=20822) (d:=243) p6937890191 p6937890677 (by decide +kernel))
private theorem p52223 : Nat.Prime 52223 :=
  certified_prime (a:=5) (f:=[(2, 1), (26111, 1)]) (.cons p2 (.cons p26111 .nil)) (by decide +kernel)
private theorem p6938556673 : Nat.Prime 6938556673 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 8), (3, 1), (173, 1), (52223, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p52223 .nil)))) (by decide +kernel)
private theorem p25698359 : Nat.Prime 25698359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (661, 1), (2777, 1)]) (.cons p2 (.cons p7 (.cons p661 (.cons p2777 .nil)))) (by decide +kernel)
private theorem p6938556931 : Nat.Prime 6938556931 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (25698359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p25698359 .nil)))) (by decide +kernel)
private theorem row20823 : Covered 20823 20824 :=
  one (certified_pair (j:=20823) (d:=129) p6938556673 p6938556931 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p12613 : Nat.Prime 12613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p1051 .nil))) (by decide +kernel)
private theorem p126131 : Nat.Prime 126131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (12613, 1)]) (.cons p2 (.cons p5 (.cons p12613 .nil))) (by decide +kernel)
private theorem p6939223097 : Nat.Prime 6939223097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (23, 2), (126131, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p126131 .nil)))) (by decide +kernel)
private theorem p66723301 : Nat.Prime 66723301 :=
  certified_prime (a:=19) (f:=[(2, 2), (3, 2), (5, 2), (7, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p3469611653 : Nat.Prime 3469611653 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (66723301, 1)]) (.cons p2 (.cons p13 (.cons p66723301 .nil))) (by decide +kernel)
private theorem p6939223307 : Nat.Prime 6939223307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3469611653, 1)]) (.cons p2 (.cons p3469611653 .nil)) (by decide +kernel)
private theorem row20824 : Covered 20824 20825 :=
  one (certified_pair (j:=20824) (d:=105) p6939223097 p6939223307 (by decide +kernel))
private theorem p6939889529 : Nat.Prime 6939889529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (47, 1), (337, 1), (383, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p47 (.cons p337 (.cons p383 .nil)))))) (by decide +kernel)
private theorem p1859563 : Nat.Prime 1859563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (59, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p103 .nil))))) (by decide +kernel)
private theorem p11157379 : Nat.Prime 11157379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1859563, 1)]) (.cons p2 (.cons p3 (.cons p1859563 .nil))) (by decide +kernel)
private theorem p6939889739 : Nat.Prime 6939889739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (311, 1), (11157379, 1)]) (.cons p2 (.cons p311 (.cons p11157379 .nil))) (by decide +kernel)
private theorem row20825 : Covered 20825 20826 :=
  one (certified_pair (j:=20825) (d:=105) p6939889529 p6939889739 (by decide +kernel))
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p6940555987 : Nat.Prime 6940555987 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (1999, 1), (6359, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1999 (.cons p6359 .nil)))))) (by decide +kernel)
private theorem p2536753 : Nat.Prime 2536753 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (41, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p6940556209 : Nat.Prime 6940556209 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 2), (19, 1), (2536753, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2536753 .nil)))) (by decide +kernel)
private theorem row20826 : Covered 20826 20827 :=
  one (certified_pair (j:=20826) (d:=111) p6940555987 p6940556209 (by decide +kernel))
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p256721 : Nat.Prime 256721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (3209, 1)]) (.cons p2 (.cons p5 (.cons p3209 .nil))) (by decide +kernel)
private theorem p6941222399 : Nat.Prime 6941222399 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (1229, 1), (256721, 1)]) (.cons p2 (.cons p11 (.cons p1229 (.cons p256721 .nil)))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p7949 : Nat.Prime 7949 :=
  certified_prime (a:=2) (f:=[(2, 2), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p254369 : Nat.Prime 254369 :=
  certified_prime (a:=3) (f:=[(2, 5), (7949, 1)]) (.cons p2 (.cons p7949 .nil)) (by decide +kernel)
private theorem p4578643 : Nat.Prime 4578643 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (254369, 1)]) (.cons p2 (.cons p3 (.cons p254369 .nil))) (by decide +kernel)
private theorem p6941222789 : Nat.Prime 6941222789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (379, 1), (4578643, 1)]) (.cons p2 (.cons p379 (.cons p4578643 .nil))) (by decide +kernel)
private theorem row20827 : Covered 20827 20828 :=
  one (certified_pair (j:=20827) (d:=195) p6941222399 p6941222789 (by decide +kernel))
private theorem p6941888843 : Nat.Prime 6941888843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (41, 1), (149, 1), (3529, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p41 (.cons p149 (.cons p3529 .nil)))))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p10939 : Nat.Prime 10939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p1823 .nil))) (by decide +kernel)
private theorem p6941889401 : Nat.Prime 6941889401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (19, 1), (167, 1), (10939, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p167 (.cons p10939 .nil))))) (by decide +kernel)
private theorem row20828 : Covered 20828 20829 :=
  one (certified_pair (j:=20828) (d:=279) p6941888843 p6941889401 (by decide +kernel))
private theorem p6942555283 : Nat.Prime 6942555283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (43, 1), (137, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p43 (.cons p137 (.cons p521 .nil))))))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p6942556081 : Nat.Prime 6942556081 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (67, 1), (71, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p71 (.cons p2027 .nil)))))) (by decide +kernel)
private theorem row20829 : Covered 20829 20830 :=
  one (certified_pair (j:=20829) (d:=399) p6942555283 p6942556081 (by decide +kernel))
private theorem p53657 : Nat.Prime 53657 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (353, 1)]) (.cons p2 (.cons p19 (.cons p353 .nil))) (by decide +kernel)
private theorem p1073141 : Nat.Prime 1073141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (53657, 1)]) (.cons p2 (.cons p5 (.cons p53657 .nil))) (by decide +kernel)
private theorem p6943222271 : Nat.Prime 6943222271 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (647, 1), (1073141, 1)]) (.cons p2 (.cons p5 (.cons p647 (.cons p1073141 .nil)))) (by decide +kernel)
private theorem p6943222277 : Nat.Prime 6943222277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 2), (683, 2)]) (.cons p2 (.cons p61 (.cons p683 .nil))) (by decide +kernel)
private theorem row20830 : Covered 20830 20831 :=
  one (certified_pair (j:=20830) (d:=3) p6943222271 p6943222277 (by decide +kernel))
private theorem p158761 : Nat.Prime 158761 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 4), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6943888619 : Nat.Prime 6943888619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (1151, 1), (158761, 1)]) (.cons p2 (.cons p19 (.cons p1151 (.cons p158761 .nil)))) (by decide +kernel)
private theorem p6943889177 : Nat.Prime 6943889177 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 2), (71, 1), (347, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p347 (.cons p719 .nil))))) (by decide +kernel)
private theorem row20831 : Covered 20831 20832 :=
  one (certified_pair (j:=20831) (d:=279) p6943888619 p6943889177 (by decide +kernel))
private theorem p122453 : Nat.Prime 122453 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 3), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p6944554537 : Nat.Prime 6944554537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (139, 1), (122453, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p139 (.cons p122453 .nil))))) (by decide +kernel)
private theorem p122027 : Nat.Prime 122027 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p97 .nil)))) (by decide +kernel)
private theorem p6944556571 : Nat.Prime 6944556571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (271, 1), (122027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p271 (.cons p122027 .nil)))))) (by decide +kernel)
private theorem row20832 : Covered 20832 20833 :=
  one (certified_pair (j:=20832) (d:=1017) p6944554537 p6944556571 (by decide +kernel))
private theorem p6945221027 : Nat.Prime 6945221027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (739, 1), (773, 1), (6079, 1)]) (.cons p2 (.cons p739 (.cons p773 (.cons p6079 .nil)))) (by decide +kernel)
private theorem p141209 : Nat.Prime 141209 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (929, 1)]) (.cons p2 (.cons p19 (.cons p929 .nil))) (by decide +kernel)
private theorem p6945223457 : Nat.Prime 6945223457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (29, 1), (53, 1), (141209, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p141209 .nil)))) (by decide +kernel)
private theorem row20833 : Covered 20833 20834 :=
  one (certified_pair (j:=20833) (d:=1215) p6945221027 p6945223457 (by decide +kernel))
private theorem p8461 : Nat.Prime 8461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p6945888731 : Nat.Prime 6945888731 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (439, 1), (8461, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p439 (.cons p8461 .nil)))))) (by decide +kernel)
private theorem p6945889193 : Nat.Prime 6945889193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (79, 1), (191, 1), (5231, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p191 (.cons p5231 .nil))))) (by decide +kernel)
private theorem row20834 : Covered 20834 20835 :=
  one (certified_pair (j:=20834) (d:=231) p6945888731 p6945889193 (by decide +kernel))
private theorem p2067427 : Nat.Prime 2067427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (331, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p347 .nil)))) (by decide +kernel)
private theorem p6946554721 : Nat.Prime 6946554721 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (2067427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2067427 .nil))))) (by decide +kernel)
private theorem p128639939 : Nat.Prime 128639939 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (1187, 1), (7741, 1)]) (.cons p2 (.cons p7 (.cons p1187 (.cons p7741 .nil)))) (by decide +kernel)
private theorem p6946556707 : Nat.Prime 6946556707 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (128639939, 1)]) (.cons p2 (.cons p3 (.cons p128639939 .nil))) (by decide +kernel)
private theorem row20835 : Covered 20835 20836 :=
  one (certified_pair (j:=20835) (d:=993) p6946554721 p6946556707 (by decide +kernel))
private theorem p868402811 : Nat.Prime 868402811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (2659, 1), (2969, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2659 (.cons p2969 .nil))))) (by decide +kernel)
private theorem p6947222489 : Nat.Prime 6947222489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (868402811, 1)]) (.cons p2 (.cons p868402811 .nil)) (by decide +kernel)
private theorem p8410681 : Nat.Prime 8410681 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (61, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p383 .nil))))) (by decide +kernel)
private theorem p6947222507 : Nat.Prime 6947222507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (59, 1), (8410681, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p8410681 .nil)))) (by decide +kernel)
private theorem row20836 : Covered 20836 20837 :=
  one (certified_pair (j:=20836) (d:=9) p6947222489 p6947222507 (by decide +kernel))
private theorem p2419181 : Nat.Prime 2419181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (43, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p43 (.cons p97 .nil))))) (by decide +kernel)
private theorem p4838363 : Nat.Prime 4838363 :=
  certified_prime (a:=2) (f:=[(2, 1), (2419181, 1)]) (.cons p2 (.cons p2419181 .nil)) (by decide +kernel)
private theorem p6947889269 : Nat.Prime 6947889269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (359, 1), (4838363, 1)]) (.cons p2 (.cons p359 (.cons p4838363 .nil))) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p8884769 : Nat.Prime 8884769 :=
  certified_prime (a:=3) (f:=[(2, 5), (101, 1), (2749, 1)]) (.cons p2 (.cons p101 (.cons p2749 .nil))) (by decide +kernel)
private theorem p6947889359 : Nat.Prime 6947889359 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (17, 1), (23, 1), (8884769, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p8884769 .nil)))) (by decide +kernel)
private theorem row20837 : Covered 20837 20838 :=
  one (certified_pair (j:=20837) (d:=45) p6947889269 p6947889359 (by decide +kernel))
private theorem p6949 : Nat.Prime 6949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p96507713 : Nat.Prime 96507713 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (31, 1), (6949, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p6949 .nil)))) (by decide +kernel)
private theorem p6948555337 : Nat.Prime 6948555337 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (96507713, 1)]) (.cons p2 (.cons p3 (.cons p96507713 .nil))) (by decide +kernel)
private theorem p39551 : Nat.Prime 39551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p113 .nil)))) (by decide +kernel)
private theorem p6948556987 : Nat.Prime 6948556987 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (89, 1), (39551, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p89 (.cons p39551 .nil)))))) (by decide +kernel)
private theorem row20838 : Covered 20838 20839 :=
  one (certified_pair (j:=20838) (d:=825) p6948555337 p6948556987 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p560783 : Nat.Prime 560783 :=
  certified_prime (a:=5) (f:=[(2, 1), (199, 1), (1409, 1)]) (.cons p2 (.cons p199 (.cons p1409 .nil))) (by decide +kernel)
private theorem p6949222937 : Nat.Prime 6949222937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1549, 1), (560783, 1)]) (.cons p2 (.cons p1549 (.cons p560783 .nil))) (by decide +kernel)
private theorem p51097229 : Nat.Prime 51097229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (229, 1), (613, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p229 (.cons p613 .nil))))) (by decide +kernel)
private theorem p3474611573 : Nat.Prime 3474611573 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (51097229, 1)]) (.cons p2 (.cons p17 (.cons p51097229 .nil))) (by decide +kernel)
private theorem p6949223147 : Nat.Prime 6949223147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3474611573, 1)]) (.cons p2 (.cons p3474611573 .nil)) (by decide +kernel)
private theorem row20839 : Covered 20839 20840 :=
  one (certified_pair (j:=20839) (d:=105) p6949222937 p6949223147 (by decide +kernel))
private theorem p9239 : Nat.Prime 9239 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p31 (.cons p149 .nil))) (by decide +kernel)
private theorem p53731 : Nat.Prime 53731 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p6949889927 : Nat.Prime 6949889927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (9239, 1), (53731, 1)]) (.cons p2 (.cons p7 (.cons p9239 (.cons p53731 .nil)))) (by decide +kernel)
private theorem p306703 : Nat.Prime 306703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p6949889981 : Nat.Prime 6949889981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (103, 1), (306703, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p103 (.cons p306703 .nil))))) (by decide +kernel)
private theorem row20840 : Covered 20840 20841 :=
  one (certified_pair (j:=20840) (d:=27) p6949889927 p6949889981 (by decide +kernel))
private theorem p33029 : Nat.Prime 33029 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (359, 1)]) (.cons p2 (.cons p23 (.cons p359 .nil))) (by decide +kernel)
private theorem p6950556703 : Nat.Prime 6950556703 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (433, 1), (33029, 1)]) (.cons p2 (.cons p3 (.cons p433 (.cons p33029 .nil)))) (by decide +kernel)
private theorem p4560733 : Nat.Prime 4560733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 2), (349, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p349 .nil)))) (by decide +kernel)
private theorem p6950557093 : Nat.Prime 6950557093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (127, 1), (4560733, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p4560733 .nil)))) (by decide +kernel)
private theorem row20841 : Covered 20841 20842 :=
  one (certified_pair (j:=20841) (d:=195) p6950556703 p6950557093 (by decide +kernel))
private theorem p25171 : Nat.Prime 25171 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p839 .nil)))) (by decide +kernel)
private theorem p6951223361 : Nat.Prime 6951223361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (863, 1), (25171, 1)]) (.cons p2 (.cons p5 (.cons p863 (.cons p25171 .nil)))) (by decide +kernel)
private theorem p8191 : Nat.Prime 8191 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p491461 : Nat.Prime 491461 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 1), (5, 1), (8191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8191 .nil)))) (by decide +kernel)
private theorem p3475612193 : Nat.Prime 3475612193 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (17, 1), (491461, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p491461 .nil)))) (by decide +kernel)
private theorem p6951224387 : Nat.Prime 6951224387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3475612193, 1)]) (.cons p2 (.cons p3475612193 .nil)) (by decide +kernel)
private theorem row20842 : Covered 20842 20843 :=
  one (certified_pair (j:=20842) (d:=513) p6951223361 p6951224387 (by decide +kernel))
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p87803 : Nat.Prime 87803 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (307, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p307 .nil)))) (by decide +kernel)
private theorem p1737972583 : Nat.Prime 1737972583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3299, 1), (87803, 1)]) (.cons p2 (.cons p3 (.cons p3299 (.cons p87803 .nil)))) (by decide +kernel)
private theorem p6951890333 : Nat.Prime 6951890333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1737972583, 1)]) (.cons p2 (.cons p1737972583 .nil)) (by decide +kernel)
private theorem p44257 : Nat.Prime 44257 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p3717589 : Nat.Prime 3717589 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (44257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p44257 .nil)))) (by decide +kernel)
private theorem p6951891431 : Nat.Prime 6951891431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (3717589, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p3717589 .nil))))) (by decide +kernel)
private theorem row20843 : Covered 20843 20844 :=
  one (certified_pair (j:=20843) (d:=549) p6951890333 p6951891431 (by decide +kernel))
private theorem p5267089 : Nat.Prime 5267089 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (79, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p463 .nil)))) (by decide +kernel)
private theorem p6952557481 : Nat.Prime 6952557481 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (5267089, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p5267089 .nil))))) (by decide +kernel)
private theorem p24781 : Nat.Prime 24781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p6938681 : Nat.Prime 6938681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (24781, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p24781 .nil)))) (by decide +kernel)
private theorem p6952558363 : Nat.Prime 6952558363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (167, 1), (6938681, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p6938681 .nil)))) (by decide +kernel)
private theorem row20844 : Covered 20844 20845 :=
  one (certified_pair (j:=20844) (d:=441) p6952557481 p6952558363 (by decide +kernel))
private theorem p144883 : Nat.Prime 144883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (2683, 1)]) (.cons p2 (.cons p3 (.cons p2683 .nil))) (by decide +kernel)
private theorem p6953224937 : Nat.Prime 6953224937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (857, 1), (144883, 1)]) (.cons p2 (.cons p7 (.cons p857 (.cons p144883 .nil)))) (by decide +kernel)
private theorem p241013 : Nat.Prime 241013 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (677, 1)]) (.cons p2 (.cons p89 (.cons p677 .nil))) (by decide +kernel)
private theorem p6953225051 : Nat.Prime 6953225051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (577, 1), (241013, 1)]) (.cons p2 (.cons p5 (.cons p577 (.cons p241013 .nil)))) (by decide +kernel)
private theorem row20845 : Covered 20845 20846 :=
  one (certified_pair (j:=20845) (d:=57) p6953224937 p6953225051 (by decide +kernel))
private theorem p44389 : Nat.Prime 44389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p6953891963 : Nat.Prime 6953891963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (37, 1), (73, 1), (44389, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p73 (.cons p44389 .nil))))) (by decide +kernel)
private theorem p21713 : Nat.Prime 21713 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (59, 1)]) (.cons p2 (.cons p23 (.cons p59 .nil))) (by decide +kernel)
private theorem p6953892233 : Nat.Prime 6953892233 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 2), (19, 1), (43, 1), (21713, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p43 (.cons p21713 .nil))))) (by decide +kernel)
private theorem row20846 : Covered 20846 20847 :=
  one (certified_pair (j:=20846) (d:=135) p6953891963 p6953892233 (by decide +kernel))
private theorem p7333 : Nat.Prime 7333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p117329 : Nat.Prime 117329 :=
  certified_prime (a:=3) (f:=[(2, 4), (7333, 1)]) (.cons p2 (.cons p7333 .nil)) (by decide +kernel)
private theorem p6954559147 : Nat.Prime 6954559147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (89, 1), (117329, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p89 (.cons p117329 .nil))))) (by decide +kernel)
private theorem p51607 : Nat.Prime 51607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (47, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p61 .nil)))) (by decide +kernel)
private theorem p6954559321 : Nat.Prime 6954559321 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (1123, 1), (51607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1123 (.cons p51607 .nil))))) (by decide +kernel)
private theorem row20847 : Covered 20847 20848 :=
  one (certified_pair (j:=20847) (d:=87) p6954559147 p6954559321 (by decide +kernel))
private theorem p11801 : Nat.Prime 11801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p6955226177 : Nat.Prime 6955226177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (9209, 1), (11801, 1)]) (.cons p2 (.cons p9209 (.cons p11801 .nil))) (by decide +kernel)
private theorem p6955226627 : Nat.Prime 6955226627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (37, 1), (107, 1), (163, 1), (317, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p107 (.cons p163 (.cons p317 .nil)))))) (by decide +kernel)
private theorem row20848 : Covered 20848 20849 :=
  one (certified_pair (j:=20848) (d:=225) p6955226177 p6955226627 (by decide +kernel))
private theorem p6955893353 : Nat.Prime 6955893353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (83, 1), (149, 1), (167, 1), (421, 1)]) (.cons p2 (.cons p83 (.cons p149 (.cons p167 (.cons p421 .nil))))) (by decide +kernel)
private theorem p16273 : Nat.Prime 16273 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p6955893851 : Nat.Prime 6955893851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (83, 1), (103, 1), (16273, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p103 (.cons p16273 .nil))))) (by decide +kernel)
private theorem row20849 : Covered 20849 20850 :=
  one (certified_pair (j:=20849) (d:=249) p6955893353 p6955893851 (by decide +kernel))
private theorem p4459333 : Nat.Prime 4459333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (107, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p107 (.cons p151 .nil))))) (by decide +kernel)
private theorem p44593331 : Nat.Prime 44593331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4459333, 1)]) (.cons p2 (.cons p5 (.cons p4459333 .nil))) (by decide +kernel)
private theorem p6956559637 : Nat.Prime 6956559637 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (44593331, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p44593331 .nil)))) (by decide +kernel)
private theorem p5227 : Nat.Prime 5227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6956562031 : Nat.Prime 6956562031 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (37, 1), (109, 1), (5227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p109 (.cons p5227 .nil))))))) (by decide +kernel)
private theorem row20850 : Covered 20850 20851 :=
  one (certified_pair (j:=20850) (d:=1197) p6956559637 p6956562031 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p17981 : Nat.Prime 17981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p359621 : Nat.Prime 359621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17981, 1)]) (.cons p2 (.cons p5 (.cons p17981 .nil))) (by decide +kernel)
private theorem p6957227867 : Nat.Prime 6957227867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (569, 1), (359621, 1)]) (.cons p2 (.cons p17 (.cons p569 (.cons p359621 .nil)))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11483 : Nat.Prime 11483 :=
  certified_prime (a:=2) (f:=[(2, 1), (5741, 1)]) (.cons p2 (.cons p5741 .nil)) (by decide +kernel)
private theorem p45771239 : Nat.Prime 45771239 :=
  certified_prime (a:=13) (f:=[(2, 1), (1993, 1), (11483, 1)]) (.cons p2 (.cons p1993 (.cons p11483 .nil))) (by decide +kernel)
private theorem p6957228329 : Nat.Prime 6957228329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (45771239, 1)]) (.cons p2 (.cons p19 (.cons p45771239 .nil))) (by decide +kernel)
private theorem row20851 : Covered 20851 20852 :=
  one (certified_pair (j:=20851) (d:=231) p6957227867 p6957228329 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p6957895187 : Nat.Prime 6957895187 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 2), (23, 1), (433, 1), (2887, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p433 (.cons p2887 .nil))))) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p756293 : Nat.Prime 756293 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (2663, 1)]) (.cons p2 (.cons p71 (.cons p2663 .nil))) (by decide +kernel)
private theorem p6957895601 : Nat.Prime 6957895601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (23, 1), (756293, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p756293 .nil)))) (by decide +kernel)
private theorem row20852 : Covered 20852 20853 :=
  one (certified_pair (j:=20852) (d:=207) p6957895187 p6957895601 (by decide +kernel))
private theorem p29023 : Nat.Prime 29023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p691 .nil)))) (by decide +kernel)
private theorem p870691 : Nat.Prime 870691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29023 .nil)))) (by decide +kernel)
private theorem p6958562473 : Nat.Prime 6958562473 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 3), (37, 1), (870691, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p870691 .nil)))) (by decide +kernel)
private theorem p38377 : Nat.Prime 38377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p153509 : Nat.Prime 153509 :=
  certified_prime (a:=2) (f:=[(2, 2), (38377, 1)]) (.cons p2 (.cons p38377 .nil)) (by decide +kernel)
private theorem p6958562971 : Nat.Prime 6958562971 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1511, 1), (153509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1511 (.cons p153509 .nil))))) (by decide +kernel)
private theorem row20853 : Covered 20853 20854 :=
  one (certified_pair (j:=20853) (d:=249) p6958562473 p6958562971 (by decide +kernel))
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p6959229707 : Nat.Prime 6959229707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (13, 2), (1229, 1), (1523, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p1229 (.cons p1523 .nil))))) (by decide +kernel)
private theorem p277747 : Nat.Prime 277747 :=
  certified_prime (a:=28) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p389 .nil))))) (by decide +kernel)
private theorem p4999447 : Nat.Prime 4999447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (277747, 1)]) (.cons p2 (.cons p3 (.cons p277747 .nil))) (by decide +kernel)
private theorem p29996683 : Nat.Prime 29996683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4999447, 1)]) (.cons p2 (.cons p3 (.cons p4999447 .nil))) (by decide +kernel)
private theorem p6959230457 : Nat.Prime 6959230457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (29996683, 1)]) (.cons p2 (.cons p29 (.cons p29996683 .nil))) (by decide +kernel)
private theorem row20854 : Covered 20854 20855 :=
  one (certified_pair (j:=20854) (d:=375) p6959229707 p6959230457 (by decide +kernel))
private theorem p63913 : Nat.Prime 63913 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p2663 .nil))) (by decide +kernel)
private theorem p255653 : Nat.Prime 255653 :=
  certified_prime (a:=2) (f:=[(2, 2), (63913, 1)]) (.cons p2 (.cons p63913 .nil)) (by decide +kernel)
private theorem p1739974319 : Nat.Prime 1739974319 :=
  certified_prime (a:=13) (f:=[(2, 1), (41, 1), (83, 1), (255653, 1)]) (.cons p2 (.cons p41 (.cons p83 (.cons p255653 .nil)))) (by decide +kernel)
private theorem p3479948639 : Nat.Prime 3479948639 :=
  certified_prime (a:=13) (f:=[(2, 1), (1739974319, 1)]) (.cons p2 (.cons p1739974319 .nil)) (by decide +kernel)
private theorem p6959897279 : Nat.Prime 6959897279 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3479948639, 1)]) (.cons p2 (.cons p3479948639 .nil)) (by decide +kernel)
private theorem p56128207 : Nat.Prime 56128207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 2), (1181, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1181 .nil)))) (by decide +kernel)
private theorem p6959897669 : Nat.Prime 6959897669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (56128207, 1)]) (.cons p2 (.cons p31 (.cons p56128207 .nil))) (by decide +kernel)
private theorem row20855 : Covered 20855 20856 :=
  one (certified_pair (j:=20855) (d:=195) p6959897279 p6959897669 (by decide +kernel))
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p6547 : Nat.Prime 6547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p26189 : Nat.Prime 26189 :=
  certified_prime (a:=2) (f:=[(2, 2), (6547, 1)]) (.cons p2 (.cons p6547 .nil)) (by decide +kernel)
private theorem p6960564799 : Nat.Prime 6960564799 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (4027, 1), (26189, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4027 (.cons p26189 .nil))))) (by decide +kernel)
private theorem p7533079 : Nat.Prime 7533079 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (2677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p2677 .nil))))) (by decide +kernel)
private theorem p6960564997 : Nat.Prime 6960564997 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (7533079, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p7533079 .nil))))) (by decide +kernel)
private theorem row20856 : Covered 20856 20857 :=
  one (certified_pair (j:=20856) (d:=99) p6960564799 p6960564997 (by decide +kernel))
private theorem p20857 : Nat.Prime 20857 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6961232321 : Nat.Prime 6961232321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (149, 1), (20857, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p149 (.cons p20857 .nil))))) (by decide +kernel)
private theorem p10429 : Nat.Prime 10429 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p204742129 : Nat.Prime 204742129 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (409, 1), (10429, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p10429 .nil)))) (by decide +kernel)
private theorem p6961232387 : Nat.Prime 6961232387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (204742129, 1)]) (.cons p2 (.cons p17 (.cons p204742129 .nil))) (by decide +kernel)
private theorem row20857 : Covered 20857 20858 :=
  one (certified_pair (j:=20857) (d:=33) p6961232321 p6961232387 (by decide +kernel))
private theorem p189491 : Nat.Prime 189491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (2707, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2707 .nil)))) (by decide +kernel)
private theorem p6961899341 : Nat.Prime 6961899341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (167, 1), (189491, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p167 (.cons p189491 .nil))))) (by decide +kernel)
private theorem p116447 : Nat.Prime 116447 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (67, 1), (79, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6961900343 : Nat.Prime 6961900343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (167, 1), (179, 1), (116447, 1)]) (.cons p2 (.cons p167 (.cons p179 (.cons p116447 .nil)))) (by decide +kernel)
private theorem row20858 : Covered 20858 20859 :=
  one (certified_pair (j:=20858) (d:=501) p6961899341 p6961900343 (by decide +kernel))
private theorem p141931 : Nat.Prime 141931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p83 .nil))))) (by decide +kernel)
private theorem p6962567137 : Nat.Prime 6962567137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (73, 1), (141931, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p141931 .nil))))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p89263687 : Nat.Prime 89263687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2393, 1), (6217, 1)]) (.cons p2 (.cons p3 (.cons p2393 (.cons p6217 .nil)))) (by decide +kernel)
private theorem p6962567587 : Nat.Prime 6962567587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (89263687, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p89263687 .nil)))) (by decide +kernel)
private theorem row20859 : Covered 20859 20860 :=
  one (certified_pair (j:=20859) (d:=225) p6962567137 p6962567587 (by decide +kernel))
private theorem p81013 : Nat.Prime 81013 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (43, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p157 .nil)))) (by decide +kernel)
private theorem p1296209 : Nat.Prime 1296209 :=
  certified_prime (a:=3) (f:=[(2, 4), (81013, 1)]) (.cons p2 (.cons p81013 .nil)) (by decide +kernel)
private theorem p6963234749 : Nat.Prime 6963234749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (79, 1), (1296209, 1)]) (.cons p2 (.cons p17 (.cons p79 (.cons p1296209 .nil)))) (by decide +kernel)
private theorem p873461 : Nat.Prime 873461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (17, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p367 .nil))))) (by decide +kernel)
private theorem p1746923 : Nat.Prime 1746923 :=
  certified_prime (a:=2) (f:=[(2, 1), (873461, 1)]) (.cons p2 (.cons p873461 .nil)) (by decide +kernel)
private theorem p6963235079 : Nat.Prime 6963235079 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (1993, 1), (1746923, 1)]) (.cons p2 (.cons p1993 (.cons p1746923 .nil))) (by decide +kernel)
private theorem row20860 : Covered 20860 20861 :=
  one (certified_pair (j:=20860) (d:=165) p6963234749 p6963235079 (by decide +kernel))
private theorem p41521 : Nat.Prime 41521 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 .nil)))) (by decide +kernel)
private theorem p3481951061 : Nat.Prime 3481951061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (599, 1), (41521, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p599 (.cons p41521 .nil))))) (by decide +kernel)
private theorem p6963902123 : Nat.Prime 6963902123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3481951061, 1)]) (.cons p2 (.cons p3481951061 .nil)) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p975883 : Nat.Prime 975883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (3967, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3967 .nil)))) (by decide +kernel)
private theorem p3903533 : Nat.Prime 3903533 :=
  certified_prime (a:=2) (f:=[(2, 2), (975883, 1)]) (.cons p2 (.cons p975883 .nil)) (by decide +kernel)
private theorem p6963902873 : Nat.Prime 6963902873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (223, 1), (3903533, 1)]) (.cons p2 (.cons p223 (.cons p3903533 .nil))) (by decide +kernel)
private theorem row20861 : Covered 20861 20862 :=
  one (certified_pair (j:=20861) (d:=375) p6963902123 p6963902873 (by decide +kernel))
private theorem p8793649 : Nat.Prime 8793649 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (79, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p773 .nil)))) (by decide +kernel)
private theorem p6964570009 : Nat.Prime 6964570009 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (8793649, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8793649 .nil)))) (by decide +kernel)
private theorem p432797 : Nat.Prime 432797 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p7790347 : Nat.Prime 7790347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (432797, 1)]) (.cons p2 (.cons p3 (.cons p432797 .nil))) (by decide +kernel)
private theorem p6964570219 : Nat.Prime 6964570219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (149, 1), (7790347, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p7790347 .nil)))) (by decide +kernel)
private theorem row20862 : Covered 20862 20863 :=
  one (certified_pair (j:=20862) (d:=105) p6964570009 p6964570219 (by decide +kernel))
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p82207 : Nat.Prime 82207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4567, 1)]) (.cons p2 (.cons p3 (.cons p4567 .nil))) (by decide +kernel)
private theorem p2301797 : Nat.Prime 2301797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (82207, 1)]) (.cons p2 (.cons p7 (.cons p82207 .nil))) (by decide +kernel)
private theorem p6965237723 : Nat.Prime 6965237723 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (89, 1), (2301797, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p2301797 .nil)))) (by decide +kernel)
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p483697 : Nat.Prime 483697 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (3359, 1)]) (.cons p2 (.cons p3 (.cons p3359 .nil))) (by decide +kernel)
private theorem p8706547 : Nat.Prime 8706547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (483697, 1)]) (.cons p2 (.cons p3 (.cons p483697 .nil))) (by decide +kernel)
private theorem p34826189 : Nat.Prime 34826189 :=
  certified_prime (a:=2) (f:=[(2, 2), (8706547, 1)]) (.cons p2 (.cons p8706547 .nil)) (by decide +kernel)
private theorem p6965237801 : Nat.Prime 6965237801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (34826189, 1)]) (.cons p2 (.cons p5 (.cons p34826189 .nil))) (by decide +kernel)
private theorem row20863 : Covered 20863 20864 :=
  one (certified_pair (j:=20863) (d:=39) p6965237723 p6965237801 (by decide +kernel))
private theorem p507719 : Nat.Prime 507719 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (31, 1), (431, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p431 .nil)))) (by decide +kernel)
private theorem p10154381 : Nat.Prime 10154381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (507719, 1)]) (.cons p2 (.cons p5 (.cons p507719 .nil))) (by decide +kernel)
private theorem p6965905367 : Nat.Prime 6965905367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 3), (10154381, 1)]) (.cons p2 (.cons p7 (.cons p10154381 .nil))) (by decide +kernel)
private theorem p191119 : Nat.Prime 191119 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (53, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p601 .nil)))) (by decide +kernel)
private theorem p51219893 : Nat.Prime 51219893 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (191119, 1)]) (.cons p2 (.cons p67 (.cons p191119 .nil))) (by decide +kernel)
private theorem p102439787 : Nat.Prime 102439787 :=
  certified_prime (a:=2) (f:=[(2, 1), (51219893, 1)]) (.cons p2 (.cons p51219893 .nil)) (by decide +kernel)
private theorem p6965905517 : Nat.Prime 6965905517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (102439787, 1)]) (.cons p2 (.cons p17 (.cons p102439787 .nil))) (by decide +kernel)
private theorem row20864 : Covered 20864 20865 :=
  one (certified_pair (j:=20864) (d:=75) p6965905367 p6965905517 (by decide +kernel))
private theorem p16981 : Nat.Prime 16981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 .nil)))) (by decide +kernel)
private theorem p475469 : Nat.Prime 475469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (16981, 1)]) (.cons p2 (.cons p7 (.cons p16981 .nil))) (by decide +kernel)
private theorem p6966571789 : Nat.Prime 6966571789 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (37, 1), (475469, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p475469 .nil))))) (by decide +kernel)
private theorem p274361 : Nat.Prime 274361 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 3)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1161095753 : Nat.Prime 1161095753 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 2), (274361, 1)]) (.cons p2 (.cons p23 (.cons p274361 .nil))) (by decide +kernel)
private theorem p6966574519 : Nat.Prime 6966574519 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1161095753, 1)]) (.cons p2 (.cons p3 (.cons p1161095753 .nil))) (by decide +kernel)
private theorem row20865 : Covered 20865 20866 :=
  one (certified_pair (j:=20865) (d:=1365) p6966571789 p6966574519 (by decide +kernel))
private theorem p15101 : Nat.Prime 15101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p5375957 : Nat.Prime 5375957 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (15101, 1)]) (.cons p2 (.cons p89 (.cons p15101 .nil))) (by decide +kernel)
private theorem p96767227 : Nat.Prime 96767227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5375957, 1)]) (.cons p2 (.cons p3 (.cons p5375957 .nil))) (by decide +kernel)
private theorem p1741810087 : Nat.Prime 1741810087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (96767227, 1)]) (.cons p2 (.cons p3 (.cons p96767227 .nil))) (by decide +kernel)
private theorem p6967240349 : Nat.Prime 6967240349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1741810087, 1)]) (.cons p2 (.cons p1741810087 .nil)) (by decide +kernel)
private theorem p17299 : Nat.Prime 17299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 2)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p18307 : Nat.Prime 18307 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 4), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p6967241447 : Nat.Prime 6967241447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (17299, 1), (18307, 1)]) (.cons p2 (.cons p11 (.cons p17299 (.cons p18307 .nil)))) (by decide +kernel)
private theorem row20866 : Covered 20866 20867 :=
  one (certified_pair (j:=20866) (d:=549) p6967240349 p6967241447 (by decide +kernel))
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p6967908599 : Nat.Prime 6967908599 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (43, 1), (83, 1), (3769, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p43 (.cons p83 (.cons p3769 .nil)))))) (by decide +kernel)
private theorem p111751 : Nat.Prime 111751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p670507 : Nat.Prime 670507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (111751, 1)]) (.cons p2 (.cons p3 (.cons p111751 .nil))) (by decide +kernel)
private theorem p1741977187 : Nat.Prime 1741977187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (433, 1), (670507, 1)]) (.cons p2 (.cons p3 (.cons p433 (.cons p670507 .nil)))) (by decide +kernel)
private theorem p6967908749 : Nat.Prime 6967908749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1741977187, 1)]) (.cons p2 (.cons p1741977187 .nil)) (by decide +kernel)
private theorem row20867 : Covered 20867 20868 :=
  one (certified_pair (j:=20867) (d:=75) p6967908599 p6967908749 (by decide +kernel))
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p269723 : Nat.Prime 269723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (7933, 1)]) (.cons p2 (.cons p17 (.cons p7933 .nil))) (by decide +kernel)
private theorem p539447 : Nat.Prime 539447 :=
  certified_prime (a:=5) (f:=[(2, 1), (269723, 1)]) (.cons p2 (.cons p269723 .nil)) (by decide +kernel)
private theorem p6968576347 : Nat.Prime 6968576347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (2153, 1), (539447, 1)]) (.cons p2 (.cons p3 (.cons p2153 (.cons p539447 .nil)))) (by decide +kernel)
private theorem p394507 : Nat.Prime 394507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p101 .nil))))) (by decide +kernel)
private theorem p1578029 : Nat.Prime 1578029 :=
  certified_prime (a:=2) (f:=[(2, 2), (394507, 1)]) (.cons p2 (.cons p394507 .nil)) (by decide +kernel)
private theorem p12624233 : Nat.Prime 12624233 :=
  certified_prime (a:=3) (f:=[(2, 3), (1578029, 1)]) (.cons p2 (.cons p1578029 .nil)) (by decide +kernel)
private theorem p6968576617 : Nat.Prime 6968576617 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (23, 1), (12624233, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p12624233 .nil)))) (by decide +kernel)
private theorem row20868 : Covered 20868 20869 :=
  one (certified_pair (j:=20868) (d:=135) p6968576347 p6968576617 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p6969244031 : Nat.Prime 6969244031 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (23, 1), (479, 1), (1291, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p479 (.cons p1291 .nil)))))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p17851 : Nat.Prime 17851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p6969244613 : Nat.Prime 6969244613 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (19, 1), (467, 1), (17851, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p467 (.cons p17851 .nil))))) (by decide +kernel)
private theorem row20869 : Covered 20869 20870 :=
  one (certified_pair (j:=20869) (d:=291) p6969244031 p6969244613 (by decide +kernel))
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p6969911681 : Nat.Prime 6969911681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (5, 1), (2411, 1), (4517, 1)]) (.cons p2 (.cons p5 (.cons p2411 (.cons p4517 .nil)))) (by decide +kernel)
private theorem p54163 : Nat.Prime 54163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p5741279 : Nat.Prime 5741279 :=
  certified_prime (a:=11) (f:=[(2, 1), (53, 1), (54163, 1)]) (.cons p2 (.cons p53 (.cons p54163 .nil))) (by decide +kernel)
private theorem p6969912707 : Nat.Prime 6969912707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (607, 1), (5741279, 1)]) (.cons p2 (.cons p607 (.cons p5741279 .nil))) (by decide +kernel)
private theorem row20870 : Covered 20870 20871 :=
  one (certified_pair (j:=20870) (d:=513) p6969911681 p6969912707 (by decide +kernel))
private theorem p6970579549 : Nat.Prime 6970579549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (29, 1), (229, 1), (3803, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p229 (.cons p3803 .nil)))))) (by decide +kernel)
private theorem p156151 : Nat.Prime 156151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p347 .nil)))) (by decide +kernel)
private theorem p1161763441 : Nat.Prime 1161763441 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (31, 1), (156151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p156151 .nil))))) (by decide +kernel)
private theorem p6970580647 : Nat.Prime 6970580647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1161763441, 1)]) (.cons p2 (.cons p3 (.cons p1161763441 .nil))) (by decide +kernel)
private theorem row20871 : Covered 20871 20872 :=
  one (certified_pair (j:=20871) (d:=549) p6970579549 p6970580647 (by decide +kernel))
private theorem p15024241 : Nat.Prime 15024241 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p271 .nil)))))) (by decide +kernel)
private theorem p3485623913 : Nat.Prime 3485623913 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (15024241, 1)]) (.cons p2 (.cons p29 (.cons p15024241 .nil))) (by decide +kernel)
private theorem p6971247827 : Nat.Prime 6971247827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3485623913, 1)]) (.cons p2 (.cons p3485623913 .nil)) (by decide +kernel)
private theorem p7921873 : Nat.Prime 7921873 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (29, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p271 .nil))))) (by decide +kernel)
private theorem p6971248241 : Nat.Prime 6971248241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (7921873, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7921873 .nil)))) (by decide +kernel)
private theorem row20872 : Covered 20872 20873 :=
  one (certified_pair (j:=20872) (d:=207) p6971247827 p6971248241 (by decide +kernel))
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p9817 : Nat.Prime 9817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p6971915597 : Nat.Prime 6971915597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 1), (4129, 1), (9817, 1)]) (.cons p2 (.cons p43 (.cons p4129 (.cons p9817 .nil)))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p38307233 : Nat.Prime 38307233 :=
  certified_prime (a:=3) (f:=[(2, 5), (499, 1), (2399, 1)]) (.cons p2 (.cons p499 (.cons p2399 .nil))) (by decide +kernel)
private theorem p6971916407 : Nat.Prime 6971916407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (38307233, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p38307233 .nil)))) (by decide +kernel)
private theorem row20873 : Covered 20873 20874 :=
  one (certified_pair (j:=20873) (d:=405) p6971915597 p6971916407 (by decide +kernel))
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p6972583993 : Nat.Prime 6972583993 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 3), (3, 1), (11, 1), (37, 1), (131, 1), (5449, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p131 (.cons p5449 .nil)))))) (by decide +kernel)
private theorem p13399 : Nat.Prime 13399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p562759 : Nat.Prime 562759 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (7, 1), (13399, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13399 .nil)))) (by decide +kernel)
private theorem p6972584011 : Nat.Prime 6972584011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (59, 1), (562759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p562759 .nil)))))) (by decide +kernel)
private theorem row20874 : Covered 20874 20875 :=
  one (certified_pair (j:=20874) (d:=9) p6972583993 p6972584011 (by decide +kernel))
private theorem p54493 : Nat.Prime 54493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p239 .nil)))) (by decide +kernel)
private theorem p6973251239 : Nat.Prime 6973251239 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (109, 1), (587, 1), (54493, 1)]) (.cons p2 (.cons p109 (.cons p587 (.cons p54493 .nil)))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p1743313207 : Nat.Prime 1743313207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (1289, 1), (4253, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1289 (.cons p4253 .nil))))) (by decide +kernel)
private theorem p6973252829 : Nat.Prime 6973252829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1743313207, 1)]) (.cons p2 (.cons p1743313207 .nil)) (by decide +kernel)
private theorem row20875 : Covered 20875 20876 :=
  one (certified_pair (j:=20875) (d:=795) p6973251239 p6973252829 (by decide +kernel))
private theorem p10457 : Nat.Prime 10457 :=
  certified_prime (a:=3) (f:=[(2, 3), (1307, 1)]) (.cons p2 (.cons p1307 .nil)) (by decide +kernel)
private theorem p6947 : Nat.Prime 6947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p23 (.cons p151 .nil))) (by decide +kernel)
private theorem p333457 : Nat.Prime 333457 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (6947, 1)]) (.cons p2 (.cons p3 (.cons p6947 .nil))) (by decide +kernel)
private theorem p6973919699 : Nat.Prime 6973919699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (10457, 1), (333457, 1)]) (.cons p2 (.cons p10457 (.cons p333457 .nil))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p232961 : Nat.Prime 232961 :=
  certified_prime (a:=12) (f:=[(2, 9), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6973920497 : Nat.Prime 6973920497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (1871, 1), (232961, 1)]) (.cons p2 (.cons p1871 (.cons p232961 .nil))) (by decide +kernel)
private theorem row20876 : Covered 20876 20877 :=
  one (certified_pair (j:=20876) (d:=399) p6973919699 p6973920497 (by decide +kernel))
private theorem p6974587201 : Nat.Prime 6974587201 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 6), (3, 1), (5, 2), (7, 1), (251, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p251 (.cons p827 .nil)))))) (by decide +kernel)
private theorem p146273 : Nat.Prime 146273 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (653, 1)]) (.cons p2 (.cons p7 (.cons p653 .nil))) (by decide +kernel)
private theorem p6974589187 : Nat.Prime 6974589187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (883, 1), (146273, 1)]) (.cons p2 (.cons p3 (.cons p883 (.cons p146273 .nil)))) (by decide +kernel)
private theorem row20877 : Covered 20877 20878 :=
  one (certified_pair (j:=20877) (d:=993) p6974587201 p6974589187 (by decide +kernel))
private theorem p12781 : Nat.Prime 12781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p68219 : Nat.Prime 68219 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1483, 1)]) (.cons p2 (.cons p23 (.cons p1483 .nil))) (by decide +kernel)
private theorem p6975256313 : Nat.Prime 6975256313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (12781, 1), (68219, 1)]) (.cons p2 (.cons p12781 (.cons p68219 .nil))) (by decide +kernel)
private theorem p6975256331 : Nat.Prime 6975256331 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (53, 1), (337, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p337 (.cons p797 .nil)))))) (by decide +kernel)
private theorem row20878 : Covered 20878 20879 :=
  one (certified_pair (j:=20878) (d:=9) p6975256313 p6975256331 (by decide +kernel))
private theorem p17137 : Nat.Prime 17137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6975924317 : Nat.Prime 6975924317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (149, 1), (683, 1), (17137, 1)]) (.cons p2 (.cons p149 (.cons p683 (.cons p17137 .nil)))) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p10099 : Nat.Prime 10099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6975924647 : Nat.Prime 6975924647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (137, 1), (2521, 1), (10099, 1)]) (.cons p2 (.cons p137 (.cons p2521 (.cons p10099 .nil)))) (by decide +kernel)
private theorem row20879 : Covered 20879 20880 :=
  one (certified_pair (j:=20879) (d:=165) p6975924317 p6975924647 (by decide +kernel))
private theorem p8233 : Nat.Prime 8233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p32933 : Nat.Prime 32933 :=
  certified_prime (a:=2) (f:=[(2, 2), (8233, 1)]) (.cons p2 (.cons p8233 .nil)) (by decide +kernel)
private theorem p6976592587 : Nat.Prime 6976592587 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (3923, 1), (32933, 1)]) (.cons p2 (.cons p3 (.cons p3923 (.cons p32933 .nil)))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p6976592761 : Nat.Prime 6976592761 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (23, 1), (1033, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1033 (.cons p2447 .nil)))))) (by decide +kernel)
private theorem row20880 : Covered 20880 20881 :=
  one (certified_pair (j:=20880) (d:=87) p6976592587 p6976592761 (by decide +kernel))
private theorem p161093 : Nat.Prime 161093 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p103 .nil)))) (by decide +kernel)
private theorem p3488630009 : Nat.Prime 3488630009 :=
  certified_prime (a:=3) (f:=[(2, 3), (2707, 1), (161093, 1)]) (.cons p2 (.cons p2707 (.cons p161093 .nil))) (by decide +kernel)
private theorem p6977260019 : Nat.Prime 6977260019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3488630009, 1)]) (.cons p2 (.cons p3488630009 .nil)) (by decide +kernel)
private theorem p13613 : Nat.Prime 13613 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (83, 1)]) (.cons p2 (.cons p41 (.cons p83 .nil))) (by decide +kernel)
private theorem p22951519 : Nat.Prime 22951519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (281, 1), (13613, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p13613 .nil)))) (by decide +kernel)
private theorem p6977261777 : Nat.Prime 6977261777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (22951519, 1)]) (.cons p2 (.cons p19 (.cons p22951519 .nil))) (by decide +kernel)
private theorem row20881 : Covered 20881 20882 :=
  one (certified_pair (j:=20881) (d:=879) p6977260019 p6977261777 (by decide +kernel))
private theorem p10414819 : Nat.Prime 10414819 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 4), (53, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1213 .nil)))) (by decide +kernel)
private theorem p6977928731 : Nat.Prime 6977928731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (67, 1), (10414819, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p10414819 .nil)))) (by decide +kernel)
private theorem p30781 : Nat.Prime 30781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6977929577 : Nat.Prime 6977929577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (43, 1), (659, 1), (30781, 1)]) (.cons p2 (.cons p43 (.cons p659 (.cons p30781 .nil)))) (by decide +kernel)
private theorem row20882 : Covered 20882 20883 :=
  one (certified_pair (j:=20882) (d:=423) p6977928731 p6977929577 (by decide +kernel))
private theorem p4903 : Nat.Prime 4903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p6978596797 : Nat.Prime 6978596797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (23, 1), (191, 1), (4903, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p191 (.cons p4903 .nil))))) (by decide +kernel)
private theorem p21945277 : Nat.Prime 21945277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (317, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p317 (.cons p641 .nil)))) (by decide +kernel)
private theorem p6978598087 : Nat.Prime 6978598087 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (21945277, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p21945277 .nil)))) (by decide +kernel)
private theorem row20883 : Covered 20883 20884 :=
  one (certified_pair (j:=20883) (d:=645) p6978596797 p6978598087 (by decide +kernel))
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p6979265201 : Nat.Prime 6979265201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (3067, 1), (5689, 1)]) (.cons p2 (.cons p5 (.cons p3067 (.cons p5689 .nil)))) (by decide +kernel)
private theorem p8172443 : Nat.Prime 8172443 :=
  certified_prime (a:=2) (f:=[(2, 1), (433, 1), (9437, 1)]) (.cons p2 (.cons p433 (.cons p9437 .nil))) (by decide +kernel)
private theorem p6979266323 : Nat.Prime 6979266323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (61, 1), (8172443, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p8172443 .nil)))) (by decide +kernel)
private theorem row20884 : Covered 20884 20885 :=
  one (certified_pair (j:=20884) (d:=561) p6979265201 p6979266323 (by decide +kernel))
private theorem p2329751 : Nat.Prime 2329751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (9319, 1)]) (.cons p2 (.cons p5 (.cons p9319 .nil))) (by decide +kernel)
private theorem p6979933997 : Nat.Prime 6979933997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (107, 1), (2329751, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p2329751 .nil)))) (by decide +kernel)
private theorem p78347 : Nat.Prime 78347 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (911, 1)]) (.cons p2 (.cons p43 (.cons p911 .nil))) (by decide +kernel)
private theorem p6979934231 : Nat.Prime 6979934231 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (59, 1), (151, 1), (78347, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p151 (.cons p78347 .nil))))) (by decide +kernel)
private theorem row20885 : Covered 20885 20886 :=
  one (certified_pair (j:=20885) (d:=117) p6979933997 p6979934231 (by decide +kernel))
private theorem p11731 : Nat.Prime 11731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p15109529 : Nat.Prime 15109529 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1), (11731, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p11731 .nil)))) (by decide +kernel)
private theorem p6980602399 : Nat.Prime 6980602399 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (15109529, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p15109529 .nil))))) (by decide +kernel)
private theorem p219433 : Nat.Prime 219433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (41, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p223 .nil)))) (by decide +kernel)
private theorem p6980602597 : Nat.Prime 6980602597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (241, 1), (219433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p241 (.cons p219433 .nil))))) (by decide +kernel)
private theorem row20886 : Covered 20886 20887 :=
  one (certified_pair (j:=20886) (d:=99) p6980602399 p6980602597 (by decide +kernel))
private theorem p6981270809 : Nat.Prime 6981270809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (97, 1), (1093, 1), (8231, 1)]) (.cons p2 (.cons p97 (.cons p1093 (.cons p8231 .nil)))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p1138127 : Nat.Prime 1138127 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (4703, 1)]) (.cons p2 (.cons p11 (.cons p4703 .nil))) (by decide +kernel)
private theorem p6981271019 : Nat.Prime 6981271019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3067, 1), (1138127, 1)]) (.cons p2 (.cons p3067 (.cons p1138127 .nil))) (by decide +kernel)
private theorem row20887 : Covered 20887 20888 :=
  one (certified_pair (j:=20887) (d:=105) p6981270809 p6981271019 (by decide +kernel))
private theorem p6981939203 : Nat.Prime 6981939203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (23, 1), (967, 1), (1319, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p967 (.cons p1319 .nil)))))) (by decide +kernel)
private theorem p21818561 : Nat.Prime 21818561 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (41, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p6981939521 : Nat.Prime 6981939521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (21818561, 1)]) (.cons p2 (.cons p5 (.cons p21818561 .nil))) (by decide +kernel)
private theorem row20888 : Covered 20888 20889 :=
  one (certified_pair (j:=20888) (d:=159) p6981939203 p6981939521 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p290941993 : Nat.Prime 290941993 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (211, 1), (1741, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p211 (.cons p1741 .nil))))) (by decide +kernel)
private theorem p6982607833 : Nat.Prime 6982607833 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (290941993, 1)]) (.cons p2 (.cons p3 (.cons p290941993 .nil))) (by decide +kernel)
private theorem p6982607851 : Nat.Prime 6982607851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (131, 1), (269, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p269 (.cons p1321 .nil)))))) (by decide +kernel)
private theorem row20889 : Covered 20889 20890 :=
  one (certified_pair (j:=20889) (d:=9) p6982607833 p6982607851 (by decide +kernel))
private theorem p12713 : Nat.Prime 12713 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (227, 1)]) (.cons p2 (.cons p7 (.cons p227 .nil))) (by decide +kernel)
private theorem p6983276327 : Nat.Prime 6983276327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (37, 1), (571, 1), (12713, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p571 (.cons p12713 .nil))))) (by decide +kernel)
private theorem p6983276381 : Nat.Prime 6983276381 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (31, 1), (83, 1), (97, 1), (1399, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p83 (.cons p97 (.cons p1399 .nil)))))) (by decide +kernel)
private theorem row20890 : Covered 20890 20891 :=
  one (certified_pair (j:=20890) (d:=27) p6983276327 p6983276381 (by decide +kernel))
private theorem p317452039 : Nat.Prime 317452039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (131, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p131 (.cons p733 .nil)))))) (by decide +kernel)
private theorem p6983944859 : Nat.Prime 6983944859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (317452039, 1)]) (.cons p2 (.cons p11 (.cons p317452039 .nil))) (by decide +kernel)
private theorem p671017 : Nat.Prime 671017 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (73, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p383 .nil)))) (by decide +kernel)
private theorem p6983944937 : Nat.Prime 6983944937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1301, 1), (671017, 1)]) (.cons p2 (.cons p1301 (.cons p671017 .nil))) (by decide +kernel)
private theorem row20891 : Covered 20891 20892 :=
  one (certified_pair (j:=20891) (d:=39) p6983944859 p6983944937 (by decide +kernel))
private theorem p9661 : Nat.Prime 9661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p6984613171 : Nat.Prime 6984613171 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (29, 1), (277, 1), (9661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p277 (.cons p9661 .nil)))))) (by decide +kernel)
private theorem p20787541 : Nat.Prime 20787541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (199, 1), (1741, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 (.cons p1741 .nil))))) (by decide +kernel)
private theorem p6984613777 : Nat.Prime 6984613777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (20787541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p20787541 .nil)))) (by decide +kernel)
private theorem row20892 : Covered 20892 20893 :=
  one (certified_pair (j:=20892) (d:=303) p6984613171 p6984613777 (by decide +kernel))
private theorem p36764641 : Nat.Prime 36764641 :=
  certified_prime (a:=37) (f:=[(2, 5), (3, 2), (5, 1), (11, 2), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p211 .nil))))) (by decide +kernel)
private theorem p6985281791 : Nat.Prime 6985281791 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (36764641, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p36764641 .nil)))) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p1746320593 : Nat.Prime 1746320593 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5557, 1), (6547, 1)]) (.cons p2 (.cons p3 (.cons p5557 (.cons p6547 .nil)))) (by decide +kernel)
private theorem p6985282373 : Nat.Prime 6985282373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1746320593, 1)]) (.cons p2 (.cons p1746320593 .nil)) (by decide +kernel)
private theorem row20893 : Covered 20893 20894 :=
  one (certified_pair (j:=20893) (d:=291) p6985281791 p6985282373 (by decide +kernel))
private theorem p88993 : Nat.Prime 88993 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p139719011 : Nat.Prime 139719011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1), (88993, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p88993 .nil)))) (by decide +kernel)
private theorem p6985950551 : Nat.Prime 6985950551 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (139719011, 1)]) (.cons p2 (.cons p5 (.cons p139719011 .nil))) (by decide +kernel)
private theorem p8277193 : Nat.Prime 8277193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1493 .nil))))) (by decide +kernel)
private theorem p6985950893 : Nat.Prime 6985950893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (211, 1), (8277193, 1)]) (.cons p2 (.cons p211 (.cons p8277193 .nil))) (by decide +kernel)
private theorem row20894 : Covered 20894 20895 :=
  one (certified_pair (j:=20894) (d:=171) p6985950551 p6985950893 (by decide +kernel))
private theorem p2239301 : Nat.Prime 2239301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 2), (457, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p457 .nil)))) (by decide +kernel)
private theorem p6986619121 : Nat.Prime 6986619121 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (2239301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2239301 .nil))))) (by decide +kernel)
private theorem p105503 : Nat.Prime 105503 :=
  certified_prime (a:=10) (f:=[(2, 1), (17, 1), (29, 1), (107, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p107 .nil)))) (by decide +kernel)
private theorem p6986619667 : Nat.Prime 6986619667 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 2), (13, 1), (283, 1), (105503, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p283 (.cons p105503 .nil))))) (by decide +kernel)
private theorem row20895 : Covered 20895 20896 :=
  one (certified_pair (j:=20895) (d:=273) p6986619121 p6986619667 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p45659 : Nat.Prime 45659 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (617, 1)]) (.cons p2 (.cons p37 (.cons p617 .nil))) (by decide +kernel)
private theorem p6987288089 : Nat.Prime 6987288089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (37, 1), (47, 1), (45659, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p47 (.cons p45659 .nil))))) (by decide +kernel)
private theorem p6987288107 : Nat.Prime 6987288107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (97, 1), (107, 1), (409, 1), (823, 1)]) (.cons p2 (.cons p97 (.cons p107 (.cons p409 (.cons p823 .nil))))) (by decide +kernel)
private theorem row20896 : Covered 20896 20897 :=
  one (certified_pair (j:=20896) (d:=9) p6987288089 p6987288107 (by decide +kernel))
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p6987956429 : Nat.Prime 6987956429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (47, 1), (107, 1), (109, 1), (3187, 1)]) (.cons p2 (.cons p47 (.cons p107 (.cons p109 (.cons p3187 .nil))))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p6987957239 : Nat.Prime 6987957239 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (691, 1), (2113, 1), (2393, 1)]) (.cons p2 (.cons p691 (.cons p2113 (.cons p2393 .nil)))) (by decide +kernel)
private theorem row20897 : Covered 20897 20898 :=
  one (certified_pair (j:=20897) (d:=405) p6987956429 p6987957239 (by decide +kernel))
private theorem p62141 : Nat.Prime 62141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p239 .nil)))) (by decide +kernel)
private theorem p97064243 : Nat.Prime 97064243 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (71, 1), (62141, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p62141 .nil)))) (by decide +kernel)
private theorem p1164770917 : Nat.Prime 1164770917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (97064243, 1)]) (.cons p2 (.cons p3 (.cons p97064243 .nil))) (by decide +kernel)
private theorem p6988625503 : Nat.Prime 6988625503 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (1164770917, 1)]) (.cons p2 (.cons p3 (.cons p1164770917 .nil))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p6988625701 : Nat.Prime 6988625701 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (1039, 1), (3203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1039 (.cons p3203 .nil)))))) (by decide +kernel)
private theorem row20898 : Covered 20898 20899 :=
  one (certified_pair (j:=20898) (d:=99) p6988625503 p6988625701 (by decide +kernel))
private theorem p68501 : Nat.Prime 68501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 3), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p6989294033 : Nat.Prime 6989294033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (911, 1), (68501, 1)]) (.cons p2 (.cons p7 (.cons p911 (.cons p68501 .nil)))) (by decide +kernel)
private theorem p18049 : Nat.Prime 18049 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p698929477 : Nat.Prime 698929477 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (461, 1), (18049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p461 (.cons p18049 .nil))))) (by decide +kernel)
private theorem p6989294771 : Nat.Prime 6989294771 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (698929477, 1)]) (.cons p2 (.cons p5 (.cons p698929477 .nil))) (by decide +kernel)
private theorem row20899 : Covered 20899 20900 :=
  one (certified_pair (j:=20899) (d:=369) p6989294033 p6989294771 (by decide +kernel))
private theorem p25759 : Nat.Prime 25759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p10921817 : Nat.Prime 10921817 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (25759, 1)]) (.cons p2 (.cons p53 (.cons p25759 .nil))) (by decide +kernel)
private theorem p87374537 : Nat.Prime 87374537 :=
  certified_prime (a:=3) (f:=[(2, 3), (10921817, 1)]) (.cons p2 (.cons p10921817 .nil)) (by decide +kernel)
private theorem p6989962961 : Nat.Prime 6989962961 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (87374537, 1)]) (.cons p2 (.cons p5 (.cons p87374537 .nil))) (by decide +kernel)
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p11783 : Nat.Prime 11783 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p43 (.cons p137 .nil))) (by decide +kernel)
private theorem p1366829 : Nat.Prime 1366829 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (11783, 1)]) (.cons p2 (.cons p29 (.cons p11783 .nil))) (by decide +kernel)
private theorem p6989963507 : Nat.Prime 6989963507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2557, 1), (1366829, 1)]) (.cons p2 (.cons p2557 (.cons p1366829 .nil))) (by decide +kernel)
private theorem row20900 : Covered 20900 20901 :=
  one (certified_pair (j:=20900) (d:=273) p6989962961 p6989963507 (by decide +kernel))
private theorem p6990632017 : Nat.Prime 6990632017 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (1601, 1), (5351, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1601 (.cons p5351 .nil))))) (by decide +kernel)
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p40176047 : Nat.Prime 40176047 :=
  certified_prime (a:=5) (f:=[(2, 1), (2591, 1), (7753, 1)]) (.cons p2 (.cons p2591 (.cons p7753 .nil))) (by decide +kernel)
private theorem p6990632179 : Nat.Prime 6990632179 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (29, 1), (40176047, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p40176047 .nil)))) (by decide +kernel)
private theorem row20901 : Covered 20901 20902 :=
  one (certified_pair (j:=20901) (d:=81) p6990632017 p6990632179 (by decide +kernel))
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p10321 : Nat.Prime 10321 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p6991300907 : Nat.Prime 6991300907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (151, 1), (2243, 1), (10321, 1)]) (.cons p2 (.cons p151 (.cons p2243 (.cons p10321 .nil)))) (by decide +kernel)
private theorem p202529 : Nat.Prime 202529 :=
  certified_prime (a:=3) (f:=[(2, 5), (6329, 1)]) (.cons p2 (.cons p6329 .nil)) (by decide +kernel)
private theorem p6991301081 : Nat.Prime 6991301081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (863, 1), (202529, 1)]) (.cons p2 (.cons p5 (.cons p863 (.cons p202529 .nil)))) (by decide +kernel)
private theorem row20902 : Covered 20902 20903 :=
  one (certified_pair (j:=20902) (d:=87) p6991300907 p6991301081 (by decide +kernel))
private theorem p4969 : Nat.Prime 4969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p25127 : Nat.Prime 25127 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (739, 1)]) (.cons p2 (.cons p17 (.cons p739 .nil))) (by decide +kernel)
private theorem p351779 : Nat.Prime 351779 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (25127, 1)]) (.cons p2 (.cons p7 (.cons p25127 .nil))) (by decide +kernel)
private theorem p703559 : Nat.Prime 703559 :=
  certified_prime (a:=17) (f:=[(2, 1), (351779, 1)]) (.cons p2 (.cons p351779 .nil)) (by decide +kernel)
private theorem p6991969343 : Nat.Prime 6991969343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4969, 1), (703559, 1)]) (.cons p2 (.cons p4969 (.cons p703559 .nil))) (by decide +kernel)
private theorem p174799 : Nat.Prime 174799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (13, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p699197 : Nat.Prime 699197 :=
  certified_prime (a:=2) (f:=[(2, 2), (174799, 1)]) (.cons p2 (.cons p174799 .nil)) (by decide +kernel)
private theorem p13983941 : Nat.Prime 13983941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (699197, 1)]) (.cons p2 (.cons p5 (.cons p699197 .nil))) (by decide +kernel)
private theorem p6991970501 : Nat.Prime 6991970501 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 3), (13983941, 1)]) (.cons p2 (.cons p5 (.cons p13983941 .nil))) (by decide +kernel)
private theorem row20903 : Covered 20903 20904 :=
  one (certified_pair (j:=20903) (d:=579) p6991969343 p6991970501 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p14447 : Nat.Prime 14447 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (233, 1)]) (.cons p2 (.cons p31 (.cons p233 .nil))) (by decide +kernel)
private theorem p1165439491 : Nat.Prime 1165439491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2689, 1), (14447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2689 (.cons p14447 .nil))))) (by decide +kernel)
private theorem p6992636947 : Nat.Prime 6992636947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1165439491, 1)]) (.cons p2 (.cons p3 (.cons p1165439491 .nil))) (by decide +kernel)
private theorem p341171 : Nat.Prime 341171 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (109, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p313 .nil)))) (by decide +kernel)
private theorem p6992640817 : Nat.Prime 6992640817 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (61, 1), (341171, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p341171 .nil))))) (by decide +kernel)
private theorem row20904 : Covered 20904 20905 :=
  one (certified_pair (j:=20904) (d:=1935) p6992636947 p6992640817 (by decide +kernel))
private theorem p61141 : Nat.Prime 61141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p81317531 : Nat.Prime 81317531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (61141, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p61141 .nil))))) (by decide +kernel)
private theorem p6993307667 : Nat.Prime 6993307667 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (81317531, 1)]) (.cons p2 (.cons p43 (.cons p81317531 .nil))) (by decide +kernel)
private theorem p6971 : Nat.Prime 6971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p7946941 : Nat.Prime 7946941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (6971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p6971 .nil))))) (by decide +kernel)
private theorem p6993308081 : Nat.Prime 6993308081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (7946941, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7946941 .nil)))) (by decide +kernel)
private theorem row20905 : Covered 20905 20906 :=
  one (certified_pair (j:=20905) (d:=207) p6993307667 p6993308081 (by decide +kernel))
private theorem p16417 : Nat.Prime 16417 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1149191 : Nat.Prime 1149191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (16417, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p16417 .nil)))) (by decide +kernel)
private theorem p6993976427 : Nat.Prime 6993976427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (179, 1), (1149191, 1)]) (.cons p2 (.cons p17 (.cons p179 (.cons p1149191 .nil)))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5623 : Nat.Prime 5623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p6993977369 : Nat.Prime 6993977369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (19, 1), (167, 1), (5623, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p167 (.cons p5623 .nil))))) (by decide +kernel)
private theorem row20906 : Covered 20906 20907 :=
  one (certified_pair (j:=20906) (d:=471) p6993976427 p6993977369 (by decide +kernel))
private theorem p15031 : Nat.Prime 15031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p6994645789 : Nat.Prime 6994645789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (19, 1), (157, 1), (15031, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p157 (.cons p15031 .nil)))))) (by decide +kernel)
private theorem p562361 : Nat.Prime 562361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p827 .nil)))) (by decide +kernel)
private theorem p6994646119 : Nat.Prime 6994646119 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (691, 1), (562361, 1)]) (.cons p2 (.cons p3 (.cons p691 (.cons p562361 .nil)))) (by decide +kernel)
private theorem row20907 : Covered 20907 20908 :=
  one (certified_pair (j:=20907) (d:=165) p6994645789 p6994646119 (by decide +kernel))
private theorem p18757 : Nat.Prime 18757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (521, 1)]) (.cons p2 (.cons p3 (.cons p521 .nil))) (by decide +kernel)
private theorem p1650617 : Nat.Prime 1650617 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (18757, 1)]) (.cons p2 (.cons p11 (.cons p18757 .nil))) (by decide +kernel)
private theorem p6995314847 : Nat.Prime 6995314847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (163, 1), (1650617, 1)]) (.cons p2 (.cons p13 (.cons p163 (.cons p1650617 .nil)))) (by decide +kernel)
private theorem p6995315237 : Nat.Prime 6995315237 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (109, 1), (157, 1), (1123, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p109 (.cons p157 (.cons p1123 .nil)))))) (by decide +kernel)
private theorem row20908 : Covered 20908 20909 :=
  one (certified_pair (j:=20908) (d:=195) p6995314847 p6995315237 (by decide +kernel))
private theorem p777677 : Nat.Prime 777677 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (79, 1), (107, 1)]) (.cons p2 (.cons p23 (.cons p79 (.cons p107 .nil)))) (by decide +kernel)
private theorem p6995982293 : Nat.Prime 6995982293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (173, 1), (777677, 1)]) (.cons p2 (.cons p13 (.cons p173 (.cons p777677 .nil)))) (by decide +kernel)
private theorem p3741169 : Nat.Prime 3741169 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (41, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1901 .nil)))) (by decide +kernel)
private theorem p6995986031 : Nat.Prime 6995986031 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (3741169, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p3741169 .nil))))) (by decide +kernel)
private theorem row20909 : Covered 20909 20910 :=
  one (certified_pair (j:=20909) (d:=1869) p6995982293 p6995986031 (by decide +kernel))
private theorem p6996653299 : Nat.Prime 6996653299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (89, 1), (1361, 1), (3209, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1361 (.cons p3209 .nil))))) (by decide +kernel)
private theorem p13873 : Nat.Prime 13873 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p6996653329 : Nat.Prime 6996653329 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (79, 1), (13873, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p79 (.cons p13873 .nil)))))) (by decide +kernel)
private theorem row20910 : Covered 20910 20911 :=
  one (certified_pair (j:=20910) (d:=15) p6996653299 p6996653329 (by decide +kernel))
private theorem p49279 : Nat.Prime 49279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p191 .nil)))) (by decide +kernel)
private theorem p17749 : Nat.Prime 17749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p70997 : Nat.Prime 70997 :=
  certified_prime (a:=2) (f:=[(2, 2), (17749, 1)]) (.cons p2 (.cons p17749 .nil)) (by decide +kernel)
private theorem p6997322327 : Nat.Prime 6997322327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (49279, 1), (70997, 1)]) (.cons p2 (.cons p49279 (.cons p70997 .nil))) (by decide +kernel)
private theorem p4715177 : Nat.Prime 4715177 :=
  certified_prime (a:=3) (f:=[(2, 3), (607, 1), (971, 1)]) (.cons p2 (.cons p607 (.cons p971 .nil))) (by decide +kernel)
private theorem p6997322669 : Nat.Prime 6997322669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (53, 1), (4715177, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p4715177 .nil)))) (by decide +kernel)
private theorem row20911 : Covered 20911 20912 :=
  one (certified_pair (j:=20911) (d:=171) p6997322327 p6997322669 (by decide +kernel))
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p6997991657 : Nat.Prime 6997991657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 2), (43, 2), (1637, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p1637 .nil)))) (by decide +kernel)
private theorem p6997991771 : Nat.Prime 6997991771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (31, 1), (59, 1), (4969, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p59 (.cons p4969 .nil))))))) (by decide +kernel)
private theorem row20912 : Covered 20912 20913 :=
  one (certified_pair (j:=20912) (d:=57) p6997991657 p6997991771 (by decide +kernel))
private theorem p4963589 : Nat.Prime 4963589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (269, 1), (659, 1)]) (.cons p2 (.cons p7 (.cons p269 (.cons p659 .nil)))) (by decide +kernel)
private theorem p6998660491 : Nat.Prime 6998660491 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (4963589, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p4963589 .nil))))) (by decide +kernel)
private theorem p447943 : Nat.Prime 447943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (617, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p617 .nil)))) (by decide +kernel)
private theorem p6998661433 : Nat.Prime 6998661433 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (31, 1), (447943, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p447943 .nil))))) (by decide +kernel)
private theorem row20913 : Covered 20913 20914 :=
  one (certified_pair (j:=20913) (d:=471) p6998660491 p6998661433 (by decide +kernel))
private theorem p29611 : Nat.Prime 29611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p35710867 : Nat.Prime 35710867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (67, 1), (29611, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p29611 .nil)))) (by decide +kernel)
private theorem p6999329933 : Nat.Prime 6999329933 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 2), (35710867, 1)]) (.cons p2 (.cons p7 (.cons p35710867 .nil))) (by decide +kernel)
private theorem p47777 : Nat.Prime 47777 :=
  certified_prime (a:=3) (f:=[(2, 5), (1493, 1)]) (.cons p2 (.cons p1493 .nil)) (by decide +kernel)
private theorem p139986611 : Nat.Prime 139986611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (293, 1), (47777, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p47777 .nil)))) (by decide +kernel)
private theorem p6999330551 : Nat.Prime 6999330551 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (139986611, 1)]) (.cons p2 (.cons p5 (.cons p139986611 .nil))) (by decide +kernel)
private theorem row20914 : Covered 20914 20915 :=
  one (certified_pair (j:=20914) (d:=309) p6999329933 p6999330551 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6999999371 : Nat.Prime 6999999371 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (13, 1), (769, 1), (1429, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p769 (.cons p1429 .nil)))))) (by decide +kernel)
private theorem p87649 : Nat.Prime 87649 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p6999999737 : Nat.Prime 6999999737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (67, 1), (149, 1), (87649, 1)]) (.cons p2 (.cons p67 (.cons p149 (.cons p87649 .nil)))) (by decide +kernel)
private theorem row20915 : Covered 20915 20916 :=
  one (certified_pair (j:=20915) (d:=183) p6999999371 p6999999737 (by decide +kernel))
private theorem p626963 : Nat.Prime 626963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (2357, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p2357 .nil)))) (by decide +kernel)
private theorem p7000668859 : Nat.Prime 7000668859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1861, 1), (626963, 1)]) (.cons p2 (.cons p3 (.cons p1861 (.cons p626963 .nil)))) (by decide +kernel)
private theorem p17203 : Nat.Prime 17203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p61 .nil)))) (by decide +kernel)
private theorem p619309 : Nat.Prime 619309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17203, 1)]) (.cons p2 (.cons p3 (.cons p17203 .nil))) (by decide +kernel)
private theorem p7000668937 : Nat.Prime 7000668937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (157, 1), (619309, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p619309 .nil)))) (by decide +kernel)
private theorem row20916 : Covered 20916 20917 :=
  one (certified_pair (j:=20916) (d:=39) p7000668859 p7000668937 (by decide +kernel))
private theorem p8287 : Nat.Prime 8287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p7001338247 : Nat.Prime 7001338247 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 2), (37, 1), (233, 1), (8287, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p233 (.cons p8287 .nil))))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p7001338301 : Nat.Prime 7001338301 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (5, 2), (11, 2), (227, 1), (2549, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p227 (.cons p2549 .nil))))) (by decide +kernel)
private theorem row20917 : Covered 20917 20918 :=
  one (certified_pair (j:=20917) (d:=27) p7001338247 p7001338301 (by decide +kernel))
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p7002007643 : Nat.Prime 7002007643 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (47, 1), (197, 1), (2843, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p47 (.cons p197 (.cons p2843 .nil)))))) (by decide +kernel)
private theorem p175050193 : Nat.Prime 175050193 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (367, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p367 (.cons p523 .nil))))) (by decide +kernel)
private theorem p7002007721 : Nat.Prime 7002007721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (175050193, 1)]) (.cons p2 (.cons p5 (.cons p175050193 .nil))) (by decide +kernel)
private theorem row20918 : Covered 20918 20919 :=
  one (certified_pair (j:=20918) (d:=39) p7002007643 p7002007721 (by decide +kernel))
private theorem p1162463 : Nat.Prime 1162463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (43, 1), (1931, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p1931 .nil)))) (by decide +kernel)
private theorem p7002677113 : Nat.Prime 7002677113 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (251, 1), (1162463, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p1162463 .nil)))) (by decide +kernel)
private theorem p1837973 : Nat.Prime 1837973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (151, 1), (179, 1)]) (.cons p2 (.cons p17 (.cons p151 (.cons p179 .nil)))) (by decide +kernel)
private theorem p7002677131 : Nat.Prime 7002677131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (127, 1), (1837973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p1837973 .nil))))) (by decide +kernel)
private theorem row20919 : Covered 20919 20920 :=
  one (certified_pair (j:=20919) (d:=9) p7002677113 p7002677131 (by decide +kernel))
private theorem p517999 : Nat.Prime 517999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p229 .nil))))) (by decide +kernel)
private theorem p269359481 : Nat.Prime 269359481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (517999, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p517999 .nil)))) (by decide +kernel)
private theorem p7003346507 : Nat.Prime 7003346507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (269359481, 1)]) (.cons p2 (.cons p13 (.cons p269359481 .nil))) (by decide +kernel)
private theorem p7003346681 : Nat.Prime 7003346681 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (5, 1), (11, 1), (37, 1), (277, 1), (1553, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p277 (.cons p1553 .nil)))))) (by decide +kernel)
private theorem row20920 : Covered 20920 20921 :=
  one (certified_pair (j:=20920) (d:=87) p7003346507 p7003346681 (by decide +kernel))
private theorem p394993 : Nat.Prime 394993 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (13, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem p269385227 : Nat.Prime 269385227 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (394993, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p394993 .nil)))) (by decide +kernel)
private theorem p7004015903 : Nat.Prime 7004015903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (269385227, 1)]) (.cons p2 (.cons p13 (.cons p269385227 .nil))) (by decide +kernel)
private theorem p2748829 : Nat.Prime 2748829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (397, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p397 (.cons p577 .nil)))) (by decide +kernel)
private theorem p7004016293 : Nat.Prime 7004016293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (2748829, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2748829 .nil)))) (by decide +kernel)
private theorem row20921 : Covered 20921 20922 :=
  one (certified_pair (j:=20921) (d:=195) p7004015903 p7004016293 (by decide +kernel))
private theorem p42499 : Nat.Prime 42499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p233489507 : Nat.Prime 233489507 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (67, 1), (42499, 1)]) (.cons p2 (.cons p41 (.cons p67 (.cons p42499 .nil)))) (by decide +kernel)
private theorem p7004685211 : Nat.Prime 7004685211 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (233489507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233489507 .nil)))) (by decide +kernel)
private theorem p37447 : Nat.Prime 37447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 2)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p291861919 : Nat.Prime 291861919 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (433, 1), (37447, 1)]) (.cons p2 (.cons p3 (.cons p433 (.cons p37447 .nil)))) (by decide +kernel)
private theorem p7004686057 : Nat.Prime 7004686057 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (291861919, 1)]) (.cons p2 (.cons p3 (.cons p291861919 .nil))) (by decide +kernel)
private theorem row20922 : Covered 20922 20923 :=
  one (certified_pair (j:=20922) (d:=423) p7004685211 p7004686057 (by decide +kernel))
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p12917 : Nat.Prime 12917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3229, 1)]) (.cons p2 (.cons p3229 .nil)) (by decide +kernel)
private theorem p7005354113 : Nat.Prime 7005354113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (19, 1), (223, 1), (12917, 1)]) (.cons p2 (.cons p19 (.cons p223 (.cons p12917 .nil)))) (by decide +kernel)
private theorem p7005356291 : Nat.Prime 7005356291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (71, 1), (313, 1), (1087, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p71 (.cons p313 (.cons p1087 .nil)))))) (by decide +kernel)
private theorem row20923 : Covered 20923 20924 :=
  one (certified_pair (j:=20923) (d:=1089) p7005354113 p7005356291 (by decide +kernel))
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p3503012153 : Nat.Prime 3503012153 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (3541, 1), (3989, 1)]) (.cons p2 (.cons p31 (.cons p3541 (.cons p3989 .nil)))) (by decide +kernel)
private theorem p7006024307 : Nat.Prime 7006024307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3503012153, 1)]) (.cons p2 (.cons p3503012153 .nil)) (by decide +kernel)
private theorem p7006025297 : Nat.Prime 7006025297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (31, 1), (47, 1), (149, 1), (2017, 1)]) (.cons p2 (.cons p31 (.cons p47 (.cons p149 (.cons p2017 .nil))))) (by decide +kernel)
private theorem row20924 : Covered 20924 20925 :=
  one (certified_pair (j:=20924) (d:=495) p7006024307 p7006025297 (by decide +kernel))
private theorem p19489 : Nat.Prime 19489 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p779561 : Nat.Prime 779561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19489, 1)]) (.cons p2 (.cons p5 (.cons p19489 .nil))) (by decide +kernel)
private theorem p7006694269 : Nat.Prime 7006694269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (107, 1), (779561, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p779561 .nil))))) (by decide +kernel)
private theorem p9052577 : Nat.Prime 9052577 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (47, 1), (463, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p463 .nil)))) (by decide +kernel)
private theorem p7006694599 : Nat.Prime 7006694599 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (9052577, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p9052577 .nil)))) (by decide +kernel)
private theorem row20925 : Covered 20925 20926 :=
  one (certified_pair (j:=20925) (d:=165) p7006694269 p7006694599 (by decide +kernel))
private theorem p1746601 : Nat.Prime 1746601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (41, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p71 .nil))))) (by decide +kernel)
private theorem p7007363213 : Nat.Prime 7007363213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (59, 1), (1746601, 1)]) (.cons p2 (.cons p17 (.cons p59 (.cons p1746601 .nil)))) (by decide +kernel)
private theorem p667241 : Nat.Prime 667241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (2383, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2383 .nil)))) (by decide +kernel)
private theorem p7007364983 : Nat.Prime 7007364983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (89, 1), (667241, 1)]) (.cons p2 (.cons p59 (.cons p89 (.cons p667241 .nil)))) (by decide +kernel)
private theorem row20926 : Covered 20926 20927 :=
  one (certified_pair (j:=20926) (d:=885) p7007363213 p7007364983 (by decide +kernel))
private theorem p7008033521 : Nat.Prime 7008033521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (277, 1), (521, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p277 (.cons p521 (.cons p607 .nil))))) (by decide +kernel)
private theorem p18738059 : Nat.Prime 18738059 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (313, 1), (809, 1)]) (.cons p2 (.cons p37 (.cons p313 (.cons p809 .nil)))) (by decide +kernel)
private theorem p7008034067 : Nat.Prime 7008034067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (18738059, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p18738059 .nil)))) (by decide +kernel)
private theorem row20927 : Covered 20927 20928 :=
  one (certified_pair (j:=20927) (d:=273) p7008033521 p7008034067 (by decide +kernel))
private theorem p72617 : Nat.Prime 72617 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (313, 1)]) (.cons p2 (.cons p29 (.cons p313 .nil))) (by decide +kernel)
private theorem p7008702373 : Nat.Prime 7008702373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (383, 1), (72617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 (.cons p72617 .nil))))) (by decide +kernel)
private theorem p7008704671 : Nat.Prime 7008704671 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (23, 1), (383, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p383 (.cons p2411 .nil))))))) (by decide +kernel)
private theorem row20928 : Covered 20928 20929 :=
  one (certified_pair (j:=20928) (d:=1149) p7008702373 p7008704671 (by decide +kernel))
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p9689 : Nat.Prime 9689 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p3504685703 : Nat.Prime 3504685703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (3691, 1), (9689, 1)]) (.cons p2 (.cons p7 (.cons p3691 (.cons p9689 .nil)))) (by decide +kernel)
private theorem p7009371407 : Nat.Prime 7009371407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3504685703, 1)]) (.cons p2 (.cons p3504685703 .nil)) (by decide +kernel)
private theorem p16183 : Nat.Prime 16183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7009375157 : Nat.Prime 7009375157 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (31, 1), (499, 1), (16183, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p499 (.cons p16183 .nil))))) (by decide +kernel)
private theorem row20929 : Covered 20929 20930 :=
  one (certified_pair (j:=20929) (d:=1875) p7009371407 p7009375157 (by decide +kernel))
private theorem p112919 : Nat.Prime 112919 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (43, 1), (101, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p101 .nil)))) (by decide +kernel)
private theorem p225839 : Nat.Prime 225839 :=
  certified_prime (a:=11) (f:=[(2, 1), (112919, 1)]) (.cons p2 (.cons p112919 .nil)) (by decide +kernel)
private theorem p7010042561 : Nat.Prime 7010042561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (97, 1), (225839, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p225839 .nil)))) (by decide +kernel)
private theorem p1375597 : Nat.Prime 1375597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p271 .nil)))) (by decide +kernel)
private theorem p5502389 : Nat.Prime 5502389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1375597, 1)]) (.cons p2 (.cons p1375597 .nil)) (by decide +kernel)
private theorem p7010043587 : Nat.Prime 7010043587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (13, 1), (5502389, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p5502389 .nil)))) (by decide +kernel)
private theorem row20930 : Covered 20930 20931 :=
  one (certified_pair (j:=20930) (d:=513) p7010042561 p7010043587 (by decide +kernel))
private theorem p189653 : Nat.Prime 189653 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (2789, 1)]) (.cons p2 (.cons p17 (.cons p2789 .nil))) (by decide +kernel)
private theorem p7010712799 : Nat.Prime 7010712799 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (61, 1), (101, 1), (189653, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p101 (.cons p189653 .nil))))) (by decide +kernel)
private theorem p48779 : Nat.Prime 48779 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 3)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p7010712997 : Nat.Prime 7010712997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1), (59, 1), (48779, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p59 (.cons p48779 .nil)))))) (by decide +kernel)
private theorem row20931 : Covered 20931 20932 :=
  one (certified_pair (j:=20931) (d:=99) p7010712799 p7010712997 (by decide +kernel))
private theorem p9749 : Nat.Prime 9749 :=
  certified_prime (a:=2) (f:=[(2, 2), (2437, 1)]) (.cons p2 (.cons p2437 .nil)) (by decide +kernel)
private theorem p370463 : Nat.Prime 370463 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (9749, 1)]) (.cons p2 (.cons p19 (.cons p9749 .nil))) (by decide +kernel)
private theorem p7011382739 : Nat.Prime 7011382739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (9463, 1), (370463, 1)]) (.cons p2 (.cons p9463 (.cons p370463 .nil))) (by decide +kernel)
private theorem p7011382769 : Nat.Prime 7011382769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 4), (67, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p229 .nil)))) (by decide +kernel)
private theorem row20932 : Covered 20932 20933 :=
  one (certified_pair (j:=20932) (d:=15) p7011382739 p7011382769 (by decide +kernel))
private theorem p7012052387 : Nat.Prime 7012052387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (503, 1), (1307, 1), (5333, 1)]) (.cons p2 (.cons p503 (.cons p1307 (.cons p5333 .nil)))) (by decide +kernel)
private theorem p26249 : Nat.Prime 26249 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p193 .nil))) (by decide +kernel)
private theorem p219126653 : Nat.Prime 219126653 :=
  certified_prime (a:=2) (f:=[(2, 2), (2087, 1), (26249, 1)]) (.cons p2 (.cons p2087 (.cons p26249 .nil))) (by decide +kernel)
private theorem p7012052897 : Nat.Prime 7012052897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (219126653, 1)]) (.cons p2 (.cons p219126653 .nil)) (by decide +kernel)
private theorem row20933 : Covered 20933 20934 :=
  one (certified_pair (j:=20933) (d:=255) p7012052387 p7012052897 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p14159 : Nat.Prime 14159 :=
  certified_prime (a:=13) (f:=[(2, 1), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p28319 : Nat.Prime 28319 :=
  certified_prime (a:=7) (f:=[(2, 1), (14159, 1)]) (.cons p2 (.cons p14159 .nil)) (by decide +kernel)
private theorem p226553 : Nat.Prime 226553 :=
  certified_prime (a:=3) (f:=[(2, 3), (28319, 1)]) (.cons p2 (.cons p28319 .nil)) (by decide +kernel)
private theorem p7012721563 : Nat.Prime 7012721563 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (67, 1), (226553, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p67 (.cons p226553 .nil)))))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p20599 : Nat.Prime 20599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3433, 1)]) (.cons p2 (.cons p3 (.cons p3433 .nil))) (by decide +kernel)
private theorem p7012723561 : Nat.Prime 7012723561 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (2837, 1), (20599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2837 (.cons p20599 .nil))))) (by decide +kernel)
private theorem row20934 : Covered 20934 20935 :=
  one (certified_pair (j:=20934) (d:=999) p7012721563 p7012723561 (by decide +kernel))
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p24029 : Nat.Prime 24029 :=
  certified_prime (a:=2) (f:=[(2, 2), (6007, 1)]) (.cons p2 (.cons p6007 .nil)) (by decide +kernel)
private theorem p7013392289 : Nat.Prime 7013392289 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (1303, 1), (24029, 1)]) (.cons p2 (.cons p7 (.cons p1303 (.cons p24029 .nil)))) (by decide +kernel)
private theorem p69197 : Nat.Prime 69197 :=
  certified_prime (a:=2) (f:=[(2, 2), (17299, 1)]) (.cons p2 (.cons p17299 .nil)) (by decide +kernel)
private theorem p7013392739 : Nat.Prime 7013392739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (271, 1), (69197, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p271 (.cons p69197 .nil))))) (by decide +kernel)
private theorem row20935 : Covered 20935 20936 :=
  one (certified_pair (j:=20935) (d:=225) p7013392289 p7013392739 (by decide +kernel))
private theorem p5768143 : Nat.Prime 5768143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (541, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p541 (.cons p1777 .nil)))) (by decide +kernel)
private theorem p7014061889 : Nat.Prime 7014061889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (19, 1), (5768143, 1)]) (.cons p2 (.cons p19 (.cons p5768143 .nil))) (by decide +kernel)
private theorem p7014063107 : Nat.Prime 7014063107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (163, 1), (2069, 1), (10399, 1)]) (.cons p2 (.cons p163 (.cons p2069 (.cons p10399 .nil)))) (by decide +kernel)
private theorem row20936 : Covered 20936 20937 :=
  one (certified_pair (j:=20936) (d:=609) p7014061889 p7014063107 (by decide +kernel))
private theorem p123979 : Nat.Prime 123979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20663, 1)]) (.cons p2 (.cons p3 (.cons p20663 .nil))) (by decide +kernel)
private theorem p7014731821 : Nat.Prime 7014731821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (41, 1), (123979, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p41 (.cons p123979 .nil)))))) (by decide +kernel)
private theorem p10847 : Nat.Prime 10847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p7014733207 : Nat.Prime 7014733207 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (8291, 1), (10847, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p8291 (.cons p10847 .nil))))) (by decide +kernel)
private theorem row20937 : Covered 20937 20938 :=
  one (certified_pair (j:=20937) (d:=693) p7014731821 p7014733207 (by decide +kernel))
private theorem p8769253 : Nat.Prime 8769253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (113, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p113 (.cons p223 .nil))))) (by decide +kernel)
private theorem p87692531 : Nat.Prime 87692531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (8769253, 1)]) (.cons p2 (.cons p5 (.cons p8769253 .nil))) (by decide +kernel)
private theorem p7015402481 : Nat.Prime 7015402481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (87692531, 1)]) (.cons p2 (.cons p5 (.cons p87692531 .nil))) (by decide +kernel)
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p109111 : Nat.Prime 109111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3637, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3637 .nil)))) (by decide +kernel)
private theorem p3927997 : Nat.Prime 3927997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (109111, 1)]) (.cons p2 (.cons p3 (.cons p109111 .nil))) (by decide +kernel)
private theorem p7015402643 : Nat.Prime 7015402643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (47, 1), (3927997, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p3927997 .nil)))) (by decide +kernel)
private theorem row20938 : Covered 20938 20939 :=
  one (certified_pair (j:=20938) (d:=81) p7015402481 p7015402643 (by decide +kernel))
private theorem p38317 : Nat.Prime 38317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p103 .nil)))) (by decide +kernel)
private theorem p7016072603 : Nat.Prime 7016072603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (29, 1), (41, 1), (38317, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p41 (.cons p38317 .nil)))))) (by decide +kernel)
private theorem p496889 : Nat.Prime 496889 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (467, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p467 .nil)))) (by decide +kernel)
private theorem p7016072681 : Nat.Prime 7016072681 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (353, 1), (496889, 1)]) (.cons p2 (.cons p5 (.cons p353 (.cons p496889 .nil)))) (by decide +kernel)
private theorem row20939 : Covered 20939 20940 :=
  one (certified_pair (j:=20939) (d:=39) p7016072603 p7016072681 (by decide +kernel))
private theorem p7016742721 : Nat.Prime 7016742721 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 6), (3, 3), (5, 1), (13, 1), (179, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p179 (.cons p349 .nil)))))) (by decide +kernel)
private theorem p29531 : Nat.Prime 29531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2953, 1)]) (.cons p2 (.cons p5 (.cons p2953 .nil))) (by decide +kernel)
private theorem p7016742787 : Nat.Prime 7016742787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (199, 2), (29531, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p29531 .nil)))) (by decide +kernel)
private theorem row20940 : Covered 20940 20941 :=
  one (certified_pair (j:=20940) (d:=33) p7016742721 p7016742787 (by decide +kernel))
private theorem p7017412793 : Nat.Prime 7017412793 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (23, 1), (1019, 1), (2879, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p1019 (.cons p2879 .nil))))) (by decide +kernel)
private theorem p3508706501 : Nat.Prime 3508706501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (13, 1), (17, 1), (113, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p113 (.cons p281 .nil)))))) (by decide +kernel)
private theorem p7017413003 : Nat.Prime 7017413003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3508706501, 1)]) (.cons p2 (.cons p3508706501 .nil)) (by decide +kernel)
private theorem row20941 : Covered 20941 20942 :=
  one (certified_pair (j:=20941) (d:=105) p7017412793 p7017413003 (by decide +kernel))
private theorem p71293 : Nat.Prime 71293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p457 .nil)))) (by decide +kernel)
private theorem p7018082921 : Nat.Prime 7018082921 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (23, 1), (107, 1), (71293, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p107 (.cons p71293 .nil))))) (by decide +kernel)
private theorem p45571969 : Nat.Prime 45571969 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 2), (13, 1), (17, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p179 .nil))))) (by decide +kernel)
private theorem p7018083227 : Nat.Prime 7018083227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (45571969, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p45571969 .nil)))) (by decide +kernel)
private theorem row20942 : Covered 20942 20943 :=
  one (certified_pair (j:=20942) (d:=153) p7018082921 p7018083227 (by decide +kernel))
private theorem p14797 : Nat.Prime 14797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p2130769 : Nat.Prime 2130769 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (14797, 1)]) (.cons p2 (.cons p3 (.cons p14797 .nil))) (by decide +kernel)
private theorem p7018753087 : Nat.Prime 7018753087 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 3), (61, 1), (2130769, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p2130769 .nil)))) (by decide +kernel)
private theorem p6963049 : Nat.Prime 6963049 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 2), (97, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p997 .nil)))) (by decide +kernel)
private theorem p83556589 : Nat.Prime 83556589 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (6963049, 1)]) (.cons p2 (.cons p3 (.cons p6963049 .nil))) (by decide +kernel)
private theorem p7018753477 : Nat.Prime 7018753477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (83556589, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83556589 .nil)))) (by decide +kernel)
private theorem row20943 : Covered 20943 20944 :=
  one (certified_pair (j:=20943) (d:=195) p7018753087 p7018753477 (by decide +kernel))
private theorem p220903 : Nat.Prime 220903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (3347, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3347 .nil)))) (by decide +kernel)
private theorem p883613 : Nat.Prime 883613 :=
  certified_prime (a:=2) (f:=[(2, 2), (220903, 1)]) (.cons p2 (.cons p220903 .nil)) (by decide +kernel)
private theorem p5301679 : Nat.Prime 5301679 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (883613, 1)]) (.cons p2 (.cons p3 (.cons p883613 .nil))) (by decide +kernel)
private theorem p7019422997 : Nat.Prime 7019422997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (331, 1), (5301679, 1)]) (.cons p2 (.cons p331 (.cons p5301679 .nil))) (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p17037437 : Nat.Prime 17037437 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (103, 1), (3181, 1)]) (.cons p2 (.cons p13 (.cons p103 (.cons p3181 .nil)))) (by decide +kernel)
private theorem p3509712023 : Nat.Prime 3509712023 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (17037437, 1)]) (.cons p2 (.cons p103 (.cons p17037437 .nil))) (by decide +kernel)
private theorem p7019424047 : Nat.Prime 7019424047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3509712023, 1)]) (.cons p2 (.cons p3509712023 .nil)) (by decide +kernel)
private theorem row20944 : Covered 20944 20945 :=
  one (certified_pair (j:=20944) (d:=525) p7019422997 p7019424047 (by decide +kernel))
private theorem p160687 : Nat.Prime 160687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (79, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p113 .nil)))) (by decide +kernel)
private theorem p3510046829 : Nat.Prime 3510046829 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (127, 1), (160687, 1)]) (.cons p2 (.cons p43 (.cons p127 (.cons p160687 .nil)))) (by decide +kernel)
private theorem p7020093659 : Nat.Prime 7020093659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3510046829, 1)]) (.cons p2 (.cons p3510046829 .nil)) (by decide +kernel)
private theorem p478991 : Nat.Prime 478991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (2521, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2521 .nil)))) (by decide +kernel)
private theorem p3831929 : Nat.Prime 3831929 :=
  certified_prime (a:=3) (f:=[(2, 3), (478991, 1)]) (.cons p2 (.cons p478991 .nil)) (by decide +kernel)
private theorem p7020093929 : Nat.Prime 7020093929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (229, 1), (3831929, 1)]) (.cons p2 (.cons p229 (.cons p3831929 .nil))) (by decide +kernel)
private theorem row20945 : Covered 20945 20946 :=
  one (certified_pair (j:=20945) (d:=135) p7020093659 p7020093929 (by decide +kernel))
private theorem p7020763909 : Nat.Prime 7020763909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (661, 1), (769, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p661 (.cons p769 (.cons p1151 .nil))))) (by decide +kernel)
private theorem p79633 : Nat.Prime 79633 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p14811739 : Nat.Prime 14811739 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (31, 1), (79633, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p79633 .nil)))) (by decide +kernel)
private theorem p7020764287 : Nat.Prime 7020764287 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (14811739, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p14811739 .nil)))) (by decide +kernel)
private theorem row20946 : Covered 20946 20947 :=
  one (certified_pair (j:=20946) (d:=189) p7020763909 p7020764287 (by decide +kernel))
private theorem p59503681 : Nat.Prime 59503681 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 3), (5, 1), (71, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p97 .nil))))) (by decide +kernel)
private theorem p7021434359 : Nat.Prime 7021434359 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (59, 1), (59503681, 1)]) (.cons p2 (.cons p59 (.cons p59503681 .nil))) (by decide +kernel)
private theorem p1813387 : Nat.Prime 1813387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (173, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p159578057 : Nat.Prime 159578057 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1813387, 1)]) (.cons p2 (.cons p11 (.cons p1813387 .nil))) (by decide +kernel)
private theorem p7021434509 : Nat.Prime 7021434509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (159578057, 1)]) (.cons p2 (.cons p11 (.cons p159578057 .nil))) (by decide +kernel)
private theorem row20947 : Covered 20947 20948 :=
  one (certified_pair (j:=20947) (d:=75) p7021434359 p7021434509 (by decide +kernel))
private theorem p11113 : Nat.Prime 11113 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p7022104667 : Nat.Prime 7022104667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (193, 1), (1637, 1), (11113, 1)]) (.cons p2 (.cons p193 (.cons p1637 (.cons p11113 .nil)))) (by decide +kernel)
private theorem p34649 : Nat.Prime 34649 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (71, 1)]) (.cons p2 (.cons p61 (.cons p71 .nil))) (by decide +kernel)
private theorem p7022104937 : Nat.Prime 7022104937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (11, 1), (47, 1), (34649, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p47 (.cons p34649 .nil))))) (by decide +kernel)
private theorem row20948 : Covered 20948 20949 :=
  one (certified_pair (j:=20948) (d:=135) p7022104667 p7022104937 (by decide +kernel))
private theorem p6691 : Nat.Prime 6691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p200731 : Nat.Prime 200731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (6691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6691 .nil)))) (by decide +kernel)
private theorem p7022774767 : Nat.Prime 7022774767 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (7, 3), (17, 1), (200731, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p200731 .nil))))) (by decide +kernel)
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p44959 : Nat.Prime 44959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p127 .nil)))) (by decide +kernel)
private theorem p7022775637 : Nat.Prime 7022775637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (4339, 1), (44959, 1)]) (.cons p2 (.cons p3 (.cons p4339 (.cons p44959 .nil)))) (by decide +kernel)
private theorem row20949 : Covered 20949 20950 :=
  one (certified_pair (j:=20949) (d:=435) p7022774767 p7022775637 (by decide +kernel))
private theorem p234271 : Nat.Prime 234271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p137 .nil))))) (by decide +kernel)
private theorem p7023444581 : Nat.Prime 7023444581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (1499, 1), (234271, 1)]) (.cons p2 (.cons p5 (.cons p1499 (.cons p234271 .nil)))) (by decide +kernel)
private theorem p66258931 : Nat.Prime 66258931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (449, 1), (4919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p449 (.cons p4919 .nil))))) (by decide +kernel)
private theorem p7023446687 : Nat.Prime 7023446687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (66258931, 1)]) (.cons p2 (.cons p53 (.cons p66258931 .nil))) (by decide +kernel)
private theorem row20950 : Covered 20950 20951 :=
  one (certified_pair (j:=20950) (d:=1053) p7023444581 p7023446687 (by decide +kernel))
private theorem p439007251 : Nat.Prime 439007251 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 3), (11, 1), (127, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p127 (.cons p419 .nil)))))) (by decide +kernel)
private theorem p7024116017 : Nat.Prime 7024116017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (439007251, 1)]) (.cons p2 (.cons p439007251 .nil)) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p7520467 : Nat.Prime 7520467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (41, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p1609 .nil))))) (by decide +kernel)
private theorem p7024116179 : Nat.Prime 7024116179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (467, 1), (7520467, 1)]) (.cons p2 (.cons p467 (.cons p7520467 .nil))) (by decide +kernel)
private theorem row20951 : Covered 20951 20952 :=
  one (certified_pair (j:=20951) (d:=81) p7024116017 p7024116179 (by decide +kernel))
private theorem p4877 : Nat.Prime 4877 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p214589 : Nat.Prime 214589 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (4877, 1)]) (.cons p2 (.cons p11 (.cons p4877 .nil))) (by decide +kernel)
private theorem p13304519 : Nat.Prime 13304519 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (214589, 1)]) (.cons p2 (.cons p31 (.cons p214589 .nil))) (by decide +kernel)
private theorem p26609039 : Nat.Prime 26609039 :=
  certified_prime (a:=7) (f:=[(2, 1), (13304519, 1)]) (.cons p2 (.cons p13304519 .nil)) (by decide +kernel)
private theorem p53218079 : Nat.Prime 53218079 :=
  certified_prime (a:=13) (f:=[(2, 1), (26609039, 1)]) (.cons p2 (.cons p26609039 .nil)) (by decide +kernel)
private theorem p7024786429 : Nat.Prime 7024786429 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (53218079, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53218079 .nil)))) (by decide +kernel)
private theorem p81937 : Nat.Prime 81937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p7024786759 : Nat.Prime 7024786759 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (433, 1), (81937, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p433 (.cons p81937 .nil))))) (by decide +kernel)
private theorem row20952 : Covered 20952 20953 :=
  one (certified_pair (j:=20952) (d:=165) p7024786429 p7024786759 (by decide +kernel))
private theorem p27739 : Nat.Prime 27739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7025456531 : Nat.Prime 7025456531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (31, 1), (43, 1), (27739, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 (.cons p43 (.cons p27739 .nil)))))) (by decide +kernel)
private theorem p98473 : Nat.Prime 98473 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p373 .nil)))) (by decide +kernel)
private theorem p7025457713 : Nat.Prime 7025457713 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (7, 3), (13, 1), (98473, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p98473 .nil)))) (by decide +kernel)
private theorem row20953 : Covered 20953 20954 :=
  one (certified_pair (j:=20953) (d:=591) p7025456531 p7025457713 (by decide +kernel))
private theorem p24179 : Nat.Prime 24179 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p72647 : Nat.Prime 72647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (5189, 1)]) (.cons p2 (.cons p7 (.cons p5189 .nil))) (by decide +kernel)
private theorem p7026127253 : Nat.Prime 7026127253 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (24179, 1), (72647, 1)]) (.cons p2 (.cons p24179 (.cons p72647 .nil))) (by decide +kernel)
private theorem p625657 : Nat.Prime 625657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (131, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p199 .nil)))) (by decide +kernel)
private theorem p7026128111 : Nat.Prime 7026128111 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (1123, 1), (625657, 1)]) (.cons p2 (.cons p5 (.cons p1123 (.cons p625657 .nil)))) (by decide +kernel)
private theorem row20954 : Covered 20954 20955 :=
  one (certified_pair (j:=20954) (d:=429) p7026127253 p7026128111 (by decide +kernel))
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p113011 : Nat.Prime 113011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3767 .nil)))) (by decide +kernel)
private theorem p7026797959 : Nat.Prime 7026797959 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (241, 1), (113011, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p241 (.cons p113011 .nil))))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p585566549 : Nat.Prime 585566549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 3), (3049, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p3049 .nil)))) (by decide +kernel)
private theorem p7026798589 : Nat.Prime 7026798589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (585566549, 1)]) (.cons p2 (.cons p3 (.cons p585566549 .nil))) (by decide +kernel)
private theorem row20955 : Covered 20955 20956 :=
  one (certified_pair (j:=20955) (d:=315) p7026797959 p7026798589 (by decide +kernel))
private theorem p14149 : Nat.Prime 14149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p3513734363 : Nat.Prime 3513734363 :=
  certified_prime (a:=2) (f:=[(2, 1), (227, 1), (547, 1), (14149, 1)]) (.cons p2 (.cons p227 (.cons p547 (.cons p14149 .nil)))) (by decide +kernel)
private theorem p7027468727 : Nat.Prime 7027468727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3513734363, 1)]) (.cons p2 (.cons p3513734363 .nil)) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p487477 : Nat.Prime 487477 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (11, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p16574219 : Nat.Prime 16574219 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (487477, 1)]) (.cons p2 (.cons p17 (.cons p487477 .nil))) (by decide +kernel)
private theorem p33148439 : Nat.Prime 33148439 :=
  certified_prime (a:=7) (f:=[(2, 1), (16574219, 1)]) (.cons p2 (.cons p16574219 .nil)) (by decide +kernel)
private theorem p7027469069 : Nat.Prime 7027469069 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (53, 1), (33148439, 1)]) (.cons p2 (.cons p53 (.cons p33148439 .nil))) (by decide +kernel)
private theorem row20956 : Covered 20956 20957 :=
  one (certified_pair (j:=20956) (d:=171) p7027468727 p7027469069 (by decide +kernel))
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p351406961 : Nat.Prime 351406961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1), (67, 1), (1237, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p67 (.cons p1237 .nil))))) (by decide +kernel)
private theorem p7028139221 : Nat.Prime 7028139221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (351406961, 1)]) (.cons p2 (.cons p5 (.cons p351406961 .nil))) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p33757 : Nat.Prime 33757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p97 .nil)))) (by decide +kernel)
private theorem p7028139887 : Nat.Prime 7028139887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41, 1), (2539, 1), (33757, 1)]) (.cons p2 (.cons p41 (.cons p2539 (.cons p33757 .nil)))) (by decide +kernel)
private theorem row20957 : Covered 20957 20958 :=
  one (certified_pair (j:=20957) (d:=333) p7028139221 p7028139887 (by decide +kernel))
private theorem p585734173 : Nat.Prime 585734173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (109, 1), (431, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p431 (.cons p1039 .nil))))) (by decide +kernel)
private theorem p7028810077 : Nat.Prime 7028810077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (585734173, 1)]) (.cons p2 (.cons p3 (.cons p585734173 .nil))) (by decide +kernel)
private theorem p51577 : Nat.Prime 51577 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p307 .nil)))) (by decide +kernel)
private theorem p7028810407 : Nat.Prime 7028810407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (67, 1), (113, 1), (51577, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p113 (.cons p51577 .nil))))) (by decide +kernel)
private theorem row20958 : Covered 20958 20959 :=
  one (certified_pair (j:=20958) (d:=165) p7028810077 p7028810407 (by decide +kernel))
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p702948061 : Nat.Prime 702948061 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (5, 1), (1297, 1), (3011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1297 (.cons p3011 .nil))))) (by decide +kernel)
private theorem p7029480611 : Nat.Prime 7029480611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (702948061, 1)]) (.cons p2 (.cons p5 (.cons p702948061 .nil))) (by decide +kernel)
private theorem p225767 : Nat.Prime 225767 :=
  certified_prime (a:=5) (f:=[(2, 1), (157, 1), (719, 1)]) (.cons p2 (.cons p157 (.cons p719 .nil))) (by decide +kernel)
private theorem p7029481313 : Nat.Prime 7029481313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (139, 1), (225767, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p225767 .nil)))) (by decide +kernel)
private theorem row20959 : Covered 20959 20960 :=
  one (certified_pair (j:=20959) (d:=351) p7029480611 p7029481313 (by decide +kernel))
private theorem p7393 : Nat.Prime 7393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p23773 : Nat.Prime 23773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1757537891 : Nat.Prime 1757537891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7393, 1), (23773, 1)]) (.cons p2 (.cons p5 (.cons p7393 (.cons p23773 .nil)))) (by decide +kernel)
private theorem p3515075783 : Nat.Prime 3515075783 :=
  certified_prime (a:=5) (f:=[(2, 1), (1757537891, 1)]) (.cons p2 (.cons p1757537891 .nil)) (by decide +kernel)
private theorem p7030151567 : Nat.Prime 7030151567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3515075783, 1)]) (.cons p2 (.cons p3515075783 .nil)) (by decide +kernel)
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p457097 : Nat.Prime 457097 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (3361, 1)]) (.cons p2 (.cons p17 (.cons p3361 .nil))) (by decide +kernel)
private theorem p7030151861 : Nat.Prime 7030151861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (769, 1), (457097, 1)]) (.cons p2 (.cons p5 (.cons p769 (.cons p457097 .nil)))) (by decide +kernel)
private theorem row20960 : Covered 20960 20961 :=
  one (certified_pair (j:=20960) (d:=147) p7030151567 p7030151861 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p139967 : Nat.Prime 139967 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (1489, 1)]) (.cons p2 (.cons p47 (.cons p1489 .nil))) (by decide +kernel)
private theorem p167400533 : Nat.Prime 167400533 :=
  certified_prime (a:=5) (f:=[(2, 2), (13, 1), (23, 1), (139967, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p139967 .nil)))) (by decide +kernel)
private theorem p7030822387 : Nat.Prime 7030822387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (167400533, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p167400533 .nil)))) (by decide +kernel)
private theorem p48825157 : Nat.Prime 48825157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (137, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p137 (.cons p1747 .nil))))) (by decide +kernel)
private theorem p7030822609 : Nat.Prime 7030822609 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 2), (48825157, 1)]) (.cons p2 (.cons p3 (.cons p48825157 .nil))) (by decide +kernel)
private theorem row20961 : Covered 20961 20962 :=
  one (certified_pair (j:=20961) (d:=111) p7030822387 p7030822609 (by decide +kernel))
private theorem p7031493239 : Nat.Prime 7031493239 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 2), (11, 1), (83, 1), (89, 1), (883, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p83 (.cons p89 (.cons p883 .nil)))))) (by decide +kernel)
private theorem p8731 : Nat.Prime 8731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p8389 : Nat.Prime 8389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p201337 : Nat.Prime 201337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (8389, 1)]) (.cons p2 (.cons p3 (.cons p8389 .nil))) (by decide +kernel)
private theorem p7031493389 : Nat.Prime 7031493389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (8731, 1), (201337, 1)]) (.cons p2 (.cons p8731 (.cons p201337 .nil))) (by decide +kernel)
private theorem row20962 : Covered 20962 20963 :=
  one (certified_pair (j:=20962) (d:=75) p7031493239 p7031493389 (by decide +kernel))
private theorem p8387 : Nat.Prime 8387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p599 .nil))) (by decide +kernel)
private theorem p7032164021 : Nat.Prime 7032164021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (53, 1), (113, 1), (8387, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p113 (.cons p8387 .nil)))))) (by decide +kernel)
private theorem p31723 : Nat.Prime 31723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p311 .nil)))) (by decide +kernel)
private theorem p7032164303 : Nat.Prime 7032164303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (61, 1), (79, 1), (31723, 1)]) (.cons p2 (.cons p23 (.cons p61 (.cons p79 (.cons p31723 .nil))))) (by decide +kernel)
private theorem row20963 : Covered 20963 20964 :=
  one (certified_pair (j:=20963) (d:=141) p7032164021 p7032164303 (by decide +kernel))
private theorem p72763 : Nat.Prime 72763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p181 .nil)))) (by decide +kernel)
private theorem p7032835003 : Nat.Prime 7032835003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (181, 1), (72763, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p181 (.cons p72763 .nil))))) (by decide +kernel)
private theorem p101221 : Nat.Prime 101221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p241 .nil))))) (by decide +kernel)
private theorem p7032835081 : Nat.Prime 7032835081 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (193, 1), (101221, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p101221 .nil))))) (by decide +kernel)
private theorem row20964 : Covered 20964 20965 :=
  one (certified_pair (j:=20964) (d:=39) p7032835003 p7032835081 (by decide +kernel))
private theorem p25703 : Nat.Prime 25703 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (181, 1)]) (.cons p2 (.cons p71 (.cons p181 .nil))) (by decide +kernel)
private theorem p51407 : Nat.Prime 51407 :=
  certified_prime (a:=5) (f:=[(2, 1), (25703, 1)]) (.cons p2 (.cons p25703 .nil)) (by decide +kernel)
private theorem p7033505741 : Nat.Prime 7033505741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (6841, 1), (51407, 1)]) (.cons p2 (.cons p5 (.cons p6841 (.cons p51407 .nil)))) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1111841 : Nat.Prime 1111841 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (6949, 1)]) (.cons p2 (.cons p5 (.cons p6949 .nil))) (by decide +kernel)
private theorem p7033506167 : Nat.Prime 7033506167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3163, 1), (1111841, 1)]) (.cons p2 (.cons p3163 (.cons p1111841 .nil))) (by decide +kernel)
private theorem row20965 : Covered 20965 20966 :=
  one (certified_pair (j:=20965) (d:=213) p7033505741 p7033506167 (by decide +kernel))
private theorem p7879 : Nat.Prime 7879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p267887 : Nat.Prime 267887 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (7879, 1)]) (.cons p2 (.cons p17 (.cons p7879 .nil))) (by decide +kernel)
private theorem p7034176847 : Nat.Prime 7034176847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (691, 1), (267887, 1)]) (.cons p2 (.cons p19 (.cons p691 (.cons p267887 .nil)))) (by decide +kernel)
private theorem p182953 : Nat.Prime 182953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1758544237 : Nat.Prime 1758544237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (89, 1), (182953, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p182953 .nil)))) (by decide +kernel)
private theorem p7034176949 : Nat.Prime 7034176949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1758544237, 1)]) (.cons p2 (.cons p1758544237 .nil)) (by decide +kernel)
private theorem row20966 : Covered 20966 20967 :=
  one (certified_pair (j:=20966) (d:=51) p7034176847 p7034176949 (by decide +kernel))
private theorem p10069 : Nat.Prime 10069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p839 .nil))) (by decide +kernel)
private theorem p7034847817 : Nat.Prime 7034847817 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (43, 1), (677, 1), (10069, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p677 (.cons p10069 .nil))))) (by decide +kernel)
private theorem p3552953 : Nat.Prime 3552953 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (127, 1), (269, 1)]) (.cons p2 (.cons p13 (.cons p127 (.cons p269 .nil)))) (by decide +kernel)
private theorem p7105907 : Nat.Prime 7105907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3552953, 1)]) (.cons p2 (.cons p3552953 .nil)) (by decide +kernel)
private theorem p7034847931 : Nat.Prime 7034847931 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (7105907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p7105907 .nil))))) (by decide +kernel)
private theorem row20967 : Covered 20967 20968 :=
  one (certified_pair (j:=20967) (d:=57) p7034847817 p7034847931 (by decide +kernel))
private theorem p279187 : Nat.Prime 279187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (31, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p79 .nil))))) (by decide +kernel)
private theorem p1116749 : Nat.Prime 1116749 :=
  certified_prime (a:=2) (f:=[(2, 2), (279187, 1)]) (.cons p2 (.cons p279187 .nil)) (by decide +kernel)
private theorem p100507411 : Nat.Prime 100507411 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (1116749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1116749 .nil)))) (by decide +kernel)
private theorem p7035518771 : Nat.Prime 7035518771 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (100507411, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p100507411 .nil)))) (by decide +kernel)
private theorem p25219 : Nat.Prime 25219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p302629 : Nat.Prime 302629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (25219, 1)]) (.cons p2 (.cons p3 (.cons p25219 .nil))) (by decide +kernel)
private theorem p7035518993 : Nat.Prime 7035518993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (1453, 1), (302629, 1)]) (.cons p2 (.cons p1453 (.cons p302629 .nil))) (by decide +kernel)
private theorem row20968 : Covered 20968 20969 :=
  one (certified_pair (j:=20968) (d:=111) p7035518771 p7035518993 (by decide +kernel))
private theorem p115151 : Nat.Prime 115151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p4375739 : Nat.Prime 4375739 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (115151, 1)]) (.cons p2 (.cons p19 (.cons p115151 .nil))) (by decide +kernel)
private theorem p1759047079 : Nat.Prime 1759047079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (4375739, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p4375739 .nil)))) (by decide +kernel)
private theorem p7036188317 : Nat.Prime 7036188317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1759047079, 1)]) (.cons p2 (.cons p1759047079 .nil)) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p1333117 : Nat.Prime 1333117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (1949, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1949 .nil)))) (by decide +kernel)
private theorem p7036191527 : Nat.Prime 7036191527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (29, 1), (1333117, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p1333117 .nil))))) (by decide +kernel)
private theorem row20969 : Covered 20969 20970 :=
  one (certified_pair (j:=20969) (d:=1605) p7036188317 p7036191527 (by decide +kernel))
private theorem p9773417 : Nat.Prime 9773417 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (83, 1), (359, 1)]) (.cons p2 (.cons p41 (.cons p83 (.cons p359 .nil)))) (by decide +kernel)
private theorem p58640503 : Nat.Prime 58640503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9773417, 1)]) (.cons p2 (.cons p3 (.cons p9773417 .nil))) (by decide +kernel)
private theorem p7036860361 : Nat.Prime 7036860361 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (58640503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p58640503 .nil)))) (by decide +kernel)
private theorem p4654009 : Nat.Prime 4654009 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (37, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p390936757 : Nat.Prime 390936757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (4654009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4654009 .nil)))) (by decide +kernel)
private theorem p7036861627 : Nat.Prime 7036861627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (390936757, 1)]) (.cons p2 (.cons p3 (.cons p390936757 .nil))) (by decide +kernel)
private theorem row20970 : Covered 20970 20971 :=
  one (certified_pair (j:=20970) (d:=633) p7036860361 p7036861627 (by decide +kernel))
private theorem p31013 : Nat.Prime 31013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7753, 1)]) (.cons p2 (.cons p7753 .nil)) (by decide +kernel)
private theorem p7037531987 : Nat.Prime 7037531987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (83, 1), (1367, 1), (31013, 1)]) (.cons p2 (.cons p83 (.cons p1367 (.cons p31013 .nil)))) (by decide +kernel)
private theorem p106681 : Nat.Prime 106681 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p127 .nil))))) (by decide +kernel)
private theorem p7037532209 : Nat.Prime 7037532209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (31, 1), (106681, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p31 (.cons p106681 .nil))))) (by decide +kernel)
private theorem row20971 : Covered 20971 20972 :=
  one (certified_pair (j:=20971) (d:=111) p7037531987 p7037532209 (by decide +kernel))
private theorem p34842589 : Nat.Prime 34842589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (17, 1), (15527, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p15527 .nil))))) (by decide +kernel)
private theorem p7038202979 : Nat.Prime 7038202979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (101, 1), (34842589, 1)]) (.cons p2 (.cons p101 (.cons p34842589 .nil))) (by decide +kernel)
private theorem p7584271 : Nat.Prime 7584271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (241, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 (.cons p1049 .nil))))) (by decide +kernel)
private theorem p7038203489 : Nat.Prime 7038203489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (29, 1), (7584271, 1)]) (.cons p2 (.cons p29 (.cons p7584271 .nil))) (by decide +kernel)
private theorem row20972 : Covered 20972 20973 :=
  one (certified_pair (j:=20972) (d:=255) p7038202979 p7038203489 (by decide +kernel))
private theorem p27932041 : Nat.Prime 27932041 :=
  certified_prime (a:=38) (f:=[(2, 3), (3, 4), (5, 1), (37, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p233 .nil))))) (by decide +kernel)
private theorem p7038874333 : Nat.Prime 7038874333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (27932041, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p27932041 .nil)))) (by decide +kernel)
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p7038874471 : Nat.Prime 7038874471 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (109, 1), (509, 1), (4229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p509 (.cons p4229 .nil)))))) (by decide +kernel)
private theorem row20973 : Covered 20973 20974 :=
  one (certified_pair (j:=20973) (d:=69) p7038874333 p7038874471 (by decide +kernel))
private theorem p206281 : Nat.Prime 206281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 .nil)))) (by decide +kernel)
private theorem p7039545407 : Nat.Prime 7039545407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (113, 1), (151, 1), (206281, 1)]) (.cons p2 (.cons p113 (.cons p151 (.cons p206281 .nil)))) (by decide +kernel)
private theorem p36664301 : Nat.Prime 36664301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1), (23, 1), (839, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p839 .nil))))) (by decide +kernel)
private theorem p1759886449 : Nat.Prime 1759886449 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (36664301, 1)]) (.cons p2 (.cons p3 (.cons p36664301 .nil))) (by decide +kernel)
private theorem p7039545797 : Nat.Prime 7039545797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1759886449, 1)]) (.cons p2 (.cons p1759886449 .nil)) (by decide +kernel)
private theorem row20974 : Covered 20974 20975 :=
  one (certified_pair (j:=20974) (d:=195) p7039545407 p7039545797 (by decide +kernel))
private theorem p50047 : Nat.Prime 50047 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p439 .nil)))) (by decide +kernel)
private theorem p1401317 : Nat.Prime 1401317 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (50047, 1)]) (.cons p2 (.cons p7 (.cons p50047 .nil))) (by decide +kernel)
private theorem p7040216609 : Nat.Prime 7040216609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (157, 1), (1401317, 1)]) (.cons p2 (.cons p157 (.cons p1401317 .nil))) (by decide +kernel)
private theorem p514711 : Nat.Prime 514711 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p7040217059 : Nat.Prime 7040217059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (977, 1), (514711, 1)]) (.cons p2 (.cons p7 (.cons p977 (.cons p514711 .nil)))) (by decide +kernel)
private theorem row20975 : Covered 20975 20976 :=
  one (certified_pair (j:=20975) (d:=225) p7040216609 p7040217059 (by decide +kernel))
private theorem p84961 : Nat.Prime 84961 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p7040887993 : Nat.Prime 7040887993 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (1151, 1), (84961, 1)]) (.cons p2 (.cons p3 (.cons p1151 (.cons p84961 .nil)))) (by decide +kernel)
private theorem p51020929 : Nat.Prime 51020929 :=
  certified_prime (a:=31) (f:=[(2, 7), (3, 4), (7, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p7040888203 : Nat.Prime 7040888203 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (51020929, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p51020929 .nil)))) (by decide +kernel)
private theorem row20976 : Covered 20976 20977 :=
  one (certified_pair (j:=20976) (d:=105) p7040887993 p7040888203 (by decide +kernel))
private theorem p125742131 : Nat.Prime 125742131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (179, 1), (199, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p199 (.cons p353 .nil))))) (by decide +kernel)
private theorem p7041559337 : Nat.Prime 7041559337 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (125742131, 1)]) (.cons p2 (.cons p7 (.cons p125742131 .nil))) (by decide +kernel)
private theorem p554453 : Nat.Prime 554453 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (1429, 1)]) (.cons p2 (.cons p97 (.cons p1429 .nil))) (by decide +kernel)
private theorem p1108907 : Nat.Prime 1108907 :=
  certified_prime (a:=2) (f:=[(2, 1), (554453, 1)]) (.cons p2 (.cons p554453 .nil)) (by decide +kernel)
private theorem p7041559451 : Nat.Prime 7041559451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (127, 1), (1108907, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p1108907 .nil)))) (by decide +kernel)
private theorem row20977 : Covered 20977 20978 :=
  one (certified_pair (j:=20977) (d:=57) p7041559337 p7041559451 (by decide +kernel))
private theorem p624311 : Nat.Prime 624311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (149, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p419 .nil)))) (by decide +kernel)
private theorem p3745867 : Nat.Prime 3745867 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (624311, 1)]) (.cons p2 (.cons p3 (.cons p624311 .nil))) (by decide +kernel)
private theorem p3521114981 : Nat.Prime 3521114981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (3745867, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p3745867 .nil)))) (by decide +kernel)
private theorem p7042229963 : Nat.Prime 7042229963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3521114981, 1)]) (.cons p2 (.cons p3521114981 .nil)) (by decide +kernel)
private theorem p9533 : Nat.Prime 9533 :=
  certified_prime (a:=2) (f:=[(2, 2), (2383, 1)]) (.cons p2 (.cons p2383 .nil)) (by decide +kernel)
private theorem p514783 : Nat.Prime 514783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (9533, 1)]) (.cons p2 (.cons p3 (.cons p9533 .nil))) (by decide +kernel)
private theorem p176055787 : Nat.Prime 176055787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (514783, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p514783 .nil)))) (by decide +kernel)
private theorem p7042231481 : Nat.Prime 7042231481 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (176055787, 1)]) (.cons p2 (.cons p5 (.cons p176055787 .nil))) (by decide +kernel)
private theorem row20978 : Covered 20978 20979 :=
  one (certified_pair (j:=20978) (d:=759) p7042229963 p7042231481 (by decide +kernel))
private theorem p51971 : Nat.Prime 51971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5197, 1)]) (.cons p2 (.cons p5 (.cons p5197 .nil))) (by decide +kernel)
private theorem p7042902037 : Nat.Prime 7042902037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (491, 1), (51971, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p491 (.cons p51971 .nil))))) (by decide +kernel)
private theorem p3113573 : Nat.Prime 3113573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 2), (919, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p919 .nil)))) (by decide +kernel)
private theorem p7042902127 : Nat.Prime 7042902127 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (3113573, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p3113573 .nil))))) (by decide +kernel)
private theorem row20979 : Covered 20979 20980 :=
  one (certified_pair (j:=20979) (d:=45) p7042902037 p7042902127 (by decide +kernel))
private theorem p52563977 : Nat.Prime 52563977 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (311, 1), (571, 1)]) (.cons p2 (.cons p37 (.cons p311 (.cons p571 .nil)))) (by decide +kernel)
private theorem p7043572919 : Nat.Prime 7043572919 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (67, 1), (52563977, 1)]) (.cons p2 (.cons p67 (.cons p52563977 .nil))) (by decide +kernel)
private theorem p4691 : Nat.Prime 4691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7043574029 : Nat.Prime 7043574029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (71, 1), (311, 1), (4691, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p311 (.cons p4691 .nil))))) (by decide +kernel)
private theorem row20980 : Covered 20980 20981 :=
  one (certified_pair (j:=20980) (d:=555) p7043572919 p7043574029 (by decide +kernel))
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p175291 : Nat.Prime 175291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (5843, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5843 .nil)))) (by decide +kernel)
private theorem p7044244127 : Nat.Prime 7044244127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (71, 1), (283, 1), (175291, 1)]) (.cons p2 (.cons p71 (.cons p283 (.cons p175291 .nil)))) (by decide +kernel)
private theorem p42323 : Nat.Prime 42323 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3023, 1)]) (.cons p2 (.cons p7 (.cons p3023 .nil))) (by decide +kernel)
private theorem p1269691 : Nat.Prime 1269691 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (42323, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p42323 .nil)))) (by decide +kernel)
private theorem p7044245669 : Nat.Prime 7044245669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (73, 1), (1269691, 1)]) (.cons p2 (.cons p19 (.cons p73 (.cons p1269691 .nil)))) (by decide +kernel)
private theorem row20981 : Covered 20981 20982 :=
  one (certified_pair (j:=20981) (d:=771) p7044244127 p7044245669 (by decide +kernel))
private theorem p362281 : Nat.Prime 362281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (3019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3019 .nil)))) (by decide +kernel)
private theorem p7044916327 : Nat.Prime 7044916327 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (463, 1), (362281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p463 (.cons p362281 .nil))))) (by decide +kernel)
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p7044916381 : Nat.Prime 7044916381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (107, 1), (173, 1), (6343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p173 (.cons p6343 .nil)))))) (by decide +kernel)
private theorem row20982 : Covered 20982 20983 :=
  one (certified_pair (j:=20982) (d:=27) p7044916327 p7044916381 (by decide +kernel))
private theorem p176139679 : Nat.Prime 176139679 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (29, 1), (7079, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p29 (.cons p7079 .nil)))))) (by decide +kernel)
private theorem p7045587161 : Nat.Prime 7045587161 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (176139679, 1)]) (.cons p2 (.cons p5 (.cons p176139679 .nil))) (by decide +kernel)
private theorem p56167 : Nat.Prime 56167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p251628161 : Nat.Prime 251628161 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1), (56167, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p56167 .nil)))) (by decide +kernel)
private theorem p503256323 : Nat.Prime 503256323 :=
  certified_prime (a:=2) (f:=[(2, 1), (251628161, 1)]) (.cons p2 (.cons p251628161 .nil)) (by decide +kernel)
private theorem p7045588523 : Nat.Prime 7045588523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (503256323, 1)]) (.cons p2 (.cons p7 (.cons p503256323 .nil))) (by decide +kernel)
private theorem row20983 : Covered 20983 20984 :=
  one (certified_pair (j:=20983) (d:=681) p7045587161 p7045588523 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p7046259191 : Nat.Prime 7046259191 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (241, 1), (1307, 1), (2237, 1)]) (.cons p2 (.cons p5 (.cons p241 (.cons p1307 (.cons p2237 .nil))))) (by decide +kernel)
private theorem p47713 : Nat.Prime 47713 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1908521 : Nat.Prime 1908521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (47713, 1)]) (.cons p2 (.cons p5 (.cons p47713 .nil))) (by decide +kernel)
private theorem p7046259533 : Nat.Prime 7046259533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (71, 1), (1908521, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p1908521 .nil)))) (by decide +kernel)
private theorem row20984 : Covered 20984 20985 :=
  one (certified_pair (j:=20984) (d:=171) p7046259191 p7046259533 (by decide +kernel))
private theorem p4673 : Nat.Prime 4673 :=
  certified_prime (a:=3) (f:=[(2, 6), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p7046930731 : Nat.Prime 7046930731 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (43, 1), (167, 1), (4673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p167 (.cons p4673 .nil))))))) (by decide +kernel)
private theorem p7046931097 : Nat.Prime 7046931097 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 3), (29, 1), (109, 1), (10321, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p109 (.cons p10321 .nil))))) (by decide +kernel)
private theorem row20985 : Covered 20985 20986 :=
  one (certified_pair (j:=20985) (d:=183) p7046930731 p7046931097 (by decide +kernel))
private theorem p6277 : Nat.Prime 6277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p9203 : Nat.Prime 9203 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p43 (.cons p107 .nil))) (by decide +kernel)
private theorem p7047602183 : Nat.Prime 7047602183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (61, 1), (6277, 1), (9203, 1)]) (.cons p2 (.cons p61 (.cons p6277 (.cons p9203 .nil)))) (by decide +kernel)
private theorem p7047602813 : Nat.Prime 7047602813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (47, 1), (5101, 1), (7349, 1)]) (.cons p2 (.cons p47 (.cons p5101 (.cons p7349 .nil)))) (by decide +kernel)
private theorem row20986 : Covered 20986 20987 :=
  one (certified_pair (j:=20986) (d:=315) p7047602183 p7047602813 (by decide +kernel))
private theorem p26293 : Nat.Prime 26293 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p105173 : Nat.Prime 105173 :=
  certified_prime (a:=2) (f:=[(2, 2), (26293, 1)]) (.cons p2 (.cons p26293 .nil)) (by decide +kernel)
private theorem p7048273769 : Nat.Prime 7048273769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (8377, 1), (105173, 1)]) (.cons p2 (.cons p8377 (.cons p105173 .nil))) (by decide +kernel)
private theorem p7297 : Nat.Prime 7297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p10061 : Nat.Prime 10061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p20123 : Nat.Prime 20123 :=
  certified_prime (a:=2) (f:=[(2, 1), (10061, 1)]) (.cons p2 (.cons p10061 .nil)) (by decide +kernel)
private theorem p120739 : Nat.Prime 120739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20123, 1)]) (.cons p2 (.cons p3 (.cons p20123 .nil))) (by decide +kernel)
private theorem p482957 : Nat.Prime 482957 :=
  certified_prime (a:=2) (f:=[(2, 2), (120739, 1)]) (.cons p2 (.cons p120739 .nil)) (by decide +kernel)
private theorem p7048274459 : Nat.Prime 7048274459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7297, 1), (482957, 1)]) (.cons p2 (.cons p7297 (.cons p482957 .nil))) (by decide +kernel)
private theorem row20987 : Covered 20987 20988 :=
  one (certified_pair (j:=20987) (d:=345) p7048273769 p7048274459 (by decide +kernel))
private theorem p7048945201 : Nat.Prime 7048945201 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (379, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p379 (.cons p1409 .nil)))))) (by decide +kernel)
private theorem p6997 : Nat.Prime 6997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p11866913 : Nat.Prime 11866913 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1), (6997, 1)]) (.cons p2 (.cons p53 (.cons p6997 .nil))) (by decide +kernel)
private theorem p7048946323 : Nat.Prime 7048946323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (11866913, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p11866913 .nil)))) (by decide +kernel)
private theorem row20988 : Covered 20988 20989 :=
  one (certified_pair (j:=20988) (d:=561) p7048945201 p7048946323 (by decide +kernel))
private theorem p4861 : Nat.Prime 4861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11015027 : Nat.Prime 11015027 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1), (4861, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p4861 .nil)))) (by decide +kernel)
private theorem p220300541 : Nat.Prime 220300541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11015027, 1)]) (.cons p2 (.cons p5 (.cons p11015027 .nil))) (by decide +kernel)
private theorem p7049617313 : Nat.Prime 7049617313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (220300541, 1)]) (.cons p2 (.cons p220300541 .nil)) (by decide +kernel)
private theorem p10141 : Nat.Prime 10141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p704961757 : Nat.Prime 704961757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1931, 1), (10141, 1)]) (.cons p2 (.cons p3 (.cons p1931 (.cons p10141 .nil)))) (by decide +kernel)
private theorem p7049617571 : Nat.Prime 7049617571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (704961757, 1)]) (.cons p2 (.cons p5 (.cons p704961757 .nil))) (by decide +kernel)
private theorem row20989 : Covered 20989 20990 :=
  one (certified_pair (j:=20989) (d:=129) p7049617313 p7049617571 (by decide +kernel))
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p12347 : Nat.Prime 12347 :=
  certified_prime (a:=2) (f:=[(2, 1), (6173, 1)]) (.cons p2 (.cons p6173 .nil)) (by decide +kernel)
private theorem p1950827 : Nat.Prime 1950827 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (12347, 1)]) (.cons p2 (.cons p79 (.cons p12347 .nil))) (by decide +kernel)
private theorem p7050288779 : Nat.Prime 7050288779 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (139, 1), (1950827, 1)]) (.cons p2 (.cons p13 (.cons p139 (.cons p1950827 .nil)))) (by decide +kernel)
private theorem p30389179 : Nat.Prime 30389179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1987, 1), (2549, 1)]) (.cons p2 (.cons p3 (.cons p1987 (.cons p2549 .nil)))) (by decide +kernel)
private theorem p7050289529 : Nat.Prime 7050289529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (30389179, 1)]) (.cons p2 (.cons p29 (.cons p30389179 .nil))) (by decide +kernel)
private theorem row20990 : Covered 20990 20991 :=
  one (certified_pair (j:=20990) (d:=375) p7050288779 p7050289529 (by decide +kernel))
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p7050960577 : Nat.Prime 7050960577 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 4), (11, 1), (53, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p2333 .nil))))) (by decide +kernel)
private theorem p12289 : Nat.Prime 12289 :=
  certified_prime (a:=11) (f:=[(2, 12), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7050961219 : Nat.Prime 7050961219 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (719, 1), (12289, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p719 (.cons p12289 .nil)))))) (by decide +kernel)
private theorem row20991 : Covered 20991 20992 :=
  one (certified_pair (j:=20991) (d:=321) p7050960577 p7050961219 (by decide +kernel))

theorem block20480 : Covered 20480 20992 :=
  (join (join (join (join (join (join (join (join (join row20480 row20481) (join row20482 row20483)) (join (join row20484 row20485) (join row20486 row20487))) (join (join (join row20488 row20489) (join row20490 row20491)) (join (join row20492 row20493) (join row20494 row20495)))) (join (join (join (join row20496 row20497) (join row20498 row20499)) (join (join row20500 row20501) (join row20502 row20503))) (join (join (join row20504 row20505) (join row20506 row20507)) (join (join row20508 row20509) (join row20510 row20511))))) (join (join (join (join (join row20512 row20513) (join row20514 row20515)) (join (join row20516 row20517) (join row20518 row20519))) (join (join (join row20520 row20521) (join row20522 row20523)) (join (join row20524 row20525) (join row20526 row20527)))) (join (join (join (join row20528 row20529) (join row20530 row20531)) (join (join row20532 row20533) (join row20534 row20535))) (join (join (join row20536 row20537) (join row20538 row20539)) (join (join row20540 row20541) (join row20542 row20543)))))) (join (join (join (join (join (join row20544 row20545) (join row20546 row20547)) (join (join row20548 row20549) (join row20550 row20551))) (join (join (join row20552 row20553) (join row20554 row20555)) (join (join row20556 row20557) (join row20558 row20559)))) (join (join (join (join row20560 row20561) (join row20562 row20563)) (join (join row20564 row20565) (join row20566 row20567))) (join (join (join row20568 row20569) (join row20570 row20571)) (join (join row20572 row20573) (join row20574 row20575))))) (join (join (join (join (join row20576 row20577) (join row20578 row20579)) (join (join row20580 row20581) (join row20582 row20583))) (join (join (join row20584 row20585) (join row20586 row20587)) (join (join row20588 row20589) (join row20590 row20591)))) (join (join (join (join row20592 row20593) (join row20594 row20595)) (join (join row20596 row20597) (join row20598 row20599))) (join (join (join row20600 row20601) (join row20602 row20603)) (join (join row20604 row20605) (join row20606 row20607))))))) (join (join (join (join (join (join (join row20608 row20609) (join row20610 row20611)) (join (join row20612 row20613) (join row20614 row20615))) (join (join (join row20616 row20617) (join row20618 row20619)) (join (join row20620 row20621) (join row20622 row20623)))) (join (join (join (join row20624 row20625) (join row20626 row20627)) (join (join row20628 row20629) (join row20630 row20631))) (join (join (join row20632 row20633) (join row20634 row20635)) (join (join row20636 row20637) (join row20638 row20639))))) (join (join (join (join (join row20640 row20641) (join row20642 row20643)) (join (join row20644 row20645) (join row20646 row20647))) (join (join (join row20648 row20649) (join row20650 row20651)) (join (join row20652 row20653) (join row20654 row20655)))) (join (join (join (join row20656 row20657) (join row20658 row20659)) (join (join row20660 row20661) (join row20662 row20663))) (join (join (join row20664 row20665) (join row20666 row20667)) (join (join row20668 row20669) (join row20670 row20671)))))) (join (join (join (join (join (join row20672 row20673) (join row20674 row20675)) (join (join row20676 row20677) (join row20678 row20679))) (join (join (join row20680 row20681) (join row20682 row20683)) (join (join row20684 row20685) (join row20686 row20687)))) (join (join (join (join row20688 row20689) (join row20690 row20691)) (join (join row20692 row20693) (join row20694 row20695))) (join (join (join row20696 row20697) (join row20698 row20699)) (join (join row20700 row20701) (join row20702 row20703))))) (join (join (join (join (join row20704 row20705) (join row20706 row20707)) (join (join row20708 row20709) (join row20710 row20711))) (join (join (join row20712 row20713) (join row20714 row20715)) (join (join row20716 row20717) (join row20718 row20719)))) (join (join (join (join row20720 row20721) (join row20722 row20723)) (join (join row20724 row20725) (join row20726 row20727))) (join (join (join row20728 row20729) (join row20730 row20731)) (join (join row20732 row20733) (join row20734 row20735)))))))) (join (join (join (join (join (join (join (join row20736 row20737) (join row20738 row20739)) (join (join row20740 row20741) (join row20742 row20743))) (join (join (join row20744 row20745) (join row20746 row20747)) (join (join row20748 row20749) (join row20750 row20751)))) (join (join (join (join row20752 row20753) (join row20754 row20755)) (join (join row20756 row20757) (join row20758 row20759))) (join (join (join row20760 row20761) (join row20762 row20763)) (join (join row20764 row20765) (join row20766 row20767))))) (join (join (join (join (join row20768 row20769) (join row20770 row20771)) (join (join row20772 row20773) (join row20774 row20775))) (join (join (join row20776 row20777) (join row20778 row20779)) (join (join row20780 row20781) (join row20782 row20783)))) (join (join (join (join row20784 row20785) (join row20786 row20787)) (join (join row20788 row20789) (join row20790 row20791))) (join (join (join row20792 row20793) (join row20794 row20795)) (join (join row20796 row20797) (join row20798 row20799)))))) (join (join (join (join (join (join row20800 row20801) (join row20802 row20803)) (join (join row20804 row20805) (join row20806 row20807))) (join (join (join row20808 row20809) (join row20810 row20811)) (join (join row20812 row20813) (join row20814 row20815)))) (join (join (join (join row20816 row20817) (join row20818 row20819)) (join (join row20820 row20821) (join row20822 row20823))) (join (join (join row20824 row20825) (join row20826 row20827)) (join (join row20828 row20829) (join row20830 row20831))))) (join (join (join (join (join row20832 row20833) (join row20834 row20835)) (join (join row20836 row20837) (join row20838 row20839))) (join (join (join row20840 row20841) (join row20842 row20843)) (join (join row20844 row20845) (join row20846 row20847)))) (join (join (join (join row20848 row20849) (join row20850 row20851)) (join (join row20852 row20853) (join row20854 row20855))) (join (join (join row20856 row20857) (join row20858 row20859)) (join (join row20860 row20861) (join row20862 row20863))))))) (join (join (join (join (join (join (join row20864 row20865) (join row20866 row20867)) (join (join row20868 row20869) (join row20870 row20871))) (join (join (join row20872 row20873) (join row20874 row20875)) (join (join row20876 row20877) (join row20878 row20879)))) (join (join (join (join row20880 row20881) (join row20882 row20883)) (join (join row20884 row20885) (join row20886 row20887))) (join (join (join row20888 row20889) (join row20890 row20891)) (join (join row20892 row20893) (join row20894 row20895))))) (join (join (join (join (join row20896 row20897) (join row20898 row20899)) (join (join row20900 row20901) (join row20902 row20903))) (join (join (join row20904 row20905) (join row20906 row20907)) (join (join row20908 row20909) (join row20910 row20911)))) (join (join (join (join row20912 row20913) (join row20914 row20915)) (join (join row20916 row20917) (join row20918 row20919))) (join (join (join row20920 row20921) (join row20922 row20923)) (join (join row20924 row20925) (join row20926 row20927)))))) (join (join (join (join (join (join row20928 row20929) (join row20930 row20931)) (join (join row20932 row20933) (join row20934 row20935))) (join (join (join row20936 row20937) (join row20938 row20939)) (join (join row20940 row20941) (join row20942 row20943)))) (join (join (join (join row20944 row20945) (join row20946 row20947)) (join (join row20948 row20949) (join row20950 row20951))) (join (join (join row20952 row20953) (join row20954 row20955)) (join (join row20956 row20957) (join row20958 row20959))))) (join (join (join (join (join row20960 row20961) (join row20962 row20963)) (join (join row20964 row20965) (join row20966 row20967))) (join (join (join row20968 row20969) (join row20970 row20971)) (join (join row20972 row20973) (join row20974 row20975)))) (join (join (join (join row20976 row20977) (join row20978 row20979)) (join (join row20980 row20981) (join row20982 row20983))) (join (join (join row20984 row20985) (join row20986 row20987)) (join (join row20988 row20989) (join row20990 row20991)))))))))

end Erdos470PrimePairs.Finite
