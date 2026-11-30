module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p31019 : Nat.Prime 31019 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1193, 1)]) (.cons p2 (.cons p13 (.cons p1193 .nil))) (by decide +kernel)
private theorem p507781031 : Nat.Prime 507781031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1637, 1), (31019, 1)]) (.cons p2 (.cons p5 (.cons p1637 (.cons p31019 .nil)))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p126945319 : Nat.Prime 126945319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (149, 2), (953, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p953 .nil)))) (by decide +kernel)
private theorem p507781277 : Nat.Prime 507781277 :=
  certified_prime (a:=2) (f:=[(2, 2), (126945319, 1)]) (.cons p2 (.cons p126945319 .nil)) (by decide +kernel)
private theorem row5632 : Covered 5632 5633 :=
  one (certified_pair (j:=5632) (d:=123) p507781031 p507781277 (by decide +kernel))
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1221061 : Nat.Prime 1221061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p433 .nil))))) (by decide +kernel)
private theorem p19536977 : Nat.Prime 19536977 :=
  certified_prime (a:=3) (f:=[(2, 4), (1221061, 1)]) (.cons p2 (.cons p1221061 .nil)) (by decide +kernel)
private theorem p507961403 : Nat.Prime 507961403 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (19536977, 1)]) (.cons p2 (.cons p13 (.cons p19536977 .nil))) (by decide +kernel)
private theorem p976849 : Nat.Prime 976849 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (47, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p433 .nil)))) (by decide +kernel)
private theorem p507961481 : Nat.Prime 507961481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (976849, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p976849 .nil)))) (by decide +kernel)
private theorem row5633 : Covered 5633 5634 :=
  one (certified_pair (j:=5633) (d:=39) p507961403 p507961481 (by decide +kernel))
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p508141663 : Nat.Prime 508141663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1), (19, 1), (5351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 (.cons p5351 .nil)))))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p18371 : Nat.Prime 18371 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p167 .nil)))) (by decide +kernel)
private theorem p508141861 : Nat.Prime 508141861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (461, 1), (18371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 (.cons p18371 .nil))))) (by decide +kernel)
private theorem row5634 : Covered 5634 5635 :=
  one (certified_pair (j:=5634) (d:=99) p508141663 p508141861 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p508322081 : Nat.Prime 508322081 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (7, 2), (23, 1), (2819, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p2819 .nil))))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p12073 : Nat.Prime 12073 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p917549 : Nat.Prime 917549 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (12073, 1)]) (.cons p2 (.cons p19 (.cons p12073 .nil))) (by decide +kernel)
private theorem p508322147 : Nat.Prime 508322147 :=
  certified_prime (a:=2) (f:=[(2, 1), (277, 1), (917549, 1)]) (.cons p2 (.cons p277 (.cons p917549 .nil))) (by decide +kernel)
private theorem row5635 : Covered 5635 5636 :=
  one (certified_pair (j:=5635) (d:=33) p508322081 p508322147 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p38593 : Nat.Prime 38593 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p2084023 : Nat.Prime 2084023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (38593, 1)]) (.cons p2 (.cons p3 (.cons p38593 .nil))) (by decide +kernel)
private theorem p508501613 : Nat.Prime 508501613 :=
  certified_prime (a:=3) (f:=[(2, 2), (61, 1), (2084023, 1)]) (.cons p2 (.cons p61 (.cons p2084023 .nil))) (by decide +kernel)
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p57251 : Nat.Prime 57251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (229, 1)]) (.cons p2 (.cons p5 (.cons p229 .nil))) (by decide +kernel)
private theorem p508503383 : Nat.Prime 508503383 :=
  certified_prime (a:=5) (f:=[(2, 1), (4441, 1), (57251, 1)]) (.cons p2 (.cons p4441 (.cons p57251 .nil))) (by decide +kernel)
private theorem row5636 : Covered 5636 5637 :=
  one (certified_pair (j:=5636) (d:=885) p508501613 p508503383 (by decide +kernel))
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p28260161 : Nat.Prime 28260161 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (47, 1), (1879, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1879 .nil)))) (by decide +kernel)
private theorem p508682899 : Nat.Prime 508682899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (28260161, 1)]) (.cons p2 (.cons p3 (.cons p28260161 .nil))) (by decide +kernel)
private theorem p67933 : Nat.Prime 67933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p815197 : Nat.Prime 815197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67933, 1)]) (.cons p2 (.cons p3 (.cons p67933 .nil))) (by decide +kernel)
private theorem p508682929 : Nat.Prime 508682929 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (815197, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p815197 .nil)))) (by decide +kernel)
private theorem row5637 : Covered 5637 5638 :=
  one (certified_pair (j:=5637) (d:=15) p508682899 p508682929 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p11519 : Nat.Prime 11519 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p63607919 : Nat.Prime 63607919 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (251, 1), (11519, 1)]) (.cons p2 (.cons p11 (.cons p251 (.cons p11519 .nil)))) (by decide +kernel)
private theorem p508863353 : Nat.Prime 508863353 :=
  certified_prime (a:=3) (f:=[(2, 3), (63607919, 1)]) (.cons p2 (.cons p63607919 .nil)) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p10639 : Nat.Prime 10639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p508863371 : Nat.Prime 508863371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4783, 1), (10639, 1)]) (.cons p2 (.cons p5 (.cons p4783 (.cons p10639 .nil)))) (by decide +kernel)
private theorem row5638 : Covered 5638 5639 :=
  one (certified_pair (j:=5638) (d:=9) p508863353 p508863371 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p242171 : Nat.Prime 242171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (61, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p397 .nil)))) (by decide +kernel)
private theorem p509043443 : Nat.Prime 509043443 :=
  certified_prime (a:=2) (f:=[(2, 1), (1051, 1), (242171, 1)]) (.cons p2 (.cons p1051 (.cons p242171 .nil))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p40529 : Nat.Prime 40529 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (149, 1)]) (.cons p2 (.cons p17 (.cons p149 .nil))) (by decide +kernel)
private theorem p509044241 : Nat.Prime 509044241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (157, 1), (40529, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p40529 .nil)))) (by decide +kernel)
private theorem row5639 : Covered 5639 5640 :=
  one (certified_pair (j:=5639) (d:=399) p509043443 p509044241 (by decide +kernel))
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p6528517 : Nat.Prime 6528517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (131, 1), (4153, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p4153 .nil)))) (by decide +kernel)
private theorem p509224327 : Nat.Prime 509224327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (6528517, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6528517 .nil)))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1212439 : Nat.Prime 1212439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (397, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p397 (.cons p509 .nil)))) (by decide +kernel)
private theorem p509224381 : Nat.Prime 509224381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1212439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1212439 .nil))))) (by decide +kernel)
private theorem row5640 : Covered 5640 5641 :=
  one (certified_pair (j:=5640) (d:=27) p509224327 p509224381 (by decide +kernel))
private theorem p5477 : Nat.Prime 5477 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5813 : Nat.Prime 5813 :=
  certified_prime (a:=2) (f:=[(2, 2), (1453, 1)]) (.cons p2 (.cons p1453 .nil)) (by decide +kernel)
private theorem p509404817 : Nat.Prime 509404817 :=
  certified_prime (a:=3) (f:=[(2, 4), (5477, 1), (5813, 1)]) (.cons p2 (.cons p5477 (.cons p5813 .nil))) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p3587359 : Nat.Prime 3587359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (29, 1), (53, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p53 (.cons p389 .nil))))) (by decide +kernel)
private theorem p509404979 : Nat.Prime 509404979 :=
  certified_prime (a:=6) (f:=[(2, 1), (71, 1), (3587359, 1)]) (.cons p2 (.cons p71 (.cons p3587359 .nil))) (by decide +kernel)
private theorem row5641 : Covered 5641 5642 :=
  one (certified_pair (j:=5641) (d:=81) p509404817 p509404979 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p8297 : Nat.Prime 8297 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p61 .nil))) (by decide +kernel)
private theorem p509585147 : Nat.Prime 509585147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (107, 1), (8297, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p107 (.cons p8297 .nil))))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p2547929 : Nat.Prime 2547929 :=
  certified_prime (a:=3) (f:=[(2, 3), (293, 1), (1087, 1)]) (.cons p2 (.cons p293 (.cons p1087 .nil))) (by decide +kernel)
private theorem p509585801 : Nat.Prime 509585801 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (2547929, 1)]) (.cons p2 (.cons p5 (.cons p2547929 .nil))) (by decide +kernel)
private theorem row5642 : Covered 5642 5643 :=
  one (certified_pair (j:=5642) (d:=327) p509585147 p509585801 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p999541 : Nat.Prime 999541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p617 .nil)))) (by decide +kernel)
private theorem p509765911 : Nat.Prime 509765911 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (999541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p999541 .nil))))) (by decide +kernel)
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p509766253 : Nat.Prime 509766253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4889, 1), (8689, 1)]) (.cons p2 (.cons p3 (.cons p4889 (.cons p8689 .nil)))) (by decide +kernel)
private theorem row5643 : Covered 5643 5644 :=
  one (certified_pair (j:=5643) (d:=171) p509765911 p509766253 (by decide +kernel))
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p509946191 : Nat.Prime 509946191 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (13, 1), (83, 1), (167, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83 (.cons p167 (.cons p283 .nil)))))) (by decide +kernel)
private theorem p4396097 : Nat.Prime 4396097 :=
  certified_prime (a:=3) (f:=[(2, 6), (149, 1), (461, 1)]) (.cons p2 (.cons p149 (.cons p461 .nil))) (by decide +kernel)
private theorem p509947253 : Nat.Prime 509947253 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (4396097, 1)]) (.cons p2 (.cons p29 (.cons p4396097 .nil))) (by decide +kernel)
private theorem row5644 : Covered 5644 5645 :=
  one (certified_pair (j:=5644) (d:=531) p509946191 p509947253 (by decide +kernel))
private theorem p303647 : Nat.Prime 303647 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p18218821 : Nat.Prime 18218821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (303647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p303647 .nil)))) (by decide +kernel)
private theorem p510126989 : Nat.Prime 510126989 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (18218821, 1)]) (.cons p2 (.cons p7 (.cons p18218821 .nil))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p694997 : Nat.Prime 694997 :=
  certified_prime (a:=2) (f:=[(2, 2), (293, 1), (593, 1)]) (.cons p2 (.cons p293 (.cons p593 .nil))) (by decide +kernel)
private theorem p510127799 : Nat.Prime 510127799 :=
  certified_prime (a:=11) (f:=[(2, 1), (367, 1), (694997, 1)]) (.cons p2 (.cons p367 (.cons p694997 .nil))) (by decide +kernel)
private theorem row5645 : Covered 5645 5646 :=
  one (certified_pair (j:=5645) (d:=405) p510126989 p510127799 (by decide +kernel))
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p6089 : Nat.Prime 6089 :=
  certified_prime (a:=3) (f:=[(2, 3), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p438409 : Nat.Prime 438409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (6089, 1)]) (.cons p2 (.cons p3 (.cons p6089 .nil))) (by decide +kernel)
private theorem p510308077 : Nat.Prime 510308077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (97, 1), (438409, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p438409 .nil)))) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p510308119 : Nat.Prime 510308119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (1163, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1163 (.cons p1283 .nil))))) (by decide +kernel)
private theorem row5646 : Covered 5646 5647 :=
  one (certified_pair (j:=5646) (d:=21) p510308077 p510308119 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p13711 : Nat.Prime 13711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 .nil)))) (by decide +kernel)
private theorem p712973 : Nat.Prime 712973 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (13711, 1)]) (.cons p2 (.cons p13 (.cons p13711 .nil))) (by decide +kernel)
private theorem p510488669 : Nat.Prime 510488669 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (712973, 1)]) (.cons p2 (.cons p179 (.cons p712973 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p41981 : Nat.Prime 41981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2099, 1)]) (.cons p2 (.cons p5 (.cons p2099 .nil))) (by decide +kernel)
private theorem p13433921 : Nat.Prime 13433921 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (41981, 1)]) (.cons p2 (.cons p5 (.cons p41981 .nil))) (by decide +kernel)
private theorem p510488999 : Nat.Prime 510488999 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (13433921, 1)]) (.cons p2 (.cons p19 (.cons p13433921 .nil))) (by decide +kernel)
private theorem row5647 : Covered 5647 5648 :=
  one (certified_pair (j:=5647) (d:=165) p510488669 p510488999 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p510669461 : Nat.Prime 510669461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (491, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p19 (.cons p23 (.cons p491 .nil))))))) (by decide +kernel)
private theorem p3881 : Nat.Prime 3881 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p510669743 : Nat.Prime 510669743 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (3881, 1), (5981, 1)]) (.cons p2 (.cons p11 (.cons p3881 (.cons p5981 .nil)))) (by decide +kernel)
private theorem row5648 : Covered 5648 5649 :=
  one (certified_pair (j:=5648) (d:=141) p510669461 p510669743 (by decide +kernel))
private theorem p645013 : Nat.Prime 645013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p510850297 : Nat.Prime 510850297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (645013, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p645013 .nil)))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p66569 : Nat.Prime 66569 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (157, 1)]) (.cons p2 (.cons p53 (.cons p157 .nil))) (by decide +kernel)
private theorem p510850507 : Nat.Prime 510850507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1279, 1), (66569, 1)]) (.cons p2 (.cons p3 (.cons p1279 (.cons p66569 .nil)))) (by decide +kernel)
private theorem row5649 : Covered 5649 5650 :=
  one (certified_pair (j:=5649) (d:=105) p510850297 p510850507 (by decide +kernel))
private theorem p53299 : Nat.Prime 53299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p5436499 : Nat.Prime 5436499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (53299, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53299 .nil)))) (by decide +kernel)
private theorem p511030907 : Nat.Prime 511030907 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (5436499, 1)]) (.cons p2 (.cons p47 (.cons p5436499 .nil))) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p57809 : Nat.Prime 57809 :=
  certified_prime (a:=3) (f:=[(2, 4), (3613, 1)]) (.cons p2 (.cons p3613 .nil)) (by decide +kernel)
private theorem p511031561 : Nat.Prime 511031561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (17, 1), (57809, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p57809 .nil))))) (by decide +kernel)
private theorem row5650 : Covered 5650 5651 :=
  one (certified_pair (j:=5650) (d:=327) p511030907 p511031561 (by decide +kernel))
private theorem p102079 : Nat.Prime 102079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (53, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p107 .nil)))) (by decide +kernel)
private theorem p511211633 : Nat.Prime 511211633 :=
  certified_prime (a:=3) (f:=[(2, 4), (313, 1), (102079, 1)]) (.cons p2 (.cons p313 (.cons p102079 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p138841 : Nat.Prime 138841 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p89 .nil))))) (by decide +kernel)
private theorem p511212563 : Nat.Prime 511212563 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (263, 1), (138841, 1)]) (.cons p2 (.cons p7 (.cons p263 (.cons p138841 .nil)))) (by decide +kernel)
private theorem row5651 : Covered 5651 5652 :=
  one (certified_pair (j:=5651) (d:=465) p511211633 p511212563 (by decide +kernel))
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p2185439 : Nat.Prime 2185439 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (101, 1), (349, 1)]) (.cons p2 (.cons p31 (.cons p101 (.cons p349 .nil)))) (by decide +kernel)
private theorem p511392727 : Nat.Prime 511392727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (13, 1), (2185439, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2185439 .nil)))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p511393261 : Nat.Prime 511393261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (271, 1), (4493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p271 (.cons p4493 .nil)))))) (by decide +kernel)
private theorem row5652 : Covered 5652 5653 :=
  one (certified_pair (j:=5652) (d:=267) p511392727 p511393261 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p15461 : Nat.Prime 15461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (773, 1)]) (.cons p2 (.cons p5 (.cons p773 .nil))) (by decide +kernel)
private theorem p2721137 : Nat.Prime 2721137 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (15461, 1)]) (.cons p2 (.cons p11 (.cons p15461 .nil))) (by decide +kernel)
private theorem p511573757 : Nat.Prime 511573757 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (2721137, 1)]) (.cons p2 (.cons p47 (.cons p2721137 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p817211 : Nat.Prime 817211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (1151, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p511574087 : Nat.Prime 511574087 :=
  certified_prime (a:=5) (f:=[(2, 1), (313, 1), (817211, 1)]) (.cons p2 (.cons p313 (.cons p817211 .nil))) (by decide +kernel)
private theorem row5653 : Covered 5653 5654 :=
  one (certified_pair (j:=5653) (d:=165) p511573757 p511574087 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p127747 : Nat.Prime 127747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p151 .nil)))) (by decide +kernel)
private theorem p511754483 : Nat.Prime 511754483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2003, 1), (127747, 1)]) (.cons p2 (.cons p2003 (.cons p127747 .nil))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p511755281 : Nat.Prime 511755281 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1), (137, 1), (881, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p137 (.cons p881 .nil))))) (by decide +kernel)
private theorem row5654 : Covered 5654 5655 :=
  one (certified_pair (j:=5654) (d:=399) p511754483 p511755281 (by decide +kernel))
private theorem p17064529 : Nat.Prime 17064529 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (23, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p29 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p511935871 : Nat.Prime 511935871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17064529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17064529 .nil)))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p511935877 : Nat.Prime 511935877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 6), (419, 2)]) (.cons p2 (.cons p3 (.cons p419 .nil))) (by decide +kernel)
private theorem row5655 : Covered 5655 5656 :=
  one (certified_pair (j:=5655) (d:=3) p511935871 p511935877 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p16453 : Nat.Prime 16453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p512116079 : Nat.Prime 512116079 :=
  certified_prime (a:=13) (f:=[(2, 1), (79, 1), (197, 1), (16453, 1)]) (.cons p2 (.cons p79 (.cons p197 (.cons p16453 .nil)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p512117717 : Nat.Prime 512117717 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (41, 1), (67, 1), (223, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p41 (.cons p67 (.cons p223 .nil)))))) (by decide +kernel)
private theorem row5656 : Covered 5656 5657 :=
  one (certified_pair (j:=5656) (d:=819) p512116079 p512117717 (by decide +kernel))
private theorem p764623 : Nat.Prime 764623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (107, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p397 .nil)))) (by decide +kernel)
private theorem p512297411 : Nat.Prime 512297411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (67, 1), (764623, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p764623 .nil)))) (by decide +kernel)
private theorem p512298497 : Nat.Prime 512298497 :=
  certified_prime (a:=3) (f:=[(2, 9), (47, 1), (61, 1), (349, 1)]) (.cons p2 (.cons p47 (.cons p61 (.cons p349 .nil)))) (by decide +kernel)
private theorem row5657 : Covered 5657 5658 :=
  one (certified_pair (j:=5657) (d:=543) p512297411 p512298497 (by decide +kernel))
private theorem p187721 : Nat.Prime 187721 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (13, 1), (19, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p512478331 : Nat.Prime 512478331 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (187721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p187721 .nil)))))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p512479753 : Nat.Prime 512479753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (241, 1), (251, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p251 (.cons p353 .nil))))) (by decide +kernel)
private theorem row5658 : Covered 5658 5659 :=
  one (certified_pair (j:=5658) (d:=711) p512478331 p512479753 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p171803 : Nat.Prime 171803 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (31, 1), (163, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p163 .nil)))) (by decide +kernel)
private theorem p512660153 : Nat.Prime 512660153 :=
  certified_prime (a:=3) (f:=[(2, 3), (373, 1), (171803, 1)]) (.cons p2 (.cons p373 (.cons p171803 .nil))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p4660547 : Nat.Prime 4660547 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (349, 1), (607, 1)]) (.cons p2 (.cons p11 (.cons p349 (.cons p607 .nil)))) (by decide +kernel)
private theorem p512660171 : Nat.Prime 512660171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (4660547, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4660547 .nil)))) (by decide +kernel)
private theorem row5659 : Covered 5659 5660 :=
  one (certified_pair (j:=5659) (d:=9) p512660153 p512660171 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p821861 : Nat.Prime 821861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p109 .nil))))) (by decide +kernel)
private theorem p128210317 : Nat.Prime 128210317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (821861, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p821861 .nil)))) (by decide +kernel)
private theorem p512841269 : Nat.Prime 512841269 :=
  certified_prime (a:=2) (f:=[(2, 2), (128210317, 1)]) (.cons p2 (.cons p128210317 .nil)) (by decide +kernel)
private theorem p35753 : Nat.Prime 35753 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (109, 1)]) (.cons p2 (.cons p41 (.cons p109 .nil))) (by decide +kernel)
private theorem p1573133 : Nat.Prime 1573133 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (35753, 1)]) (.cons p2 (.cons p11 (.cons p35753 .nil))) (by decide +kernel)
private theorem p512841359 : Nat.Prime 512841359 :=
  certified_prime (a:=7) (f:=[(2, 1), (163, 1), (1573133, 1)]) (.cons p2 (.cons p163 (.cons p1573133 .nil))) (by decide +kernel)
private theorem row5660 : Covered 5660 5661 :=
  one (certified_pair (j:=5660) (d:=45) p512841269 p512841359 (by decide +kernel))
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4327 : Nat.Prime 4327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p43271 : Nat.Prime 43271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (4327, 1)]) (.cons p2 (.cons p5 (.cons p4327 .nil))) (by decide +kernel)
private theorem p346169 : Nat.Prime 346169 :=
  certified_prime (a:=3) (f:=[(2, 3), (43271, 1)]) (.cons p2 (.cons p43271 .nil)) (by decide +kernel)
private theorem p513022459 : Nat.Prime 513022459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (346169, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p346169 .nil))))) (by decide +kernel)
private theorem p513022537 : Nat.Prime 513022537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (389, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p389 (.cons p1409 .nil))))) (by decide +kernel)
private theorem row5661 : Covered 5661 5662 :=
  one (certified_pair (j:=5661) (d:=39) p513022459 p513022537 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p513203609 : Nat.Prime 513203609 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (757, 1), (1021, 1)]) (.cons p2 (.cons p83 (.cons p757 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p8369 : Nat.Prime 8369 :=
  certified_prime (a:=3) (f:=[(2, 4), (523, 1)]) (.cons p2 (.cons p523 .nil)) (by decide +kernel)
private theorem p30661 : Nat.Prime 30661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p73 .nil))))) (by decide +kernel)
private theorem p513203819 : Nat.Prime 513203819 :=
  certified_prime (a:=2) (f:=[(2, 1), (8369, 1), (30661, 1)]) (.cons p2 (.cons p8369 (.cons p30661 .nil))) (by decide +kernel)
private theorem row5662 : Covered 5662 5663 :=
  one (certified_pair (j:=5662) (d:=105) p513203609 p513203819 (by decide +kernel))
private theorem p314189 : Nat.Prime 314189 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (229, 1)]) (.cons p2 (.cons p7 (.cons p229 .nil))) (by decide +kernel)
private theorem p513384827 : Nat.Prime 513384827 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (43, 1), (314189, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p314189 .nil)))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p129121 : Nat.Prime 129121 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 .nil)))) (by decide +kernel)
private theorem p513385097 : Nat.Prime 513385097 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (71, 1), (129121, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p129121 .nil)))) (by decide +kernel)
private theorem row5663 : Covered 5663 5664 :=
  one (certified_pair (j:=5663) (d:=135) p513384827 p513385097 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p140549 : Nat.Prime 140549 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (857, 1)]) (.cons p2 (.cons p41 (.cons p857 .nil))) (by decide +kernel)
private theorem p513566047 : Nat.Prime 513566047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (29, 1), (140549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p140549 .nil))))) (by decide +kernel)
private theorem p1018981 : Nat.Prime 1018981 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p42797203 : Nat.Prime 42797203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1018981, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1018981 .nil)))) (by decide +kernel)
private theorem p513566437 : Nat.Prime 513566437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (42797203, 1)]) (.cons p2 (.cons p3 (.cons p42797203 .nil))) (by decide +kernel)
private theorem row5664 : Covered 5664 5665 :=
  one (certified_pair (j:=5664) (d:=195) p513566047 p513566437 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p6421843 : Nat.Prime 6421843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 2), (809, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p809 .nil)))) (by decide +kernel)
private theorem p64218431 : Nat.Prime 64218431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6421843, 1)]) (.cons p2 (.cons p5 (.cons p6421843 .nil))) (by decide +kernel)
private theorem p513747449 : Nat.Prime 513747449 :=
  certified_prime (a:=3) (f:=[(2, 3), (64218431, 1)]) (.cons p2 (.cons p64218431 .nil)) (by decide +kernel)
private theorem p1211669 : Nat.Prime 1211669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (107, 1), (149, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p149 .nil)))) (by decide +kernel)
private theorem p256873829 : Nat.Prime 256873829 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (1211669, 1)]) (.cons p2 (.cons p53 (.cons p1211669 .nil))) (by decide +kernel)
private theorem p513747659 : Nat.Prime 513747659 :=
  certified_prime (a:=2) (f:=[(2, 1), (256873829, 1)]) (.cons p2 (.cons p256873829 .nil)) (by decide +kernel)
private theorem row5665 : Covered 5665 5666 :=
  one (certified_pair (j:=5665) (d:=105) p513747449 p513747659 (by decide +kernel))
private theorem p226201 : Nat.Prime 226201 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p513928673 : Nat.Prime 513928673 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1), (226201, 1)]) (.cons p2 (.cons p71 (.cons p226201 .nil))) (by decide +kernel)
private theorem p36131 : Nat.Prime 36131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3613, 1)]) (.cons p2 (.cons p5 (.cons p3613 .nil))) (by decide +kernel)
private theorem p289049 : Nat.Prime 289049 :=
  certified_prime (a:=3) (f:=[(2, 3), (36131, 1)]) (.cons p2 (.cons p36131 .nil)) (by decide +kernel)
private theorem p513929123 : Nat.Prime 513929123 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (127, 1), (289049, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p289049 .nil)))) (by decide +kernel)
private theorem row5666 : Covered 5666 5667 :=
  one (certified_pair (j:=5666) (d:=225) p513928673 p513929123 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p106441 : Nat.Prime 106441 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p887 .nil)))) (by decide +kernel)
private theorem p514110031 : Nat.Prime 514110031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (106441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p106441 .nil)))))) (by decide +kernel)
private theorem p30689 : Nat.Prime 30689 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p137 .nil))) (by decide +kernel)
private theorem p61379 : Nat.Prime 61379 :=
  certified_prime (a:=2) (f:=[(2, 1), (30689, 1)]) (.cons p2 (.cons p30689 .nil)) (by decide +kernel)
private theorem p42842543 : Nat.Prime 42842543 :=
  certified_prime (a:=5) (f:=[(2, 1), (349, 1), (61379, 1)]) (.cons p2 (.cons p349 (.cons p61379 .nil))) (by decide +kernel)
private theorem p514110517 : Nat.Prime 514110517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (42842543, 1)]) (.cons p2 (.cons p3 (.cons p42842543 .nil))) (by decide +kernel)
private theorem row5667 : Covered 5667 5668 :=
  one (certified_pair (j:=5667) (d:=243) p514110031 p514110517 (by decide +kernel))
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p5142913 : Nat.Prime 5142913 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (59, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p227 .nil)))) (by decide +kernel)
private theorem p514291301 : Nat.Prime 514291301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (5142913, 1)]) (.cons p2 (.cons p5 (.cons p5142913 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8753 : Nat.Prime 8753 :=
  certified_prime (a:=3) (f:=[(2, 4), (547, 1)]) (.cons p2 (.cons p547 .nil)) (by decide +kernel)
private theorem p647723 : Nat.Prime 647723 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (8753, 1)]) (.cons p2 (.cons p37 (.cons p8753 .nil))) (by decide +kernel)
private theorem p514292063 : Nat.Prime 514292063 :=
  certified_prime (a:=5) (f:=[(2, 1), (397, 1), (647723, 1)]) (.cons p2 (.cons p397 (.cons p647723 .nil))) (by decide +kernel)
private theorem row5668 : Covered 5668 5669 :=
  one (certified_pair (j:=5668) (d:=381) p514291301 p514292063 (by decide +kernel))
private theorem p1248721 : Nat.Prime 1248721 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (11, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p514473053 : Nat.Prime 514473053 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (1248721, 1)]) (.cons p2 (.cons p103 (.cons p1248721 .nil))) (by decide +kernel)
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p514473191 : Nat.Prime 514473191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (127, 1), (5261, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p127 (.cons p5261 .nil)))))) (by decide +kernel)
private theorem row5669 : Covered 5669 5670 :=
  one (certified_pair (j:=5669) (d:=69) p514473053 p514473191 (by decide +kernel))
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p16649 : Nat.Prime 16649 :=
  certified_prime (a:=3) (f:=[(2, 3), (2081, 1)]) (.cons p2 (.cons p2081 .nil)) (by decide +kernel)
private theorem p1531709 : Nat.Prime 1531709 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (16649, 1)]) (.cons p2 (.cons p23 (.cons p16649 .nil))) (by decide +kernel)
private theorem p3063419 : Nat.Prime 3063419 :=
  certified_prime (a:=2) (f:=[(2, 1), (1531709, 1)]) (.cons p2 (.cons p1531709 .nil)) (by decide +kernel)
private theorem p6126839 : Nat.Prime 6126839 :=
  certified_prime (a:=11) (f:=[(2, 1), (3063419, 1)]) (.cons p2 (.cons p3063419 .nil)) (by decide +kernel)
private theorem p12253679 : Nat.Prime 12253679 :=
  certified_prime (a:=7) (f:=[(2, 1), (6126839, 1)]) (.cons p2 (.cons p6126839 .nil)) (by decide +kernel)
private theorem p514654519 : Nat.Prime 514654519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (12253679, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12253679 .nil)))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p514654669 : Nat.Prime 514654669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (11, 1), (17, 2), (1499, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p1499 .nil))))) (by decide +kernel)
private theorem row5670 : Covered 5670 5671 :=
  one (certified_pair (j:=5670) (d:=75) p514654519 p514654669 (by decide +kernel))
private theorem p89381 : Nat.Prime 89381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p109 .nil)))) (by decide +kernel)
private theorem p536287 : Nat.Prime 536287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89381, 1)]) (.cons p2 (.cons p3 (.cons p89381 .nil))) (by decide +kernel)
private theorem p32177221 : Nat.Prime 32177221 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (536287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p536287 .nil)))) (by decide +kernel)
private theorem p514835537 : Nat.Prime 514835537 :=
  certified_prime (a:=3) (f:=[(2, 4), (32177221, 1)]) (.cons p2 (.cons p32177221 .nil)) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p483869 : Nat.Prime 483869 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (1571, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1571 .nil)))) (by decide +kernel)
private theorem p18387023 : Nat.Prime 18387023 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (483869, 1)]) (.cons p2 (.cons p19 (.cons p483869 .nil))) (by decide +kernel)
private theorem p36774047 : Nat.Prime 36774047 :=
  certified_prime (a:=5) (f:=[(2, 1), (18387023, 1)]) (.cons p2 (.cons p18387023 .nil)) (by decide +kernel)
private theorem p514836659 : Nat.Prime 514836659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (36774047, 1)]) (.cons p2 (.cons p7 (.cons p36774047 .nil))) (by decide +kernel)
private theorem row5671 : Covered 5671 5672 :=
  one (certified_pair (j:=5671) (d:=561) p514835537 p514836659 (by decide +kernel))
private theorem p4657 : Nat.Prime 4657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p11059 : Nat.Prime 11059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 .nil)))) (by decide +kernel)
private theorem p515017631 : Nat.Prime 515017631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (4657, 1), (11059, 1)]) (.cons p2 (.cons p5 (.cons p4657 (.cons p11059 .nil)))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p515017637 : Nat.Prime 515017637 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (1621, 2)]) (.cons p2 (.cons p7 (.cons p1621 .nil))) (by decide +kernel)
private theorem row5672 : Covered 5672 5673 :=
  one (certified_pair (j:=5672) (d:=3) p515017631 p515017637 (by decide +kernel))
private theorem p187073 : Nat.Prime 187073 :=
  certified_prime (a:=3) (f:=[(2, 6), (37, 1), (79, 1)]) (.cons p2 (.cons p37 (.cons p79 .nil))) (by decide +kernel)
private theorem p515199043 : Nat.Prime 515199043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (17, 1), (187073, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p187073 .nil)))) (by decide +kernel)
private theorem p20641 : Nat.Prime 20641 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p515199361 : Nat.Prime 515199361 :=
  certified_prime (a:=21) (f:=[(2, 7), (3, 1), (5, 1), (13, 1), (20641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p20641 .nil))))) (by decide +kernel)
private theorem row5673 : Covered 5673 5674 :=
  one (certified_pair (j:=5673) (d:=159) p515199043 p515199361 (by decide +kernel))
private theorem p2147419 : Nat.Prime 2147419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (13, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p8589677 : Nat.Prime 8589677 :=
  certified_prime (a:=2) (f:=[(2, 2), (2147419, 1)]) (.cons p2 (.cons p2147419 .nil)) (by decide +kernel)
private theorem p51538063 : Nat.Prime 51538063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8589677, 1)]) (.cons p2 (.cons p3 (.cons p8589677 .nil))) (by decide +kernel)
private theorem p515380631 : Nat.Prime 515380631 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (51538063, 1)]) (.cons p2 (.cons p5 (.cons p51538063 .nil))) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p515380973 : Nat.Prime 515380973 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (1051, 1), (2851, 1)]) (.cons p2 (.cons p43 (.cons p1051 (.cons p2851 .nil)))) (by decide +kernel)
private theorem row5674 : Covered 5674 5675 :=
  one (certified_pair (j:=5674) (d:=171) p515380631 p515380973 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p7817 : Nat.Prime 7817 :=
  certified_prime (a:=3) (f:=[(2, 3), (977, 1)]) (.cons p2 (.cons p977 .nil)) (by decide +kernel)
private theorem p515562419 : Nat.Prime 515562419 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (673, 1), (7817, 1)]) (.cons p2 (.cons p7 (.cons p673 (.cons p7817 .nil)))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p20407 : Nat.Prime 20407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p179 .nil)))) (by decide +kernel)
private theorem p515562449 : Nat.Prime 515562449 :=
  certified_prime (a:=3) (f:=[(2, 4), (1579, 1), (20407, 1)]) (.cons p2 (.cons p1579 (.cons p20407 .nil))) (by decide +kernel)
private theorem row5675 : Covered 5675 5676 :=
  one (certified_pair (j:=5675) (d:=15) p515562419 p515562449 (by decide +kernel))
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p15017 : Nat.Prime 15017 :=
  certified_prime (a:=3) (f:=[(2, 3), (1877, 1)]) (.cons p2 (.cons p1877 .nil)) (by decide +kernel)
private theorem p9550813 : Nat.Prime 9550813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (53, 1), (15017, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p15017 .nil)))) (by decide +kernel)
private theorem p515743903 : Nat.Prime 515743903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (9550813, 1)]) (.cons p2 (.cons p3 (.cons p9550813 .nil))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p91639 : Nat.Prime 91639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1697, 1)]) (.cons p2 (.cons p3 (.cons p1697 .nil))) (by decide +kernel)
private theorem p515744293 : Nat.Prime 515744293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (67, 1), (91639, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p91639 .nil))))) (by decide +kernel)
private theorem row5676 : Covered 5676 5677 :=
  one (certified_pair (j:=5676) (d:=195) p515743903 p515744293 (by decide +kernel))
private theorem p6029 : Nat.Prime 6029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p42787 : Nat.Prime 42787 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (2377, 1)]) (.cons p2 (.cons p3 (.cons p2377 .nil))) (by decide +kernel)
private theorem p515925647 : Nat.Prime 515925647 :=
  certified_prime (a:=5) (f:=[(2, 1), (6029, 1), (42787, 1)]) (.cons p2 (.cons p6029 (.cons p42787 .nil))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3224537 : Nat.Prime 3224537 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (71, 1), (811, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p811 .nil)))) (by decide +kernel)
private theorem p25796297 : Nat.Prime 25796297 :=
  certified_prime (a:=3) (f:=[(2, 3), (3224537, 1)]) (.cons p2 (.cons p3224537 .nil)) (by decide +kernel)
private theorem p515925941 : Nat.Prime 515925941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (25796297, 1)]) (.cons p2 (.cons p5 (.cons p25796297 .nil))) (by decide +kernel)
private theorem row5677 : Covered 5677 5678 :=
  one (certified_pair (j:=5677) (d:=147) p515925647 p515925941 (by decide +kernel))
private theorem p821827 : Nat.Prime 821827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (19, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p89 .nil)))) (by decide +kernel)
private theorem p516107357 : Nat.Prime 516107357 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (821827, 1)]) (.cons p2 (.cons p157 (.cons p821827 .nil))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p8951 : Nat.Prime 8951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p17903 : Nat.Prime 17903 :=
  certified_prime (a:=5) (f:=[(2, 1), (8951, 1)]) (.cons p2 (.cons p8951 .nil)) (by decide +kernel)
private theorem p258053843 : Nat.Prime 258053843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7207, 1), (17903, 1)]) (.cons p2 (.cons p7207 (.cons p17903 .nil))) (by decide +kernel)
private theorem p516107687 : Nat.Prime 516107687 :=
  certified_prime (a:=5) (f:=[(2, 1), (258053843, 1)]) (.cons p2 (.cons p258053843 .nil)) (by decide +kernel)
private theorem row5678 : Covered 5678 5679 :=
  one (certified_pair (j:=5678) (d:=165) p516107357 p516107687 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p516289051 : Nat.Prime 516289051 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 2), (23, 1), (83, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p83 (.cons p601 .nil)))))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p75217 : Nat.Prime 75217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p1567 .nil))) (by decide +kernel)
private theorem p21512063 : Nat.Prime 21512063 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (75217, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p75217 .nil)))) (by decide +kernel)
private theorem p516289513 : Nat.Prime 516289513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (21512063, 1)]) (.cons p2 (.cons p3 (.cons p21512063 .nil))) (by decide +kernel)
private theorem row5679 : Covered 5679 5680 :=
  one (certified_pair (j:=5679) (d:=231) p516289051 p516289513 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p51647107 : Nat.Prime 51647107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (541, 1), (2273, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p541 (.cons p2273 .nil))))) (by decide +kernel)
private theorem p516471071 : Nat.Prime 516471071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (51647107, 1)]) (.cons p2 (.cons p5 (.cons p51647107 .nil))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p516471077 : Nat.Prime 516471077 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (1033, 2)]) (.cons p2 (.cons p11 (.cons p1033 .nil))) (by decide +kernel)
private theorem row5680 : Covered 5680 5681 :=
  one (certified_pair (j:=5680) (d:=3) p516471071 p516471077 (by decide +kernel))
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p129163117 : Nat.Prime 129163117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (347, 1), (31019, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p31019 .nil)))) (by decide +kernel)
private theorem p516652469 : Nat.Prime 516652469 :=
  certified_prime (a:=2) (f:=[(2, 2), (129163117, 1)]) (.cons p2 (.cons p129163117 .nil)) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p36903809 : Nat.Prime 36903809 :=
  certified_prime (a:=3) (f:=[(2, 7), (229, 1), (1259, 1)]) (.cons p2 (.cons p229 (.cons p1259 .nil))) (by decide +kernel)
private theorem p516653327 : Nat.Prime 516653327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (36903809, 1)]) (.cons p2 (.cons p7 (.cons p36903809 .nil))) (by decide +kernel)
private theorem row5681 : Covered 5681 5682 :=
  one (certified_pair (j:=5681) (d:=429) p516652469 p516653327 (by decide +kernel))
private theorem p7351 : Nat.Prime 7351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p926227 : Nat.Prime 926227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (7351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7351 .nil)))) (by decide +kernel)
private theorem p516834667 : Nat.Prime 516834667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 1), (926227, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p926227 .nil)))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p516834841 : Nat.Prime 516834841 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (23, 1), (199, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p199 (.cons p941 .nil)))))) (by decide +kernel)
private theorem row5682 : Covered 5682 5683 :=
  one (certified_pair (j:=5682) (d:=87) p516834667 p516834841 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p14891 : Nat.Prime 14891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1489, 1)]) (.cons p2 (.cons p5 (.cons p1489 .nil))) (by decide +kernel)
private theorem p833897 : Nat.Prime 833897 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (14891, 1)]) (.cons p2 (.cons p7 (.cons p14891 .nil))) (by decide +kernel)
private theorem p517016141 : Nat.Prime 517016141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (31, 1), (833897, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p833897 .nil)))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p15601 : Nat.Prime 15601 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p258508571 : Nat.Prime 258508571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1657, 1), (15601, 1)]) (.cons p2 (.cons p5 (.cons p1657 (.cons p15601 .nil)))) (by decide +kernel)
private theorem p517017143 : Nat.Prime 517017143 :=
  certified_prime (a:=5) (f:=[(2, 1), (258508571, 1)]) (.cons p2 (.cons p258508571 .nil)) (by decide +kernel)
private theorem row5683 : Covered 5683 5684 :=
  one (certified_pair (j:=5683) (d:=501) p517016141 p517017143 (by decide +kernel))
private theorem p19813 : Nat.Prime 19813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p517198553 : Nat.Prime 517198553 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (251, 1), (19813, 1)]) (.cons p2 (.cons p13 (.cons p251 (.cons p19813 .nil)))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p7388551 : Nat.Prime 7388551 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 2), (13, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p421 .nil))))) (by decide +kernel)
private theorem p517198571 : Nat.Prime 517198571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (7388551, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7388551 .nil)))) (by decide +kernel)
private theorem row5684 : Covered 5684 5685 :=
  one (certified_pair (j:=5684) (d:=9) p517198553 p517198571 (by decide +kernel))
private theorem p517380319 : Nat.Prime 517380319 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (7, 2), (13, 3), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p89 .nil))))) (by decide +kernel)
private theorem p30427 : Nat.Prime 30427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p461 .nil)))) (by decide +kernel)
private theorem p517380709 : Nat.Prime 517380709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (109, 1), (30427, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109 (.cons p30427 .nil))))) (by decide +kernel)
private theorem row5685 : Covered 5685 5686 :=
  one (certified_pair (j:=5685) (d:=195) p517380319 p517380709 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p129390493 : Nat.Prime 129390493 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (233, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p233 (.cons p601 .nil)))))) (by decide +kernel)
private theorem p517561973 : Nat.Prime 517561973 :=
  certified_prime (a:=2) (f:=[(2, 2), (129390493, 1)]) (.cons p2 (.cons p129390493 .nil)) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p5827 : Nat.Prime 5827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p971 .nil))) (by decide +kernel)
private theorem p58271 : Nat.Prime 58271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (5827, 1)]) (.cons p2 (.cons p5 (.cons p5827 .nil))) (by decide +kernel)
private theorem p517563023 : Nat.Prime 517563023 :=
  certified_prime (a:=5) (f:=[(2, 1), (4441, 1), (58271, 1)]) (.cons p2 (.cons p4441 (.cons p58271 .nil))) (by decide +kernel)
private theorem row5686 : Covered 5686 5687 :=
  one (certified_pair (j:=5686) (d:=525) p517561973 p517563023 (by decide +kernel))
private theorem p7243 : Nat.Prime 7243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p517744127 : Nat.Prime 517744127 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (347, 1), (7243, 1)]) (.cons p2 (.cons p103 (.cons p347 (.cons p7243 .nil)))) (by decide +kernel)
private theorem p17977 : Nat.Prime 17977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 .nil)))) (by decide +kernel)
private theorem p71909 : Nat.Prime 71909 :=
  certified_prime (a:=2) (f:=[(2, 2), (17977, 1)]) (.cons p2 (.cons p17977 .nil)) (by decide +kernel)
private theorem p5177449 : Nat.Prime 5177449 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (71909, 1)]) (.cons p2 (.cons p3 (.cons p71909 .nil))) (by decide +kernel)
private theorem p517744901 : Nat.Prime 517744901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (5177449, 1)]) (.cons p2 (.cons p5 (.cons p5177449 .nil))) (by decide +kernel)
private theorem row5687 : Covered 5687 5688 :=
  one (certified_pair (j:=5687) (d:=387) p517744127 p517744901 (by decide +kernel))
private theorem p5077711 : Nat.Prime 5077711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (23, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p223 .nil)))))) (by decide +kernel)
private theorem p517926523 : Nat.Prime 517926523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (5077711, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5077711 .nil)))) (by decide +kernel)
private theorem p517926601 : Nat.Prime 517926601 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 2), (53, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p61 (.cons p89 .nil)))))) (by decide +kernel)
private theorem row5688 : Covered 5688 5689 :=
  one (certified_pair (j:=5688) (d:=39) p517926523 p517926601 (by decide +kernel))
private theorem p64763519 : Nat.Prime 64763519 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (131, 1), (6029, 1)]) (.cons p2 (.cons p41 (.cons p131 (.cons p6029 .nil)))) (by decide +kernel)
private theorem p518108153 : Nat.Prime 518108153 :=
  certified_prime (a:=3) (f:=[(2, 3), (64763519, 1)]) (.cons p2 (.cons p64763519 .nil)) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p672869 : Nat.Prime 672869 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (3433, 1)]) (.cons p2 (.cons p7 (.cons p3433 .nil))) (by decide +kernel)
private theorem p518109131 : Nat.Prime 518109131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (672869, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p672869 .nil))))) (by decide +kernel)
private theorem row5689 : Covered 5689 5690 :=
  one (certified_pair (j:=5689) (d:=489) p518108153 p518109131 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p16229 : Nat.Prime 16229 :=
  certified_prime (a:=2) (f:=[(2, 2), (4057, 1)]) (.cons p2 (.cons p4057 .nil)) (by decide +kernel)
private theorem p259144673 : Nat.Prime 259144673 :=
  certified_prime (a:=3) (f:=[(2, 5), (499, 1), (16229, 1)]) (.cons p2 (.cons p499 (.cons p16229 .nil))) (by decide +kernel)
private theorem p518289347 : Nat.Prime 518289347 :=
  certified_prime (a:=2) (f:=[(2, 1), (259144673, 1)]) (.cons p2 (.cons p259144673 .nil)) (by decide +kernel)
private theorem p1619663 : Nat.Prime 1619663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (83, 1), (887, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p887 .nil)))) (by decide +kernel)
private theorem p518292161 : Nat.Prime 518292161 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (1619663, 1)]) (.cons p2 (.cons p5 (.cons p1619663 .nil))) (by decide +kernel)
private theorem row5690 : Covered 5690 5691 :=
  one (certified_pair (j:=5690) (d:=1407) p518289347 p518292161 (by decide +kernel))
private theorem p68581 : Nat.Prime 68581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p12344581 : Nat.Prime 12344581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (68581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p68581 .nil)))) (by decide +kernel)
private theorem p518472403 : Nat.Prime 518472403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (12344581, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12344581 .nil)))) (by decide +kernel)
private theorem p79423 : Nat.Prime 79423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p61 .nil))))) (by decide +kernel)
private theorem p10801529 : Nat.Prime 10801529 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (79423, 1)]) (.cons p2 (.cons p17 (.cons p79423 .nil))) (by decide +kernel)
private theorem p518473393 : Nat.Prime 518473393 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (10801529, 1)]) (.cons p2 (.cons p3 (.cons p10801529 .nil))) (by decide +kernel)
private theorem row5691 : Covered 5691 5692 :=
  one (certified_pair (j:=5691) (d:=495) p518472403 p518473393 (by decide +kernel))
private theorem p10429 : Nat.Prime 10429 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p12433 : Nat.Prime 12433 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p518655029 : Nat.Prime 518655029 :=
  certified_prime (a:=2) (f:=[(2, 2), (10429, 1), (12433, 1)]) (.cons p2 (.cons p10429 (.cons p12433 .nil))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p27361 : Nat.Prime 27361 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p259327559 : Nat.Prime 259327559 :=
  certified_prime (a:=14) (f:=[(2, 1), (7, 1), (677, 1), (27361, 1)]) (.cons p2 (.cons p7 (.cons p677 (.cons p27361 .nil)))) (by decide +kernel)
private theorem p518655119 : Nat.Prime 518655119 :=
  certified_prime (a:=11) (f:=[(2, 1), (259327559, 1)]) (.cons p2 (.cons p259327559 .nil)) (by decide +kernel)
private theorem row5692 : Covered 5692 5693 :=
  one (certified_pair (j:=5692) (d:=45) p518655029 p518655119 (by decide +kernel))
private theorem p42223 : Nat.Prime 42223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p227 .nil)))) (by decide +kernel)
private theorem p675569 : Nat.Prime 675569 :=
  certified_prime (a:=3) (f:=[(2, 4), (42223, 1)]) (.cons p2 (.cons p42223 .nil)) (by decide +kernel)
private theorem p16213657 : Nat.Prime 16213657 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (675569, 1)]) (.cons p2 (.cons p3 (.cons p675569 .nil))) (by decide +kernel)
private theorem p259418513 : Nat.Prime 259418513 :=
  certified_prime (a:=3) (f:=[(2, 4), (16213657, 1)]) (.cons p2 (.cons p16213657 .nil)) (by decide +kernel)
private theorem p518837027 : Nat.Prime 518837027 :=
  certified_prime (a:=2) (f:=[(2, 1), (259418513, 1)]) (.cons p2 (.cons p259418513 .nil)) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2316239 : Nat.Prime 2316239 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (43, 1), (1171, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p518837537 : Nat.Prime 518837537 :=
  certified_prime (a:=19) (f:=[(2, 5), (7, 1), (2316239, 1)]) (.cons p2 (.cons p7 (.cons p2316239 .nil))) (by decide +kernel)
private theorem row5693 : Covered 5693 5694 :=
  one (certified_pair (j:=5693) (d:=255) p518837027 p518837537 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p11677 : Nat.Prime 11677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p519019297 : Nat.Prime 519019297 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (463, 1), (11677, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p11677 .nil)))) (by decide +kernel)
private theorem p519019747 : Nat.Prime 519019747 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (149, 1), (197, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p197 (.cons p421 .nil)))))) (by decide +kernel)
private theorem row5694 : Covered 5694 5695 :=
  one (certified_pair (j:=5694) (d:=225) p519019297 p519019747 (by decide +kernel))
private theorem p47459 : Nat.Prime 47459 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (389, 1)]) (.cons p2 (.cons p61 (.cons p389 .nil))) (by decide +kernel)
private theorem p519201461 : Nat.Prime 519201461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (547, 1), (47459, 1)]) (.cons p2 (.cons p5 (.cons p547 (.cons p47459 .nil)))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p3656353 : Nat.Prime 3656353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (5441, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5441 .nil)))) (by decide +kernel)
private theorem p519202127 : Nat.Prime 519202127 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (3656353, 1)]) (.cons p2 (.cons p71 (.cons p3656353 .nil))) (by decide +kernel)
private theorem row5695 : Covered 5695 5696 :=
  one (certified_pair (j:=5695) (d:=333) p519201461 p519202127 (by decide +kernel))
private theorem p519384029 : Nat.Prime 519384029 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (71, 1), (167, 1), (233, 1)]) (.cons p2 (.cons p47 (.cons p71 (.cons p167 (.cons p233 .nil))))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p488143 : Nat.Prime 488143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (47, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p577 .nil)))) (by decide +kernel)
private theorem p37098869 : Nat.Prime 37098869 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (488143, 1)]) (.cons p2 (.cons p19 (.cons p488143 .nil))) (by decide +kernel)
private theorem p519384167 : Nat.Prime 519384167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (37098869, 1)]) (.cons p2 (.cons p7 (.cons p37098869 .nil))) (by decide +kernel)
private theorem row5696 : Covered 5696 5697 :=
  one (certified_pair (j:=5696) (d:=69) p519384029 p519384167 (by decide +kernel))
private theorem p18503 : Nat.Prime 18503 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (29, 2)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p370061 : Nat.Prime 370061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (18503, 1)]) (.cons p2 (.cons p5 (.cons p18503 .nil))) (by decide +kernel)
private theorem p740123 : Nat.Prime 740123 :=
  certified_prime (a:=2) (f:=[(2, 1), (370061, 1)]) (.cons p2 (.cons p370061 .nil)) (by decide +kernel)
private theorem p519566347 : Nat.Prime 519566347 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (13, 1), (740123, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p740123 .nil)))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5623 : Nat.Prime 5623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p393611 : Nat.Prime 393611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (5623, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5623 .nil)))) (by decide +kernel)
private theorem p519566521 : Nat.Prime 519566521 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (393611, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p393611 .nil))))) (by decide +kernel)
private theorem row5697 : Covered 5697 5698 :=
  one (certified_pair (j:=5697) (d:=87) p519566347 p519566521 (by decide +kernel))
private theorem p233071 : Nat.Prime 233071 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p457 .nil))))) (by decide +kernel)
private theorem p519748331 : Nat.Prime 519748331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (223, 1), (233071, 1)]) (.cons p2 (.cons p5 (.cons p223 (.cons p233071 .nil)))) (by decide +kernel)
private theorem p27059 : Nat.Prime 27059 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (163, 1)]) (.cons p2 (.cons p83 (.cons p163 .nil))) (by decide +kernel)
private theorem p519749273 : Nat.Prime 519749273 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 4), (27059, 1)]) (.cons p2 (.cons p7 (.cons p27059 .nil))) (by decide +kernel)
private theorem row5698 : Covered 5698 5699 :=
  one (certified_pair (j:=5698) (d:=471) p519748331 p519749273 (by decide +kernel))
private theorem p26371 : Nat.Prime 26371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 .nil)))) (by decide +kernel)
private theorem p4905007 : Nat.Prime 4905007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (26371, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p26371 .nil)))) (by decide +kernel)
private theorem p519930743 : Nat.Prime 519930743 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (4905007, 1)]) (.cons p2 (.cons p53 (.cons p4905007 .nil))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p519931661 : Nat.Prime 519931661 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (41, 1), (653, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p653 (.cons p971 .nil))))) (by decide +kernel)
private theorem row5699 : Covered 5699 5700 :=
  one (certified_pair (j:=5699) (d:=459) p519930743 p519931661 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p28895197 : Nat.Prime 28895197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (457, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p457 (.cons p479 .nil))))) (by decide +kernel)
private theorem p520113547 : Nat.Prime 520113547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (28895197, 1)]) (.cons p2 (.cons p3 (.cons p28895197 .nil))) (by decide +kernel)
private theorem p26921 : Nat.Prime 26921 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p673 .nil))) (by decide +kernel)
private theorem p520113721 : Nat.Prime 520113721 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (23, 1), (26921, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p26921 .nil)))))) (by decide +kernel)
private theorem row5700 : Covered 5700 5701 :=
  one (certified_pair (j:=5700) (d:=87) p520113547 p520113721 (by decide +kernel))
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p7681 : Nat.Prime 7681 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p520295579 : Nat.Prime 520295579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (3079, 1), (7681, 1)]) (.cons p2 (.cons p11 (.cons p3079 (.cons p7681 .nil)))) (by decide +kernel)
private theorem p403957 : Nat.Prime 403957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p520296617 : Nat.Prime 520296617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (403957, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p403957 .nil)))) (by decide +kernel)
private theorem row5701 : Covered 5701 5702 :=
  one (certified_pair (j:=5701) (d:=519) p520295579 p520296617 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p120929 : Nat.Prime 120929 :=
  certified_prime (a:=3) (f:=[(2, 5), (3779, 1)]) (.cons p2 (.cons p3779 .nil)) (by decide +kernel)
private theorem p520478417 : Nat.Prime 520478417 :=
  certified_prime (a:=3) (f:=[(2, 4), (269, 1), (120929, 1)]) (.cons p2 (.cons p269 (.cons p120929 .nil))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p61961 : Nat.Prime 61961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1549, 1)]) (.cons p2 (.cons p5 (.cons p1549 .nil))) (by decide +kernel)
private theorem p123923 : Nat.Prime 123923 :=
  certified_prime (a:=2) (f:=[(2, 1), (61961, 1)]) (.cons p2 (.cons p61961 .nil)) (by decide +kernel)
private theorem p247847 : Nat.Prime 247847 :=
  certified_prime (a:=5) (f:=[(2, 1), (123923, 1)]) (.cons p2 (.cons p123923 .nil)) (by decide +kernel)
private theorem p7435411 : Nat.Prime 7435411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (247847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p247847 .nil)))) (by decide +kernel)
private theorem p520478771 : Nat.Prime 520478771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (7435411, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7435411 .nil)))) (by decide +kernel)
private theorem row5702 : Covered 5702 5703 :=
  one (certified_pair (j:=5702) (d:=177) p520478417 p520478771 (by decide +kernel))
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p216401 : Nat.Prime 216401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (541, 1)]) (.cons p2 (.cons p5 (.cons p541 .nil))) (by decide +kernel)
private theorem p520660807 : Nat.Prime 520660807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (401, 1), (216401, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p216401 .nil)))) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p10847113 : Nat.Prime 10847113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (137, 1), (3299, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p3299 .nil)))) (by decide +kernel)
private theorem p43388453 : Nat.Prime 43388453 :=
  certified_prime (a:=2) (f:=[(2, 2), (10847113, 1)]) (.cons p2 (.cons p10847113 .nil)) (by decide +kernel)
private theorem p520661437 : Nat.Prime 520661437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43388453, 1)]) (.cons p2 (.cons p3 (.cons p43388453 .nil))) (by decide +kernel)
private theorem row5703 : Covered 5703 5704 :=
  one (certified_pair (j:=5703) (d:=315) p520660807 p520661437 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p9391 : Nat.Prime 9391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 .nil)))) (by decide +kernel)
private theorem p520843643 : Nat.Prime 520843643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2521, 1), (9391, 1)]) (.cons p2 (.cons p11 (.cons p2521 (.cons p9391 .nil)))) (by decide +kernel)
private theorem p245681 : Nat.Prime 245681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p83 .nil)))) (by decide +kernel)
private theorem p520843721 : Nat.Prime 520843721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (245681, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p245681 .nil)))) (by decide +kernel)
private theorem row5704 : Covered 5704 5705 :=
  one (certified_pair (j:=5704) (d:=39) p520843643 p520843721 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p521026019 : Nat.Prime 521026019 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2689, 1), (5099, 1)]) (.cons p2 (.cons p19 (.cons p2689 (.cons p5099 .nil)))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p521026529 : Nat.Prime 521026529 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (29, 1), (43, 1), (1187, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p43 (.cons p1187 .nil))))) (by decide +kernel)
private theorem row5705 : Covered 5705 5706 :=
  one (certified_pair (j:=5705) (d:=255) p521026019 p521026529 (by decide +kernel))
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p32257 : Nat.Prime 32257 :=
  certified_prime (a:=15) (f:=[(2, 9), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p521208607 : Nat.Prime 521208607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2693, 1), (32257, 1)]) (.cons p2 (.cons p3 (.cons p2693 (.cons p32257 .nil)))) (by decide +kernel)
private theorem p16699 : Nat.Prime 16699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p521209189 : Nat.Prime 521209189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (17, 2), (16699, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p16699 .nil)))) (by decide +kernel)
private theorem row5706 : Covered 5706 5707 :=
  one (certified_pair (j:=5706) (d:=291) p521208607 p521209189 (by decide +kernel))
private theorem p521391509 : Nat.Prime 521391509 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (443, 1), (1163, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p443 (.cons p1163 .nil))))) (by decide +kernel)
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p521391599 : Nat.Prime 521391599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (17, 1), (43, 1), (3919, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p43 (.cons p3919 .nil)))))) (by decide +kernel)
private theorem row5707 : Covered 5707 5708 :=
  one (certified_pair (j:=5707) (d:=45) p521391509 p521391599 (by decide +kernel))
private theorem p7451 : Nat.Prime 7451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p149 .nil))) (by decide +kernel)
private theorem p149021 : Nat.Prime 149021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7451, 1)]) (.cons p2 (.cons p5 (.cons p7451 .nil))) (by decide +kernel)
private theorem p521573501 : Nat.Prime 521573501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 3), (7, 1), (149021, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p149021 .nil)))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p33503 : Nat.Prime 33503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2393, 1)]) (.cons p2 (.cons p7 (.cons p2393 .nil))) (by decide +kernel)
private theorem p1876169 : Nat.Prime 1876169 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (33503, 1)]) (.cons p2 (.cons p7 (.cons p33503 .nil))) (by decide +kernel)
private theorem p521574983 : Nat.Prime 521574983 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (1876169, 1)]) (.cons p2 (.cons p139 (.cons p1876169 .nil))) (by decide +kernel)
private theorem row5708 : Covered 5708 5709 :=
  one (certified_pair (j:=5708) (d:=741) p521573501 p521574983 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p521756827 : Nat.Prime 521756827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (2099, 1), (2437, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2099 (.cons p2437 .nil))))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p15299 : Nat.Prime 15299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7649, 1)]) (.cons p2 (.cons p7649 .nil)) (by decide +kernel)
private theorem p521757097 : Nat.Prime 521757097 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (29, 1), (15299, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p15299 .nil))))) (by decide +kernel)
private theorem row5709 : Covered 5709 5710 :=
  one (certified_pair (j:=5709) (d:=135) p521756827 p521757097 (by decide +kernel))
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p52069 : Nat.Prime 52069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4339, 1)]) (.cons p2 (.cons p3 (.cons p4339 .nil))) (by decide +kernel)
private theorem p521939657 : Nat.Prime 521939657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (179, 1), (52069, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p52069 .nil)))) (by decide +kernel)
private theorem p2372453 : Nat.Prime 2372453 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (139, 1), (251, 1)]) (.cons p2 (.cons p17 (.cons p139 (.cons p251 .nil)))) (by decide +kernel)
private theorem p4744907 : Nat.Prime 4744907 :=
  certified_prime (a:=2) (f:=[(2, 1), (2372453, 1)]) (.cons p2 (.cons p2372453 .nil)) (by decide +kernel)
private theorem p521939771 : Nat.Prime 521939771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (4744907, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4744907 .nil)))) (by decide +kernel)
private theorem row5710 : Covered 5710 5711 :=
  one (certified_pair (j:=5710) (d:=57) p521939657 p521939771 (by decide +kernel))
private theorem p504953 : Nat.Prime 504953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (71, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p127 .nil)))) (by decide +kernel)
private theorem p522121403 : Nat.Prime 522121403 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (47, 1), (504953, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p504953 .nil)))) (by decide +kernel)
private theorem p7057 : Nat.Prime 7057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p28229 : Nat.Prime 28229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7057, 1)]) (.cons p2 (.cons p7057 .nil)) (by decide +kernel)
private theorem p65265449 : Nat.Prime 65265449 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 2), (28229, 1)]) (.cons p2 (.cons p17 (.cons p28229 .nil))) (by decide +kernel)
private theorem p522123593 : Nat.Prime 522123593 :=
  certified_prime (a:=3) (f:=[(2, 3), (65265449, 1)]) (.cons p2 (.cons p65265449 .nil)) (by decide +kernel)
private theorem row5711 : Covered 5711 5712 :=
  one (certified_pair (j:=5711) (d:=1095) p522121403 p522123593 (by decide +kernel))
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p522304609 : Nat.Prime 522304609 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (7, 1), (23, 1), (47, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p47 (.cons p719 .nil)))))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p47491 : Nat.Prime 47491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p522306019 : Nat.Prime 522306019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (47, 1), (47491, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p47491 .nil))))) (by decide +kernel)
private theorem row5712 : Covered 5712 5713 :=
  one (certified_pair (j:=5712) (d:=705) p522304609 p522306019 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p10243 : Nat.Prime 10243 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p40973 : Nat.Prime 40973 :=
  certified_prime (a:=2) (f:=[(2, 2), (10243, 1)]) (.cons p2 (.cons p10243 .nil)) (by decide +kernel)
private theorem p522487697 : Nat.Prime 522487697 :=
  certified_prime (a:=3) (f:=[(2, 4), (797, 1), (40973, 1)]) (.cons p2 (.cons p797 (.cons p40973 .nil))) (by decide +kernel)
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p23749483 : Nat.Prime 23749483 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (607, 1), (6521, 1)]) (.cons p2 (.cons p3 (.cons p607 (.cons p6521 .nil)))) (by decide +kernel)
private theorem p522488627 : Nat.Prime 522488627 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23749483, 1)]) (.cons p2 (.cons p11 (.cons p23749483 .nil))) (by decide +kernel)
private theorem row5713 : Covered 5713 5714 :=
  one (certified_pair (j:=5713) (d:=465) p522487697 p522488627 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p53171 : Nat.Prime 53171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p409 .nil)))) (by decide +kernel)
private theorem p522670931 : Nat.Prime 522670931 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (983, 1), (53171, 1)]) (.cons p2 (.cons p5 (.cons p983 (.cons p53171 .nil)))) (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p522671153 : Nat.Prime 522671153 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (1123, 1), (1531, 1)]) (.cons p2 (.cons p19 (.cons p1123 (.cons p1531 .nil)))) (by decide +kernel)
private theorem row5714 : Covered 5714 5715 :=
  one (certified_pair (j:=5714) (d:=111) p522670931 p522671153 (by decide +kernel))
private theorem p17569 : Nat.Prime 17569 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2811041 : Nat.Prime 2811041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (17569, 1)]) (.cons p2 (.cons p5 (.cons p17569 .nil))) (by decide +kernel)
private theorem p522853627 : Nat.Prime 522853627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (2811041, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2811041 .nil)))) (by decide +kernel)
private theorem p111721 : Nat.Prime 111721 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p522854281 : Nat.Prime 522854281 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (111721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p111721 .nil))))) (by decide +kernel)
private theorem row5715 : Covered 5715 5716 :=
  one (certified_pair (j:=5715) (d:=327) p522853627 p522854281 (by decide +kernel))
private theorem p23774389 : Nat.Prime 23774389 :=
  certified_prime (a:=29) (f:=[(2, 2), (3, 1), (11, 1), (233, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p233 (.cons p773 .nil))))) (by decide +kernel)
private theorem p523036559 : Nat.Prime 523036559 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (23774389, 1)]) (.cons p2 (.cons p11 (.cons p23774389 .nil))) (by decide +kernel)
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p28669 : Nat.Prime 28669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (2389, 1)]) (.cons p2 (.cons p3 (.cons p2389 .nil))) (by decide +kernel)
private theorem p523037237 : Nat.Prime 523037237 :=
  certified_prime (a:=2) (f:=[(2, 2), (4561, 1), (28669, 1)]) (.cons p2 (.cons p4561 (.cons p28669 .nil))) (by decide +kernel)
private theorem row5716 : Covered 5716 5717 :=
  one (certified_pair (j:=5716) (d:=339) p523036559 p523037237 (by decide +kernel))
private theorem p872033 : Nat.Prime 872033 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (17, 1), (229, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p229 .nil)))) (by decide +kernel)
private theorem p52321981 : Nat.Prime 52321981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (872033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p872033 .nil)))) (by decide +kernel)
private theorem p523219811 : Nat.Prime 523219811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (52321981, 1)]) (.cons p2 (.cons p5 (.cons p52321981 .nil))) (by decide +kernel)
private theorem p268043 : Nat.Prime 268043 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (5827, 1)]) (.cons p2 (.cons p23 (.cons p5827 .nil))) (by decide +kernel)
private theorem p523219937 : Nat.Prime 523219937 :=
  certified_prime (a:=3) (f:=[(2, 5), (61, 1), (268043, 1)]) (.cons p2 (.cons p61 (.cons p268043 .nil))) (by decide +kernel)
private theorem row5717 : Covered 5717 5718 :=
  one (certified_pair (j:=5717) (d:=63) p523219811 p523219937 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p523402141 : Nat.Prime 523402141 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (439, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p439 (.cons p641 .nil)))))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p523403623 : Nat.Prime 523403623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (71, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p71 (.cons p1427 .nil)))))) (by decide +kernel)
private theorem row5718 : Covered 5718 5719 :=
  one (certified_pair (j:=5718) (d:=741) p523402141 p523403623 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p735373 : Nat.Prime 735373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p619 .nil)))) (by decide +kernel)
private theorem p523585577 : Nat.Prime 523585577 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (735373, 1)]) (.cons p2 (.cons p89 (.cons p735373 .nil))) (by decide +kernel)
private theorem p58073 : Nat.Prime 58073 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (17, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p61 .nil)))) (by decide +kernel)
private theorem p5342717 : Nat.Prime 5342717 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (58073, 1)]) (.cons p2 (.cons p23 (.cons p58073 .nil))) (by decide +kernel)
private theorem p523586267 : Nat.Prime 523586267 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (5342717, 1)]) (.cons p2 (.cons p7 (.cons p5342717 .nil))) (by decide +kernel)
private theorem row5719 : Covered 5719 5720 :=
  one (certified_pair (j:=5719) (d:=345) p523585577 p523586267 (by decide +kernel))
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p12671 : Nat.Prime 12671 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p523768457 : Nat.Prime 523768457 :=
  certified_prime (a:=3) (f:=[(2, 3), (5167, 1), (12671, 1)]) (.cons p2 (.cons p5167 (.cons p12671 .nil))) (by decide +kernel)
private theorem p10711 : Nat.Prime 10711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p321331 : Nat.Prime 321331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (10711, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10711 .nil)))) (by decide +kernel)
private theorem p523769531 : Nat.Prime 523769531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (163, 1), (321331, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p321331 .nil)))) (by decide +kernel)
private theorem row5720 : Covered 5720 5721 :=
  one (certified_pair (j:=5720) (d:=537) p523768457 p523769531 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6311 : Nat.Prime 6311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p631 .nil))) (by decide +kernel)
private theorem p523951843 : Nat.Prime 523951843 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (101, 1), (137, 1), (6311, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p137 (.cons p6311 .nil))))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p11813 : Nat.Prime 11813 :=
  certified_prime (a:=2) (f:=[(2, 2), (2953, 1)]) (.cons p2 (.cons p2953 .nil)) (by decide +kernel)
private theorem p23627 : Nat.Prime 23627 :=
  certified_prime (a:=2) (f:=[(2, 1), (11813, 1)]) (.cons p2 (.cons p11813 .nil)) (by decide +kernel)
private theorem p523952353 : Nat.Prime 523952353 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (7, 1), (11, 1), (23627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23627 .nil))))) (by decide +kernel)
private theorem row5721 : Covered 5721 5722 :=
  one (certified_pair (j:=5721) (d:=255) p523951843 p523952353 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p13103371 : Nat.Prime 13103371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (7, 1), (2311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2311 .nil))))) (by decide +kernel)
private theorem p524134841 : Nat.Prime 524134841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13103371, 1)]) (.cons p2 (.cons p5 (.cons p13103371 .nil))) (by decide +kernel)
private theorem p76249 : Nat.Prime 76249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (353, 1)]) (.cons p2 (.cons p3 (.cons p353 .nil))) (by decide +kernel)
private theorem p524135627 : Nat.Prime 524135627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (491, 1), (76249, 1)]) (.cons p2 (.cons p7 (.cons p491 (.cons p76249 .nil)))) (by decide +kernel)
private theorem row5722 : Covered 5722 5723 :=
  one (certified_pair (j:=5722) (d:=393) p524134841 p524135627 (by decide +kernel))
private theorem p7457 : Nat.Prime 7457 :=
  certified_prime (a:=3) (f:=[(2, 5), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p328109 : Nat.Prime 328109 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (7457, 1)]) (.cons p2 (.cons p11 (.cons p7457 .nil))) (by decide +kernel)
private theorem p524318183 : Nat.Prime 524318183 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (47, 1), (328109, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p328109 .nil)))) (by decide +kernel)
private theorem p535019 : Nat.Prime 535019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (83, 1), (293, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p293 .nil)))) (by decide +kernel)
private theorem p524318621 : Nat.Prime 524318621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (535019, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p535019 .nil)))) (by decide +kernel)
private theorem row5723 : Covered 5723 5724 :=
  one (certified_pair (j:=5723) (d:=219) p524318183 p524318621 (by decide +kernel))
private theorem p12488131 : Nat.Prime 12488131 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (67, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p67 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p524501503 : Nat.Prime 524501503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (12488131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12488131 .nil)))) (by decide +kernel)
private theorem p1748339 : Nat.Prime 1748339 :=
  certified_prime (a:=6) (f:=[(2, 1), (31, 1), (163, 1), (173, 1)]) (.cons p2 (.cons p31 (.cons p163 (.cons p173 .nil)))) (by decide +kernel)
private theorem p524501701 : Nat.Prime 524501701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (1748339, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1748339 .nil)))) (by decide +kernel)
private theorem row5724 : Covered 5724 5725 :=
  one (certified_pair (j:=5724) (d:=99) p524501503 p524501701 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p8501 : Nat.Prime 8501 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 3), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p170021 : Nat.Prime 170021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (8501, 1)]) (.cons p2 (.cons p5 (.cons p8501 .nil))) (by decide +kernel)
private theorem p524684807 : Nat.Prime 524684807 :=
  certified_prime (a:=5) (f:=[(2, 1), (1543, 1), (170021, 1)]) (.cons p2 (.cons p1543 (.cons p170021 .nil))) (by decide +kernel)
private theorem p936937 : Nat.Prime 936937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p3747749 : Nat.Prime 3747749 :=
  certified_prime (a:=2) (f:=[(2, 2), (936937, 1)]) (.cons p2 (.cons p936937 .nil)) (by decide +kernel)
private theorem p524684861 : Nat.Prime 524684861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (3747749, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3747749 .nil)))) (by decide +kernel)
private theorem row5725 : Covered 5725 5726 :=
  one (certified_pair (j:=5725) (d:=27) p524684807 p524684861 (by decide +kernel))
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p9781 : Nat.Prime 9781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p524868023 : Nat.Prime 524868023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3833, 1), (9781, 1)]) (.cons p2 (.cons p7 (.cons p3833 (.cons p9781 .nil)))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p296201 : Nat.Prime 296201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (1481, 1)]) (.cons p2 (.cons p5 (.cons p1481 .nil))) (by decide +kernel)
private theorem p524868173 : Nat.Prime 524868173 :=
  certified_prime (a:=2) (f:=[(2, 2), (443, 1), (296201, 1)]) (.cons p2 (.cons p443 (.cons p296201 .nil))) (by decide +kernel)
private theorem row5726 : Covered 5726 5727 :=
  one (certified_pair (j:=5726) (d:=75) p524868023 p524868173 (by decide +kernel))
private theorem p17501707 : Nat.Prime 17501707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (653, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p653 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p525051211 : Nat.Prime 525051211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17501707, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17501707 .nil)))) (by decide +kernel)
private theorem p25409 : Nat.Prime 25409 :=
  certified_prime (a:=3) (f:=[(2, 6), (397, 1)]) (.cons p2 (.cons p397 .nil)) (by decide +kernel)
private theorem p525051577 : Nat.Prime 525051577 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (41, 1), (25409, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p25409 .nil))))) (by decide +kernel)
private theorem row5727 : Covered 5727 5728 :=
  one (certified_pair (j:=5727) (d:=183) p525051211 p525051577 (by decide +kernel))
private theorem p19469 : Nat.Prime 19469 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (157, 1)]) (.cons p2 (.cons p31 (.cons p157 .nil))) (by decide +kernel)
private theorem p525234683 : Nat.Prime 525234683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (47, 1), (19469, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p47 (.cons p19469 .nil))))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p525234761 : Nat.Prime 525234761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1933, 1), (6793, 1)]) (.cons p2 (.cons p5 (.cons p1933 (.cons p6793 .nil)))) (by decide +kernel)
private theorem row5728 : Covered 5728 5729 :=
  one (certified_pair (j:=5728) (d:=39) p525234683 p525234761 (by decide +kernel))
private theorem p7951 : Nat.Prime 7951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p525417983 : Nat.Prime 525417983 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (37, 1), (47, 1), (7951, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p47 (.cons p7951 .nil))))) (by decide +kernel)
private theorem p536141 : Nat.Prime 536141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (2437, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2437 .nil)))) (by decide +kernel)
private theorem p525418181 : Nat.Prime 525418181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (536141, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p536141 .nil)))) (by decide +kernel)
private theorem row5729 : Covered 5729 5730 :=
  one (certified_pair (j:=5729) (d:=99) p525417983 p525418181 (by decide +kernel))
private theorem p2576477 : Nat.Prime 2576477 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (19, 1), (29, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p167 .nil))))) (by decide +kernel)
private theorem p525601309 : Nat.Prime 525601309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (2576477, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2576477 .nil)))) (by decide +kernel)
private theorem p163129 : Nat.Prime 163129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p971 .nil)))) (by decide +kernel)
private theorem p525601639 : Nat.Prime 525601639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (179, 1), (163129, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p163129 .nil)))) (by decide +kernel)
private theorem row5730 : Covered 5730 5731 :=
  one (certified_pair (j:=5730) (d:=165) p525601309 p525601639 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p191473 : Nat.Prime 191473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (3989, 1)]) (.cons p2 (.cons p3 (.cons p3989 .nil))) (by decide +kernel)
private theorem p525784859 : Nat.Prime 525784859 :=
  certified_prime (a:=2) (f:=[(2, 1), (1373, 1), (191473, 1)]) (.cons p2 (.cons p1373 (.cons p191473 .nil))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p16430779 : Nat.Prime 16430779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (13, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1433 .nil))))) (by decide +kernel)
private theorem p65723117 : Nat.Prime 65723117 :=
  certified_prime (a:=2) (f:=[(2, 2), (16430779, 1)]) (.cons p2 (.cons p16430779 .nil)) (by decide +kernel)
private theorem p525784937 : Nat.Prime 525784937 :=
  certified_prime (a:=3) (f:=[(2, 3), (65723117, 1)]) (.cons p2 (.cons p65723117 .nil)) (by decide +kernel)
private theorem row5731 : Covered 5731 5732 :=
  one (certified_pair (j:=5731) (d:=39) p525784859 p525784937 (by decide +kernel))
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p525968327 : Nat.Prime 525968327 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (4357, 1), (4643, 1)]) (.cons p2 (.cons p13 (.cons p4357 (.cons p4643 .nil)))) (by decide +kernel)
private theorem p939229 : Nat.Prime 939229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (41, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p83 .nil))))) (by decide +kernel)
private theorem p3756917 : Nat.Prime 3756917 :=
  certified_prime (a:=2) (f:=[(2, 2), (939229, 1)]) (.cons p2 (.cons p939229 .nil)) (by decide +kernel)
private theorem p525968381 : Nat.Prime 525968381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (3756917, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3756917 .nil)))) (by decide +kernel)
private theorem row5732 : Covered 5732 5733 :=
  one (certified_pair (j:=5732) (d:=27) p525968327 p525968381 (by decide +kernel))
private theorem p21922993 : Nat.Prime 21922993 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (7, 2), (13, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p239 .nil))))) (by decide +kernel)
private theorem p526151833 : Nat.Prime 526151833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (21922993, 1)]) (.cons p2 (.cons p3 (.cons p21922993 .nil))) (by decide +kernel)
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p526151851 : Nat.Prime 526151851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (79, 1), (6343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 (.cons p6343 .nil)))))) (by decide +kernel)
private theorem row5733 : Covered 5733 5734 :=
  one (certified_pair (j:=5733) (d:=9) p526151833 p526151851 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p526335221 : Nat.Prime 526335221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (499, 1), (2293, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p499 (.cons p2293 .nil))))) (by decide +kernel)
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3417763 : Nat.Prime 3417763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (149, 1), (3823, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p3823 .nil)))) (by decide +kernel)
private theorem p526335503 : Nat.Prime 526335503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (3417763, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p3417763 .nil)))) (by decide +kernel)
private theorem row5734 : Covered 5734 5735 :=
  one (certified_pair (j:=5734) (d:=141) p526335221 p526335503 (by decide +kernel))
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p526518257 : Nat.Prime 526518257 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (1279, 1), (2339, 1)]) (.cons p2 (.cons p11 (.cons p1279 (.cons p2339 .nil)))) (by decide +kernel)
private theorem p626809 : Nat.Prime 626809 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (7, 2), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p52651957 : Nat.Prime 52651957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (626809, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p626809 .nil)))) (by decide +kernel)
private theorem p526519571 : Nat.Prime 526519571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (52651957, 1)]) (.cons p2 (.cons p5 (.cons p52651957 .nil))) (by decide +kernel)
private theorem row5735 : Covered 5735 5736 :=
  one (certified_pair (j:=5735) (d:=657) p526518257 p526519571 (by decide +kernel))
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p526702459 : Nat.Prime 526702459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (1693, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1693 (.cons p2729 .nil))))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p7315313 : Nat.Prime 7315313 :=
  certified_prime (a:=3) (f:=[(2, 4), (239, 1), (1913, 1)]) (.cons p2 (.cons p239 (.cons p1913 .nil))) (by decide +kernel)
private theorem p526702537 : Nat.Prime 526702537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7315313, 1)]) (.cons p2 (.cons p3 (.cons p7315313 .nil))) (by decide +kernel)
private theorem row5736 : Covered 5736 5737 :=
  one (certified_pair (j:=5736) (d:=39) p526702459 p526702537 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p263442143 : Nat.Prime 263442143 :=
  certified_prime (a:=5) (f:=[(2, 1), (367, 1), (379, 1), (947, 1)]) (.cons p2 (.cons p367 (.cons p379 (.cons p947 .nil)))) (by decide +kernel)
private theorem p526884287 : Nat.Prime 526884287 :=
  certified_prime (a:=5) (f:=[(2, 1), (263442143, 1)]) (.cons p2 (.cons p263442143 .nil)) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9221 : Nat.Prime 9221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p461 .nil))) (by decide +kernel)
private theorem p526887941 : Nat.Prime 526887941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2857, 1), (9221, 1)]) (.cons p2 (.cons p5 (.cons p2857 (.cons p9221 .nil)))) (by decide +kernel)
private theorem row5737 : Covered 5737 5738 :=
  one (certified_pair (j:=5737) (d:=1827) p526884287 p526887941 (by decide +kernel))
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p527069273 : Nat.Prime 527069273 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (1709, 1), (2029, 1)]) (.cons p2 (.cons p19 (.cons p1709 (.cons p2029 .nil)))) (by decide +kernel)
private theorem p301183 : Nat.Prime 301183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (71, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p101 .nil))))) (by decide +kernel)
private theorem p527070251 : Nat.Prime 527070251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (7, 1), (301183, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p301183 .nil)))) (by decide +kernel)
private theorem row5738 : Covered 5738 5739 :=
  one (certified_pair (j:=5738) (d:=489) p527069273 p527070251 (by decide +kernel))
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p11087 : Nat.Prime 11087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p241 .nil))) (by decide +kernel)
private theorem p527253373 : Nat.Prime 527253373 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1321, 1), (11087, 1)]) (.cons p2 (.cons p3 (.cons p1321 (.cons p11087 .nil)))) (by decide +kernel)
private theorem p2510731 : Nat.Prime 2510731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (17, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p547 .nil))))) (by decide +kernel)
private theorem p527253511 : Nat.Prime 527253511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (2510731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2510731 .nil))))) (by decide +kernel)
private theorem row5739 : Covered 5739 5740 :=
  one (certified_pair (j:=5739) (d:=69) p527253373 p527253511 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p52743709 : Nat.Prime 52743709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (881, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p881 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p527437091 : Nat.Prime 527437091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (52743709, 1)]) (.cons p2 (.cons p5 (.cons p52743709 .nil))) (by decide +kernel)
private theorem p4120603 : Nat.Prime 4120603 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (359, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p1913 .nil)))) (by decide +kernel)
private theorem p16482413 : Nat.Prime 16482413 :=
  certified_prime (a:=2) (f:=[(2, 2), (4120603, 1)]) (.cons p2 (.cons p4120603 .nil)) (by decide +kernel)
private theorem p527437217 : Nat.Prime 527437217 :=
  certified_prime (a:=3) (f:=[(2, 5), (16482413, 1)]) (.cons p2 (.cons p16482413 .nil)) (by decide +kernel)
private theorem row5740 : Covered 5740 5741 :=
  one (certified_pair (j:=5740) (d:=63) p527437091 p527437217 (by decide +kernel))
private theorem p2867503 : Nat.Prime 2867503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p1889 .nil))))) (by decide +kernel)
private theorem p527620553 : Nat.Prime 527620553 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (2867503, 1)]) (.cons p2 (.cons p23 (.cons p2867503 .nil))) (by decide +kernel)
private theorem p1911671 : Nat.Prime 1911671 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (149, 1), (1283, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p1283 .nil)))) (by decide +kernel)
private theorem p11470027 : Nat.Prime 11470027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1911671, 1)]) (.cons p2 (.cons p3 (.cons p1911671 .nil))) (by decide +kernel)
private theorem p527621243 : Nat.Prime 527621243 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (11470027, 1)]) (.cons p2 (.cons p23 (.cons p11470027 .nil))) (by decide +kernel)
private theorem row5741 : Covered 5741 5742 :=
  one (certified_pair (j:=5741) (d:=345) p527620553 p527621243 (by decide +kernel))
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p527804617 : Nat.Prime 527804617 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (2531, 1), (8689, 1)]) (.cons p2 (.cons p3 (.cons p2531 (.cons p8689 .nil)))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p5864497 : Nat.Prime 5864497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (29, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p383 .nil))))) (by decide +kernel)
private theorem p527804731 : Nat.Prime 527804731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (5864497, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5864497 .nil)))) (by decide +kernel)
private theorem row5742 : Covered 5742 5743 :=
  one (certified_pair (j:=5742) (d:=57) p527804617 p527804731 (by decide +kernel))
private theorem p4969 : Nat.Prime 4969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p288203 : Nat.Prime 288203 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (4969, 1)]) (.cons p2 (.cons p29 (.cons p4969 .nil))) (by decide +kernel)
private theorem p527987897 : Nat.Prime 527987897 :=
  certified_prime (a:=3) (f:=[(2, 3), (229, 1), (288203, 1)]) (.cons p2 (.cons p229 (.cons p288203 .nil))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p527989067 : Nat.Prime 527989067 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3), (241, 1), (823, 1)]) (.cons p2 (.cons p11 (.cons p241 (.cons p823 .nil)))) (by decide +kernel)
private theorem row5743 : Covered 5743 5744 :=
  one (certified_pair (j:=5743) (d:=585) p527987897 p527989067 (by decide +kernel))
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p528172067 : Nat.Prime 528172067 :=
  certified_prime (a:=2) (f:=[(2, 1), (331, 1), (443, 1), (1801, 1)]) (.cons p2 (.cons p331 (.cons p443 (.cons p1801 .nil)))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p15101 : Nat.Prime 15101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p528172577 : Nat.Prime 528172577 :=
  certified_prime (a:=3) (f:=[(2, 5), (1093, 1), (15101, 1)]) (.cons p2 (.cons p1093 (.cons p15101 .nil))) (by decide +kernel)
private theorem row5744 : Covered 5744 5745 :=
  one (certified_pair (j:=5744) (d:=255) p528172067 p528172577 (by decide +kernel))
private theorem p528356137 : Nat.Prime 528356137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (43, 1), (61, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 (.cons p61 (.cons p109 .nil))))))) (by decide +kernel)
private theorem p528356251 : Nat.Prime 528356251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 5), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p101 .nil))))) (by decide +kernel)
private theorem row5745 : Covered 5745 5746 :=
  one (certified_pair (j:=5745) (d:=57) p528356137 p528356251 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p165479 : Nat.Prime 165479 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (31, 1), (157, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p157 .nil)))) (by decide +kernel)
private theorem p528539927 : Nat.Prime 528539927 :=
  certified_prime (a:=5) (f:=[(2, 1), (1597, 1), (165479, 1)]) (.cons p2 (.cons p1597 (.cons p165479 .nil))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p528540269 : Nat.Prime 528540269 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (2683, 1), (2897, 1)]) (.cons p2 (.cons p17 (.cons p2683 (.cons p2897 .nil)))) (by decide +kernel)
private theorem row5746 : Covered 5746 5747 :=
  one (certified_pair (j:=5746) (d:=171) p528539927 p528540269 (by decide +kernel))
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p124699 : Nat.Prime 124699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2969, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2969 .nil)))) (by decide +kernel)
private theorem p528723761 : Nat.Prime 528723761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1), (124699, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p124699 .nil)))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p24032923 : Nat.Prime 24032923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1429, 1), (2803, 1)]) (.cons p2 (.cons p3 (.cons p1429 (.cons p2803 .nil)))) (by decide +kernel)
private theorem p528724307 : Nat.Prime 528724307 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (24032923, 1)]) (.cons p2 (.cons p11 (.cons p24032923 .nil))) (by decide +kernel)
private theorem row5747 : Covered 5747 5748 :=
  one (certified_pair (j:=5747) (d:=273) p528723761 p528724307 (by decide +kernel))
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p528907891 : Nat.Prime 528907891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (419, 1), (6011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p419 (.cons p6011 .nil)))))) (by decide +kernel)
private theorem p528908113 : Nat.Prime 528908113 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (31, 1), (109, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p109 (.cons p1087 .nil))))) (by decide +kernel)
private theorem row5748 : Covered 5748 5749 :=
  one (certified_pair (j:=5748) (d:=111) p528907891 p528908113 (by decide +kernel))
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p413353 : Nat.Prime 413353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5741, 1)]) (.cons p2 (.cons p3 (.cons p5741 .nil))) (by decide +kernel)
private theorem p16534121 : Nat.Prime 16534121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (413353, 1)]) (.cons p2 (.cons p5 (.cons p413353 .nil))) (by decide +kernel)
private theorem p529091873 : Nat.Prime 529091873 :=
  certified_prime (a:=3) (f:=[(2, 5), (16534121, 1)]) (.cons p2 (.cons p16534121 .nil)) (by decide +kernel)
private theorem p39163 : Nat.Prime 39163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p107 .nil)))) (by decide +kernel)
private theorem p529092131 : Nat.Prime 529092131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (193, 1), (39163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p193 (.cons p39163 .nil))))) (by decide +kernel)
private theorem row5749 : Covered 5749 5750 :=
  one (certified_pair (j:=5749) (d:=129) p529091873 p529092131 (by decide +kernel))
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p264638009 : Nat.Prime 264638009 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (239, 1), (2269, 1)]) (.cons p2 (.cons p61 (.cons p239 (.cons p2269 .nil)))) (by decide +kernel)
private theorem p529276019 : Nat.Prime 529276019 :=
  certified_prime (a:=2) (f:=[(2, 1), (264638009, 1)]) (.cons p2 (.cons p264638009 .nil)) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p675097 : Nat.Prime 675097 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p529276049 : Nat.Prime 529276049 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (675097, 1)]) (.cons p2 (.cons p7 (.cons p675097 .nil))) (by decide +kernel)
private theorem row5750 : Covered 5750 5751 :=
  one (certified_pair (j:=5750) (d:=15) p529276019 p529276049 (by decide +kernel))
private theorem p88243327 : Nat.Prime 88243327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1279, 1), (3833, 1)]) (.cons p2 (.cons p3 (.cons p1279 (.cons p3833 .nil)))) (by decide +kernel)
private theorem p529459963 : Nat.Prime 529459963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (88243327, 1)]) (.cons p2 (.cons p3 (.cons p88243327 .nil))) (by decide +kernel)
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p529460233 : Nat.Prime 529460233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (37, 1), (4483, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p37 (.cons p4483 .nil)))))) (by decide +kernel)
private theorem row5751 : Covered 5751 5752 :=
  one (certified_pair (j:=5751) (d:=135) p529459963 p529460233 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p14741 : Nat.Prime 14741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p529644131 : Nat.Prime 529644131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3593, 1), (14741, 1)]) (.cons p2 (.cons p5 (.cons p3593 (.cons p14741 .nil)))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p22397 : Nat.Prime 22397 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (509, 1)]) (.cons p2 (.cons p11 (.cons p509 .nil))) (by decide +kernel)
private theorem p529644257 : Nat.Prime 529644257 :=
  certified_prime (a:=3) (f:=[(2, 5), (739, 1), (22397, 1)]) (.cons p2 (.cons p739 (.cons p22397 .nil))) (by decide +kernel)
private theorem row5752 : Covered 5752 5753 :=
  one (certified_pair (j:=5752) (d:=63) p529644131 p529644257 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p68791 : Nat.Prime 68791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2293 .nil)))) (by decide +kernel)
private theorem p529828283 : Nat.Prime 529828283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3851, 1), (68791, 1)]) (.cons p2 (.cons p3851 (.cons p68791 .nil))) (by decide +kernel)
private theorem p13245709 : Nat.Prime 13245709 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (137, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 (.cons p1151 .nil))))) (by decide +kernel)
private theorem p529828361 : Nat.Prime 529828361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13245709, 1)]) (.cons p2 (.cons p5 (.cons p13245709 .nil))) (by decide +kernel)
private theorem row5753 : Covered 5753 5754 :=
  one (certified_pair (j:=5753) (d:=39) p529828283 p529828361 (by decide +kernel))
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p71411 : Nat.Prime 71411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p193 .nil)))) (by decide +kernel)
private theorem p530012443 : Nat.Prime 530012443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1237, 1), (71411, 1)]) (.cons p2 (.cons p3 (.cons p1237 (.cons p71411 .nil)))) (by decide +kernel)
private theorem p1472257 : Nat.Prime 1472257 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 4), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p530012521 : Nat.Prime 530012521 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (1472257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1472257 .nil)))) (by decide +kernel)
private theorem row5754 : Covered 5754 5755 :=
  one (certified_pair (j:=5754) (d:=39) p530012443 p530012521 (by decide +kernel))
private theorem p7159 : Nat.Prime 7159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p1193 .nil))) (by decide +kernel)
private theorem p501131 : Nat.Prime 501131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (7159, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7159 .nil)))) (by decide +kernel)
private theorem p530196599 : Nat.Prime 530196599 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 2), (501131, 1)]) (.cons p2 (.cons p23 (.cons p501131 .nil))) (by decide +kernel)
private theorem p10009 : Nat.Prime 10009 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p530196749 : Nat.Prime 530196749 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (41, 1), (10009, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p41 (.cons p10009 .nil))))) (by decide +kernel)
private theorem row5755 : Covered 5755 5756 :=
  one (certified_pair (j:=5755) (d:=75) p530196599 p530196749 (by decide +kernel))
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p530380517 : Nat.Prime 530380517 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (2399, 1), (2909, 1)]) (.cons p2 (.cons p19 (.cons p2399 (.cons p2909 .nil)))) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p20357 : Nat.Prime 20357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (727, 1)]) (.cons p2 (.cons p7 (.cons p727 .nil))) (by decide +kernel)
private theorem p530381279 : Nat.Prime 530381279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (1861, 1), (20357, 1)]) (.cons p2 (.cons p7 (.cons p1861 (.cons p20357 .nil)))) (by decide +kernel)
private theorem row5756 : Covered 5756 5757 :=
  one (certified_pair (j:=5756) (d:=381) p530380517 p530381279 (by decide +kernel))
private theorem p127051 : Nat.Prime 127051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p530564977 : Nat.Prime 530564977 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (29, 1), (127051, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p127051 .nil)))) (by decide +kernel)
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p17685511 : Nat.Prime 17685511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1), (3257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p3257 .nil))))) (by decide +kernel)
private theorem p530565331 : Nat.Prime 530565331 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (17685511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17685511 .nil)))) (by decide +kernel)
private theorem row5757 : Covered 5757 5758 :=
  one (certified_pair (j:=5757) (d:=177) p530564977 p530565331 (by decide +kernel))
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p67559 : Nat.Prime 67559 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (1987, 1)]) (.cons p2 (.cons p17 (.cons p1987 .nil))) (by decide +kernel)
private theorem p135119 : Nat.Prime 135119 :=
  certified_prime (a:=17) (f:=[(2, 1), (67559, 1)]) (.cons p2 (.cons p67559 .nil)) (by decide +kernel)
private theorem p270239 : Nat.Prime 270239 :=
  certified_prime (a:=7) (f:=[(2, 1), (135119, 1)]) (.cons p2 (.cons p135119 .nil)) (by decide +kernel)
private theorem p530749397 : Nat.Prime 530749397 :=
  certified_prime (a:=2) (f:=[(2, 2), (491, 1), (270239, 1)]) (.cons p2 (.cons p491 (.cons p270239 .nil))) (by decide +kernel)
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p13229 : Nat.Prime 13229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3307, 1)]) (.cons p2 (.cons p3307 .nil)) (by decide +kernel)
private theorem p264581 : Nat.Prime 264581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13229, 1)]) (.cons p2 (.cons p5 (.cons p13229 .nil))) (by decide +kernel)
private theorem p530749487 : Nat.Prime 530749487 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (59, 1), (264581, 1)]) (.cons p2 (.cons p17 (.cons p59 (.cons p264581 .nil)))) (by decide +kernel)
private theorem row5758 : Covered 5758 5759 :=
  one (certified_pair (j:=5758) (d:=45) p530749397 p530749487 (by decide +kernel))
private theorem p530933657 : Nat.Prime 530933657 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (277, 1), (947, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p277 (.cons p947 .nil))))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p10313 : Nat.Prime 10313 :=
  certified_prime (a:=3) (f:=[(2, 3), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p25741 : Nat.Prime 25741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p530933867 : Nat.Prime 530933867 :=
  certified_prime (a:=2) (f:=[(2, 1), (10313, 1), (25741, 1)]) (.cons p2 (.cons p10313 (.cons p25741 .nil))) (by decide +kernel)
private theorem row5759 : Covered 5759 5760 :=
  one (certified_pair (j:=5759) (d:=105) p530933657 p530933867 (by decide +kernel))
private theorem p24623 : Nat.Prime 24623 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (947, 1)]) (.cons p2 (.cons p13 (.cons p947 .nil))) (by decide +kernel)
private theorem p531118111 : Nat.Prime 531118111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (719, 1), (24623, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p719 (.cons p24623 .nil))))) (by decide +kernel)
private theorem p531118117 : Nat.Prime 531118117 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (23, 2), (167, 2)]) (.cons p2 (.cons p3 (.cons p23 (.cons p167 .nil)))) (by decide +kernel)
private theorem row5760 : Covered 5760 5761 :=
  one (certified_pair (j:=5760) (d:=3) p531118111 p531118117 (by decide +kernel))
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p132825457 : Nat.Prime 132825457 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (641, 1), (1439, 1)]) (.cons p2 (.cons p3 (.cons p641 (.cons p1439 .nil)))) (by decide +kernel)
private theorem p531301829 : Nat.Prime 531301829 :=
  certified_prime (a:=2) (f:=[(2, 2), (132825457, 1)]) (.cons p2 (.cons p132825457 .nil)) (by decide +kernel)
private theorem p3964949 : Nat.Prime 3964949 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (76249, 1)]) (.cons p2 (.cons p13 (.cons p76249 .nil))) (by decide +kernel)
private theorem p531303167 : Nat.Prime 531303167 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (3964949, 1)]) (.cons p2 (.cons p67 (.cons p3964949 .nil))) (by decide +kernel)
private theorem row5761 : Covered 5761 5762 :=
  one (certified_pair (j:=5761) (d:=669) p531301829 p531303167 (by decide +kernel))
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p11161 : Nat.Prime 11161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p531486821 : Nat.Prime 531486821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2381, 1), (11161, 1)]) (.cons p2 (.cons p5 (.cons p2381 (.cons p11161 .nil)))) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p265743503 : Nat.Prime 265743503 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (401, 1), (3217, 1)]) (.cons p2 (.cons p103 (.cons p401 (.cons p3217 .nil)))) (by decide +kernel)
private theorem p531487007 : Nat.Prime 531487007 :=
  certified_prime (a:=5) (f:=[(2, 1), (265743503, 1)]) (.cons p2 (.cons p265743503 .nil)) (by decide +kernel)
private theorem row5762 : Covered 5762 5763 :=
  one (certified_pair (j:=5762) (d:=93) p531486821 p531487007 (by decide +kernel))
private theorem p16943 : Nat.Prime 16943 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (197, 1)]) (.cons p2 (.cons p43 (.cons p197 .nil))) (by decide +kernel)
private theorem p531671341 : Nat.Prime 531671341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (523, 1), (16943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p523 (.cons p16943 .nil))))) (by decide +kernel)
private theorem p13913 : Nat.Prime 13913 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (47, 1)]) (.cons p2 (.cons p37 (.cons p47 .nil))) (by decide +kernel)
private theorem p531671383 : Nat.Prime 531671383 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (193, 1), (13913, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 (.cons p13913 .nil))))) (by decide +kernel)
private theorem row5763 : Covered 5763 5764 :=
  one (certified_pair (j:=5763) (d:=21) p531671341 p531671383 (by decide +kernel))
private theorem p28619 : Nat.Prime 28619 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (349, 1)]) (.cons p2 (.cons p41 (.cons p349 .nil))) (by decide +kernel)
private theorem p531855497 : Nat.Prime 531855497 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (101, 1), (28619, 1)]) (.cons p2 (.cons p23 (.cons p101 (.cons p28619 .nil)))) (by decide +kernel)
private theorem p340061 : Nat.Prime 340061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (347, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p347 .nil)))) (by decide +kernel)
private theorem p680123 : Nat.Prime 680123 :=
  certified_prime (a:=2) (f:=[(2, 1), (340061, 1)]) (.cons p2 (.cons p340061 .nil)) (by decide +kernel)
private theorem p531856187 : Nat.Prime 531856187 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (23, 1), (680123, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p680123 .nil)))) (by decide +kernel)
private theorem row5764 : Covered 5764 5765 :=
  one (certified_pair (j:=5764) (d:=345) p531855497 p531856187 (by decide +kernel))
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p532040189 : Nat.Prime 532040189 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (353, 1), (8017, 1)]) (.cons p2 (.cons p47 (.cons p353 (.cons p8017 .nil)))) (by decide +kernel)
private theorem p49529 : Nat.Prime 49529 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (151, 1)]) (.cons p2 (.cons p41 (.cons p151 .nil))) (by decide +kernel)
private theorem p532040519 : Nat.Prime 532040519 :=
  certified_prime (a:=19) (f:=[(2, 1), (41, 1), (131, 1), (49529, 1)]) (.cons p2 (.cons p41 (.cons p131 (.cons p49529 .nil)))) (by decide +kernel)
private theorem row5765 : Covered 5765 5766 :=
  one (certified_pair (j:=5765) (d:=165) p532040189 p532040519 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p38567 : Nat.Prime 38567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1753, 1)]) (.cons p2 (.cons p11 (.cons p1753 .nil))) (by decide +kernel)
private theorem p1928351 : Nat.Prime 1928351 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (38567, 1)]) (.cons p2 (.cons p5 (.cons p38567 .nil))) (by decide +kernel)
private theorem p532224877 : Nat.Prime 532224877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (1928351, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1928351 .nil)))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p532224919 : Nat.Prime 532224919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (251, 1), (4363, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p4363 .nil)))) (by decide +kernel)
private theorem row5766 : Covered 5766 5767 :=
  one (certified_pair (j:=5766) (d:=21) p532224877 p532224919 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p79393 : Nat.Prime 79393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p827 .nil))) (by decide +kernel)
private theorem p532409459 : Nat.Prime 532409459 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (479, 1), (79393, 1)]) (.cons p2 (.cons p7 (.cons p479 (.cons p79393 .nil)))) (by decide +kernel)
private theorem p532409489 : Nat.Prime 532409489 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 2), (19, 1), (43, 1), (241, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p43 (.cons p241 .nil))))) (by decide +kernel)
private theorem row5767 : Covered 5767 5768 :=
  one (certified_pair (j:=5767) (d:=15) p532409459 p532409489 (by decide +kernel))
private theorem p44501 : Nat.Prime 44501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p89003 : Nat.Prime 89003 :=
  certified_prime (a:=2) (f:=[(2, 1), (44501, 1)]) (.cons p2 (.cons p44501 .nil)) (by decide +kernel)
private theorem p532593953 : Nat.Prime 532593953 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (17, 1), (89003, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p89003 .nil)))) (by decide +kernel)
private theorem p532594211 : Nat.Prime 532594211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (101, 2), (227, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p101 (.cons p227 .nil))))) (by decide +kernel)
private theorem row5768 : Covered 5768 5769 :=
  one (certified_pair (j:=5768) (d:=129) p532593953 p532594211 (by decide +kernel))
private theorem p11903 : Nat.Prime 11903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p541 .nil))) (by decide +kernel)
private theorem p88796381 : Nat.Prime 88796381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (373, 1), (11903, 1)]) (.cons p2 (.cons p5 (.cons p373 (.cons p11903 .nil)))) (by decide +kernel)
private theorem p532778287 : Nat.Prime 532778287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (88796381, 1)]) (.cons p2 (.cons p3 (.cons p88796381 .nil))) (by decide +kernel)
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p532779157 : Nat.Prime 532779157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 3), (13, 1), (3319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p3319 .nil))))) (by decide +kernel)
private theorem row5769 : Covered 5769 5770 :=
  one (certified_pair (j:=5769) (d:=435) p532778287 p532779157 (by decide +kernel))
private theorem p28657 : Nat.Prime 28657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p532962887 : Nat.Prime 532962887 :=
  certified_prime (a:=10) (f:=[(2, 1), (17, 1), (547, 1), (28657, 1)]) (.cons p2 (.cons p17 (.cons p547 (.cons p28657 .nil)))) (by decide +kernel)
private theorem p761377 : Nat.Prime 761377 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p103 .nil))))) (by decide +kernel)
private theorem p532963901 : Nat.Prime 532963901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (761377, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p761377 .nil)))) (by decide +kernel)
private theorem row5770 : Covered 5770 5771 :=
  one (certified_pair (j:=5770) (d:=507) p532962887 p532963901 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p533147213 : Nat.Prime 533147213 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1549, 1), (6619, 1)]) (.cons p2 (.cons p13 (.cons p1549 (.cons p6619 .nil)))) (by decide +kernel)
private theorem p9049 : Nat.Prime 9049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p533148983 : Nat.Prime 533148983 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (331, 1), (9049, 1)]) (.cons p2 (.cons p89 (.cons p331 (.cons p9049 .nil)))) (by decide +kernel)
private theorem row5771 : Covered 5771 5772 :=
  one (certified_pair (j:=5771) (d:=885) p533147213 p533148983 (by decide +kernel))
private theorem p533332321 : Nat.Prime 533332321 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (439, 1), (2531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p439 (.cons p2531 .nil))))) (by decide +kernel)
private theorem p533333347 : Nat.Prime 533333347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1), (47, 1), (2969, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p47 (.cons p2969 .nil)))))) (by decide +kernel)
private theorem row5772 : Covered 5772 5773 :=
  one (certified_pair (j:=5772) (d:=513) p533332321 p533333347 (by decide +kernel))
private theorem p6653 : Nat.Prime 6653 :=
  certified_prime (a:=2) (f:=[(2, 2), (1663, 1)]) (.cons p2 (.cons p1663 .nil)) (by decide +kernel)
private theorem p533517377 : Nat.Prime 533517377 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (179, 1), (6653, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p6653 .nil)))) (by decide +kernel)
private theorem p533517827 : Nat.Prime 533517827 :=
  certified_prime (a:=2) (f:=[(2, 1), (283, 1), (499, 1), (1889, 1)]) (.cons p2 (.cons p283 (.cons p499 (.cons p1889 .nil)))) (by decide +kernel)
private theorem row5773 : Covered 5773 5774 :=
  one (certified_pair (j:=5773) (d:=225) p533517377 p533517827 (by decide +kernel))
private theorem p8627 : Nat.Prime 8627 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (227, 1)]) (.cons p2 (.cons p19 (.cons p227 .nil))) (by decide +kernel)
private theorem p327827 : Nat.Prime 327827 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (8627, 1)]) (.cons p2 (.cons p19 (.cons p8627 .nil))) (by decide +kernel)
private theorem p533702357 : Nat.Prime 533702357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (327827, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p327827 .nil)))) (by decide +kernel)
private theorem p110269 : Nat.Prime 110269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p1102691 : Nat.Prime 1102691 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (110269, 1)]) (.cons p2 (.cons p5 (.cons p110269 .nil))) (by decide +kernel)
private theorem p266851223 : Nat.Prime 266851223 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (1102691, 1)]) (.cons p2 (.cons p11 (.cons p1102691 .nil))) (by decide +kernel)
private theorem p533702447 : Nat.Prime 533702447 :=
  certified_prime (a:=5) (f:=[(2, 1), (266851223, 1)]) (.cons p2 (.cons p266851223 .nil)) (by decide +kernel)
private theorem row5774 : Covered 5774 5775 :=
  one (certified_pair (j:=5774) (d:=45) p533702357 p533702447 (by decide +kernel))
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p533887087 : Nat.Prime 533887087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (499, 1), (7753, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p499 (.cons p7753 .nil))))) (by decide +kernel)
private theorem p13421 : Nat.Prime 13421 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p533887381 : Nat.Prime 533887381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (17, 1), (13421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p13421 .nil)))))) (by decide +kernel)
private theorem row5775 : Covered 5775 5776 :=
  one (certified_pair (j:=5775) (d:=147) p533887087 p533887381 (by decide +kernel))
private theorem p83137 : Nat.Prime 83137 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p534072089 : Nat.Prime 534072089 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (73, 1), (83137, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p83137 .nil)))) (by decide +kernel)
private theorem p15913 : Nat.Prime 15913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p534072107 : Nat.Prime 534072107 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (173, 1), (15913, 1)]) (.cons p2 (.cons p97 (.cons p173 (.cons p15913 .nil)))) (by decide +kernel)
private theorem row5776 : Covered 5776 5777 :=
  one (certified_pair (j:=5776) (d:=9) p534072089 p534072107 (by decide +kernel))
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p16217 : Nat.Prime 16217 :=
  certified_prime (a:=3) (f:=[(2, 3), (2027, 1)]) (.cons p2 (.cons p2027 .nil)) (by decide +kernel)
private theorem p129737 : Nat.Prime 129737 :=
  certified_prime (a:=3) (f:=[(2, 3), (16217, 1)]) (.cons p2 (.cons p16217 .nil)) (by decide +kernel)
private theorem p534256967 : Nat.Prime 534256967 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (71, 1), (129737, 1)]) (.cons p2 (.cons p29 (.cons p71 (.cons p129737 .nil)))) (by decide +kernel)
private theorem p2428441 : Nat.Prime 2428441 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (5, 1), (7, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p534257021 : Nat.Prime 534257021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (2428441, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2428441 .nil)))) (by decide +kernel)
private theorem row5777 : Covered 5777 5778 :=
  one (certified_pair (j:=5777) (d:=27) p534256967 p534257021 (by decide +kernel))
private theorem p191969 : Nat.Prime 191969 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (857, 1)]) (.cons p2 (.cons p7 (.cons p857 .nil))) (by decide +kernel)
private theorem p534441697 : Nat.Prime 534441697 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (29, 1), (191969, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p191969 .nil)))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8069 : Nat.Prime 8069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1)]) (.cons p2 (.cons p2017 .nil)) (by decide +kernel)
private theorem p534442147 : Nat.Prime 534442147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (83, 1), (8069, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p83 (.cons p8069 .nil)))))) (by decide +kernel)
private theorem row5778 : Covered 5778 5779 :=
  one (certified_pair (j:=5778) (d:=225) p534441697 p534442147 (by decide +kernel))
private theorem p74357 : Nat.Prime 74357 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (641, 1)]) (.cons p2 (.cons p29 (.cons p641 .nil))) (by decide +kernel)
private theorem p534626831 : Nat.Prime 534626831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (719, 1), (74357, 1)]) (.cons p2 (.cons p5 (.cons p719 (.cons p74357 .nil)))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p19093819 : Nat.Prime 19093819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (83, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p83 (.cons p1667 .nil))))) (by decide +kernel)
private theorem p534626933 : Nat.Prime 534626933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19093819, 1)]) (.cons p2 (.cons p7 (.cons p19093819 .nil))) (by decide +kernel)
private theorem row5779 : Covered 5779 5780 :=
  one (certified_pair (j:=5779) (d:=51) p534626831 p534626933 (by decide +kernel))
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p109279 : Nat.Prime 109279 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (13, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p467 .nil)))) (by decide +kernel)
private theorem p534811427 : Nat.Prime 534811427 :=
  certified_prime (a:=2) (f:=[(2, 1), (2447, 1), (109279, 1)]) (.cons p2 (.cons p2447 (.cons p109279 .nil))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p477511 : Nat.Prime 477511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1447 .nil))))) (by decide +kernel)
private theorem p534812321 : Nat.Prime 534812321 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (477511, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p477511 .nil)))) (by decide +kernel)
private theorem row5780 : Covered 5780 5781 :=
  one (certified_pair (j:=5780) (d:=447) p534811427 p534812321 (by decide +kernel))
private theorem p82561 : Nat.Prime 82561 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p825611 : Nat.Prime 825611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (82561, 1)]) (.cons p2 (.cons p5 (.cons p82561 .nil))) (by decide +kernel)
private theorem p29721997 : Nat.Prime 29721997 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (825611, 1)]) (.cons p2 (.cons p3 (.cons p825611 .nil))) (by decide +kernel)
private theorem p534995947 : Nat.Prime 534995947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29721997, 1)]) (.cons p2 (.cons p3 (.cons p29721997 .nil))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p534997849 : Nat.Prime 534997849 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (23, 1), (41, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p41 (.cons p307 .nil))))))) (by decide +kernel)
private theorem row5781 : Covered 5781 5782 :=
  one (certified_pair (j:=5781) (d:=951) p534995947 p534997849 (by decide +kernel))
private theorem p5009 : Nat.Prime 5009 :=
  certified_prime (a:=3) (f:=[(2, 4), (313, 1)]) (.cons p2 (.cons p313 .nil)) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p26711 : Nat.Prime 26711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2671, 1)]) (.cons p2 (.cons p5 (.cons p2671 .nil))) (by decide +kernel)
private theorem p535181597 : Nat.Prime 535181597 :=
  certified_prime (a:=2) (f:=[(2, 2), (5009, 1), (26711, 1)]) (.cons p2 (.cons p5009 (.cons p26711 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p535182311 : Nat.Prime 535182311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (389, 1), (557, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p389 (.cons p557 .nil)))))) (by decide +kernel)
private theorem row5782 : Covered 5782 5783 :=
  one (certified_pair (j:=5782) (d:=357) p535181597 p535182311 (by decide +kernel))
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p535366877 : Nat.Prime 535366877 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (19, 1), (151, 1), (4241, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p151 (.cons p4241 .nil))))) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p535367207 : Nat.Prime 535367207 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (3467, 1), (7019, 1)]) (.cons p2 (.cons p11 (.cons p3467 (.cons p7019 .nil)))) (by decide +kernel)
private theorem row5783 : Covered 5783 5784 :=
  one (certified_pair (j:=5783) (d:=165) p535366877 p535367207 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p24877 : Nat.Prime 24877 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p14876447 : Nat.Prime 14876447 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (24877, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p24877 .nil)))) (by decide +kernel)
private theorem p535552093 : Nat.Prime 535552093 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (14876447, 1)]) (.cons p2 (.cons p3 (.cons p14876447 .nil))) (by decide +kernel)
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p17851741 : Nat.Prime 17851741 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (113, 1), (2633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p2633 .nil))))) (by decide +kernel)
private theorem p535552231 : Nat.Prime 535552231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17851741, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17851741 .nil)))) (by decide +kernel)
private theorem row5784 : Covered 5784 5785 :=
  one (certified_pair (j:=5784) (d:=69) p535552093 p535552231 (by decide +kernel))
private theorem p1847369 : Nat.Prime 1847369 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (4357, 1)]) (.cons p2 (.cons p53 (.cons p4357 .nil))) (by decide +kernel)
private theorem p535737011 : Nat.Prime 535737011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (1847369, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1847369 .nil)))) (by decide +kernel)
private theorem p307189 : Nat.Prime 307189 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (7, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p535737617 : Nat.Prime 535737617 :=
  certified_prime (a:=3) (f:=[(2, 4), (109, 1), (307189, 1)]) (.cons p2 (.cons p109 (.cons p307189 .nil))) (by decide +kernel)
private theorem row5785 : Covered 5785 5786 :=
  one (certified_pair (j:=5785) (d:=303) p535737011 p535737617 (by decide +kernel))
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p7687 : Nat.Prime 7687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p535922267 : Nat.Prime 535922267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (3169, 1), (7687, 1)]) (.cons p2 (.cons p11 (.cons p3169 (.cons p7687 .nil)))) (by decide +kernel)
private theorem p535922729 : Nat.Prime 535922729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (79, 1), (127, 1), (607, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p127 (.cons p607 .nil))))) (by decide +kernel)
private theorem row5786 : Covered 5786 5787 :=
  one (certified_pair (j:=5786) (d:=231) p535922267 p535922729 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p4254821 : Nat.Prime 4254821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (229, 1), (929, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p929 .nil)))) (by decide +kernel)
private theorem p536107447 : Nat.Prime 536107447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (4254821, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4254821 .nil)))) (by decide +kernel)
private theorem p8935133 : Nat.Prime 8935133 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (23, 1), (29, 1), (197, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p29 (.cons p197 .nil))))) (by decide +kernel)
private theorem p536107981 : Nat.Prime 536107981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (8935133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8935133 .nil)))) (by decide +kernel)
private theorem row5787 : Covered 5787 5788 :=
  one (certified_pair (j:=5787) (d:=267) p536107447 p536107981 (by decide +kernel))
private theorem p13407313 : Nat.Prime 13407313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (61, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 (.cons p241 .nil))))) (by decide +kernel)
private theorem p536292521 : Nat.Prime 536292521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13407313, 1)]) (.cons p2 (.cons p5 (.cons p13407313 .nil))) (by decide +kernel)
private theorem p1181263 : Nat.Prime 1181263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (37, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p313 .nil))))) (by decide +kernel)
private theorem p536293403 : Nat.Prime 536293403 :=
  certified_prime (a:=2) (f:=[(2, 1), (227, 1), (1181263, 1)]) (.cons p2 (.cons p227 (.cons p1181263 .nil))) (by decide +kernel)
private theorem row5788 : Covered 5788 5789 :=
  one (certified_pair (j:=5788) (d:=441) p536292521 p536293403 (by decide +kernel))
private theorem p838247 : Nat.Prime 838247 :=
  certified_prime (a:=5) (f:=[(2, 1), (283, 1), (1481, 1)]) (.cons p2 (.cons p283 (.cons p1481 .nil))) (by decide +kernel)
private theorem p6705977 : Nat.Prime 6705977 :=
  certified_prime (a:=3) (f:=[(2, 3), (838247, 1)]) (.cons p2 (.cons p838247 .nil)) (by decide +kernel)
private theorem p536478161 : Nat.Prime 536478161 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (6705977, 1)]) (.cons p2 (.cons p5 (.cons p6705977 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p495821 : Nat.Prime 495821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (1907, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1907 .nil)))) (by decide +kernel)
private theorem p536478323 : Nat.Prime 536478323 :=
  certified_prime (a:=2) (f:=[(2, 1), (541, 1), (495821, 1)]) (.cons p2 (.cons p541 (.cons p495821 .nil))) (by decide +kernel)
private theorem row5789 : Covered 5789 5790 :=
  one (certified_pair (j:=5789) (d:=81) p536478161 p536478323 (by decide +kernel))
private theorem p193601 : Nat.Prime 193601 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p387203 : Nat.Prime 387203 :=
  certified_prime (a:=2) (f:=[(2, 1), (193601, 1)]) (.cons p2 (.cons p193601 .nil)) (by decide +kernel)
private theorem p536663359 : Nat.Prime 536663359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (387203, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p387203 .nil))))) (by decide +kernel)
private theorem p566101 : Nat.Prime 566101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p536663749 : Nat.Prime 536663749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (566101, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p566101 .nil)))) (by decide +kernel)
private theorem row5790 : Covered 5790 5791 :=
  one (certified_pair (j:=5790) (d:=195) p536663359 p536663749 (by decide +kernel))
private theorem p283447 : Nat.Prime 283447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p181 .nil)))) (by decide +kernel)
private theorem p536848619 : Nat.Prime 536848619 :=
  certified_prime (a:=2) (f:=[(2, 1), (947, 1), (283447, 1)]) (.cons p2 (.cons p947 (.cons p283447 .nil))) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p536849177 : Nat.Prime 536849177 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (401, 1), (2357, 1)]) (.cons p2 (.cons p71 (.cons p401 (.cons p2357 .nil)))) (by decide +kernel)
private theorem row5791 : Covered 5791 5792 :=
  one (certified_pair (j:=5791) (d:=279) p536848619 p536849177 (by decide +kernel))
private theorem p3948781 : Nat.Prime 3948781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (31, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p193 .nil)))))) (by decide +kernel)
private theorem p537034217 : Nat.Prime 537034217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (3948781, 1)]) (.cons p2 (.cons p17 (.cons p3948781 .nil))) (by decide +kernel)
private theorem p33797 : Nat.Prime 33797 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p537034331 : Nat.Prime 537034331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (227, 1), (33797, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p227 (.cons p33797 .nil))))) (by decide +kernel)
private theorem row5792 : Covered 5792 5793 :=
  one (certified_pair (j:=5792) (d:=57) p537034217 p537034331 (by decide +kernel))
private theorem p414521 : Nat.Prime 414521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p241 .nil)))) (by decide +kernel)
private theorem p537219217 : Nat.Prime 537219217 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (414521, 1)]) (.cons p2 (.cons p3 (.cons p414521 .nil))) (by decide +kernel)
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p122653 : Nat.Prime 122653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (3407, 1)]) (.cons p2 (.cons p3 (.cons p3407 .nil))) (by decide +kernel)
private theorem p89536691 : Nat.Prime 89536691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (122653, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p122653 .nil)))) (by decide +kernel)
private theorem p537220147 : Nat.Prime 537220147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89536691, 1)]) (.cons p2 (.cons p3 (.cons p89536691 .nil))) (by decide +kernel)
private theorem row5793 : Covered 5793 5794 :=
  one (certified_pair (j:=5793) (d:=465) p537219217 p537220147 (by decide +kernel))
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p537405041 : Nat.Prime 537405041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (41, 1), (59, 1), (2777, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p59 (.cons p2777 .nil))))) (by decide +kernel)
private theorem p268702601 : Nat.Prime 268702601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (503, 1), (2671, 1)]) (.cons p2 (.cons p5 (.cons p503 (.cons p2671 .nil)))) (by decide +kernel)
private theorem p537405203 : Nat.Prime 537405203 :=
  certified_prime (a:=2) (f:=[(2, 1), (268702601, 1)]) (.cons p2 (.cons p268702601 .nil)) (by decide +kernel)
private theorem row5794 : Covered 5794 5795 :=
  one (certified_pair (j:=5794) (d:=81) p537405041 p537405203 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p7121 : Nat.Prime 7121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p14243 : Nat.Prime 14243 :=
  certified_prime (a:=2) (f:=[(2, 1), (7121, 1)]) (.cons p2 (.cons p7121 .nil)) (by decide +kernel)
private theorem p199403 : Nat.Prime 199403 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (14243, 1)]) (.cons p2 (.cons p7 (.cons p14243 .nil))) (by decide +kernel)
private theorem p537590489 : Nat.Prime 537590489 :=
  certified_prime (a:=3) (f:=[(2, 3), (337, 1), (199403, 1)]) (.cons p2 (.cons p337 (.cons p199403 .nil))) (by decide +kernel)
private theorem p16369 : Nat.Prime 16369 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p16421 : Nat.Prime 16421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p821 .nil))) (by decide +kernel)
private theorem p537590699 : Nat.Prime 537590699 :=
  certified_prime (a:=2) (f:=[(2, 1), (16369, 1), (16421, 1)]) (.cons p2 (.cons p16369 (.cons p16421 .nil))) (by decide +kernel)
private theorem row5795 : Covered 5795 5796 :=
  one (certified_pair (j:=5795) (d:=105) p537590489 p537590699 (by decide +kernel))
private theorem p9787 : Nat.Prime 9787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p537776077 : Nat.Prime 537776077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (241, 1), (9787, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p241 (.cons p9787 .nil))))) (by decide +kernel)
private theorem p905347 : Nat.Prime 905347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (53, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p73 .nil))))) (by decide +kernel)
private theorem p537776119 : Nat.Prime 537776119 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (11, 1), (905347, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p905347 .nil)))) (by decide +kernel)
private theorem row5796 : Covered 5796 5797 :=
  one (certified_pair (j:=5796) (d:=21) p537776077 p537776119 (by decide +kernel))
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p537961499 : Nat.Prime 537961499 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (2153, 1), (7349, 1)]) (.cons p2 (.cons p17 (.cons p2153 (.cons p7349 .nil)))) (by decide +kernel)
private theorem p67245221 : Nat.Prime 67245221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (67, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p107 .nil))))) (by decide +kernel)
private theorem p537961769 : Nat.Prime 537961769 :=
  certified_prime (a:=3) (f:=[(2, 3), (67245221, 1)]) (.cons p2 (.cons p67245221 .nil)) (by decide +kernel)
private theorem row5797 : Covered 5797 5798 :=
  one (certified_pair (j:=5797) (d:=135) p537961499 p537961769 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p1770221 : Nat.Prime 1770221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (61, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p1451 .nil)))) (by decide +kernel)
private theorem p269073593 : Nat.Prime 269073593 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (1770221, 1)]) (.cons p2 (.cons p19 (.cons p1770221 .nil))) (by decide +kernel)
private theorem p538147187 : Nat.Prime 538147187 :=
  certified_prime (a:=2) (f:=[(2, 1), (269073593, 1)]) (.cons p2 (.cons p269073593 .nil)) (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p538147217 : Nat.Prime 538147217 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (241, 1), (2083, 1)]) (.cons p2 (.cons p67 (.cons p241 (.cons p2083 .nil)))) (by decide +kernel)
private theorem row5798 : Covered 5798 5799 :=
  one (certified_pair (j:=5798) (d:=15) p538147187 p538147217 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p538332793 : Nat.Prime 538332793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (71, 1), (431, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p431 (.cons p733 .nil))))) (by decide +kernel)
private theorem p22543 : Nat.Prime 22543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p90173 : Nat.Prime 90173 :=
  certified_prime (a:=2) (f:=[(2, 2), (22543, 1)]) (.cons p2 (.cons p22543 .nil)) (by decide +kernel)
private theorem p538332811 : Nat.Prime 538332811 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (199, 1), (90173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 (.cons p90173 .nil))))) (by decide +kernel)
private theorem row5799 : Covered 5799 5800 :=
  one (certified_pair (j:=5799) (d:=9) p538332793 p538332811 (by decide +kernel))
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p20789 : Nat.Prime 20789 :=
  certified_prime (a:=2) (f:=[(2, 2), (5197, 1)]) (.cons p2 (.cons p5197 .nil)) (by decide +kernel)
private theorem p538518257 : Nat.Prime 538518257 :=
  certified_prime (a:=3) (f:=[(2, 4), (1619, 1), (20789, 1)]) (.cons p2 (.cons p1619 (.cons p20789 .nil))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p641093 : Nat.Prime 641093 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (1931, 1)]) (.cons p2 (.cons p83 (.cons p1931 .nil))) (by decide +kernel)
private theorem p1282187 : Nat.Prime 1282187 :=
  certified_prime (a:=2) (f:=[(2, 1), (641093, 1)]) (.cons p2 (.cons p641093 .nil)) (by decide +kernel)
private theorem p7693123 : Nat.Prime 7693123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1282187, 1)]) (.cons p2 (.cons p3 (.cons p1282187 .nil))) (by decide +kernel)
private theorem p538518611 : Nat.Prime 538518611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (7693123, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7693123 .nil)))) (by decide +kernel)
private theorem row5800 : Covered 5800 5801 :=
  one (certified_pair (j:=5800) (d:=177) p538518257 p538518611 (by decide +kernel))
private theorem p11717 : Nat.Prime 11717 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (101, 1)]) (.cons p2 (.cons p29 (.cons p101 .nil))) (by decide +kernel)
private theorem p164039 : Nat.Prime 164039 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11717, 1)]) (.cons p2 (.cons p7 (.cons p11717 .nil))) (by decide +kernel)
private theorem p538704077 : Nat.Prime 538704077 :=
  certified_prime (a:=2) (f:=[(2, 2), (821, 1), (164039, 1)]) (.cons p2 (.cons p821 (.cons p164039 .nil))) (by decide +kernel)
private theorem p4644001 : Nat.Prime 4644001 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 3), (5, 3), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p269352059 : Nat.Prime 269352059 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (4644001, 1)]) (.cons p2 (.cons p29 (.cons p4644001 .nil))) (by decide +kernel)
private theorem p538704119 : Nat.Prime 538704119 :=
  certified_prime (a:=7) (f:=[(2, 1), (269352059, 1)]) (.cons p2 (.cons p269352059 .nil)) (by decide +kernel)
private theorem row5801 : Covered 5801 5802 :=
  one (certified_pair (j:=5801) (d:=21) p538704077 p538704119 (by decide +kernel))
private theorem p538889359 : Nat.Prime 538889359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 3), (17, 1), (73, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p73 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p14969173 : Nat.Prime 14969173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (383, 1), (3257, 1)]) (.cons p2 (.cons p3 (.cons p383 (.cons p3257 .nil)))) (by decide +kernel)
private theorem p538890229 : Nat.Prime 538890229 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (14969173, 1)]) (.cons p2 (.cons p3 (.cons p14969173 .nil))) (by decide +kernel)
private theorem row5802 : Covered 5802 5803 :=
  one (certified_pair (j:=5802) (d:=435) p538889359 p538890229 (by decide +kernel))
private theorem p42487 : Nat.Prime 42487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (73, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p97 .nil)))) (by decide +kernel)
private theorem p539075057 : Nat.Prime 539075057 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (61, 1), (42487, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p42487 .nil)))) (by decide +kernel)
private theorem p17107 : Nat.Prime 17107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p2851 .nil))) (by decide +kernel)
private theorem p2668693 : Nat.Prime 2668693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (17107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17107 .nil)))) (by decide +kernel)
private theorem p539075987 : Nat.Prime 539075987 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (2668693, 1)]) (.cons p2 (.cons p101 (.cons p2668693 .nil))) (by decide +kernel)
private theorem row5803 : Covered 5803 5804 :=
  one (certified_pair (j:=5803) (d:=465) p539075057 p539075987 (by decide +kernel))
private theorem p11617 : Nat.Prime 11617 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p539261141 : Nat.Prime 539261141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (211, 1), (11617, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p211 (.cons p11617 .nil))))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p381373 : Nat.Prime 381373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p521 .nil)))) (by decide +kernel)
private theorem p539261423 : Nat.Prime 539261423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (101, 1), (381373, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p381373 .nil)))) (by decide +kernel)
private theorem row5804 : Covered 5804 5805 :=
  one (certified_pair (j:=5804) (d:=141) p539261141 p539261423 (by decide +kernel))
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p539446801 : Nat.Prime 539446801 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (89, 1), (5051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p5051 .nil))))) (by decide +kernel)
private theorem p20249 : Nat.Prime 20249 :=
  certified_prime (a:=3) (f:=[(2, 3), (2531, 1)]) (.cons p2 (.cons p2531 .nil)) (by decide +kernel)
private theorem p40499 : Nat.Prime 40499 :=
  certified_prime (a:=2) (f:=[(2, 1), (20249, 1)]) (.cons p2 (.cons p20249 .nil)) (by decide +kernel)
private theorem p809981 : Nat.Prime 809981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (40499, 1)]) (.cons p2 (.cons p5 (.cons p40499 .nil))) (by decide +kernel)
private theorem p539447347 : Nat.Prime 539447347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (809981, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p809981 .nil)))) (by decide +kernel)
private theorem row5805 : Covered 5805 5806 :=
  one (certified_pair (j:=5805) (d:=273) p539446801 p539447347 (by decide +kernel))
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p8863 : Nat.Prime 8863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p539632619 : Nat.Prime 539632619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4349, 1), (8863, 1)]) (.cons p2 (.cons p7 (.cons p4349 (.cons p8863 .nil)))) (by decide +kernel)
private theorem p172517 : Nat.Prime 172517 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (43, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p59 .nil)))) (by decide +kernel)
private theorem p539633177 : Nat.Prime 539633177 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (23, 1), (172517, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p172517 .nil)))) (by decide +kernel)
private theorem row5806 : Covered 5806 5807 :=
  one (certified_pair (j:=5806) (d:=279) p539632619 p539633177 (by decide +kernel))
private theorem p2841151 : Nat.Prime 2841151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p31 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p539818691 : Nat.Prime 539818691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (2841151, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2841151 .nil)))) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p539818817 : Nat.Prime 539818817 :=
  certified_prime (a:=5) (f:=[(2, 6), (17, 1), (167, 1), (2971, 1)]) (.cons p2 (.cons p17 (.cons p167 (.cons p2971 .nil)))) (by decide +kernel)
private theorem row5807 : Covered 5807 5808 :=
  one (certified_pair (j:=5807) (d:=63) p539818691 p539818817 (by decide +kernel))
private theorem p205951 : Nat.Prime 205951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (1373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1373 .nil)))) (by decide +kernel)
private theorem p540003523 : Nat.Prime 540003523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (23, 1), (205951, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p205951 .nil))))) (by decide +kernel)
private theorem p540005761 : Nat.Prime 540005761 :=
  certified_prime (a:=61) (f:=[(2, 7), (3, 2), (5, 1), (7, 1), (59, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p227 .nil)))))) (by decide +kernel)
private theorem row5808 : Covered 5808 5809 :=
  one (certified_pair (j:=5808) (d:=1119) p540003523 p540005761 (by decide +kernel))
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p15263 : Nat.Prime 15263 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (587, 1)]) (.cons p2 (.cons p13 (.cons p587 .nil))) (by decide +kernel)
private theorem p488417 : Nat.Prime 488417 :=
  certified_prime (a:=3) (f:=[(2, 5), (15263, 1)]) (.cons p2 (.cons p15263 .nil)) (by decide +kernel)
private theorem p540189203 : Nat.Prime 540189203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (79, 1), (488417, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p488417 .nil)))) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p6752399 : Nat.Prime 6752399 :=
  certified_prime (a:=11) (f:=[(2, 1), (677, 1), (4987, 1)]) (.cons p2 (.cons p677 (.cons p4987 .nil))) (by decide +kernel)
private theorem p540191921 : Nat.Prime 540191921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (6752399, 1)]) (.cons p2 (.cons p5 (.cons p6752399 .nil))) (by decide +kernel)
private theorem row5809 : Covered 5809 5810 :=
  one (certified_pair (j:=5809) (d:=1359) p540189203 p540191921 (by decide +kernel))
private theorem p29921 : Nat.Prime 29921 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p179527 : Nat.Prime 179527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29921, 1)]) (.cons p2 (.cons p3 (.cons p29921 .nil))) (by decide +kernel)
private theorem p540376271 : Nat.Prime 540376271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (43, 1), (179527, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p179527 .nil))))) (by decide +kernel)
private theorem p1986679 : Nat.Prime 1986679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (37, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p157 .nil))))) (by decide +kernel)
private theorem p7946717 : Nat.Prime 7946717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1986679, 1)]) (.cons p2 (.cons p1986679 .nil)) (by decide +kernel)
private theorem p540376757 : Nat.Prime 540376757 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (7946717, 1)]) (.cons p2 (.cons p17 (.cons p7946717 .nil))) (by decide +kernel)
private theorem row5810 : Covered 5810 5811 :=
  one (certified_pair (j:=5810) (d:=243) p540376271 p540376757 (by decide +kernel))
private theorem p540562249 : Nat.Prime 540562249 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 6), (59, 1), (1571, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1571 .nil)))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p874697 : Nat.Prime 874697 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (3527, 1)]) (.cons p2 (.cons p31 (.cons p3527 .nil))) (by decide +kernel)
private theorem p540562747 : Nat.Prime 540562747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1), (874697, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p874697 .nil)))) (by decide +kernel)
private theorem row5811 : Covered 5811 5812 :=
  one (certified_pair (j:=5811) (d:=249) p540562249 p540562747 (by decide +kernel))
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p1108091 : Nat.Prime 1108091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (3821, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p3821 .nil)))) (by decide +kernel)
private theorem p540748409 : Nat.Prime 540748409 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (1108091, 1)]) (.cons p2 (.cons p61 (.cons p1108091 .nil))) (by decide +kernel)
private theorem p13367 : Nat.Prime 13367 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (163, 1)]) (.cons p2 (.cons p41 (.cons p163 .nil))) (by decide +kernel)
private theorem p540748619 : Nat.Prime 540748619 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (179, 1), (13367, 1)]) (.cons p2 (.cons p113 (.cons p179 (.cons p13367 .nil)))) (by decide +kernel)
private theorem row5812 : Covered 5812 5813 :=
  one (certified_pair (j:=5812) (d:=105) p540748409 p540748619 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p12941 : Nat.Prime 12941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p647 .nil))) (by decide +kernel)
private theorem p1423511 : Nat.Prime 1423511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (12941, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p12941 .nil)))) (by decide +kernel)
private theorem p540934181 : Nat.Prime 540934181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (1423511, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1423511 .nil)))) (by decide +kernel)
private theorem p540934943 : Nat.Prime 540934943 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (733, 1), (5197, 1)]) (.cons p2 (.cons p71 (.cons p733 (.cons p5197 .nil)))) (by decide +kernel)
private theorem row5813 : Covered 5813 5814 :=
  one (certified_pair (j:=5813) (d:=381) p540934181 p540934943 (by decide +kernel))
private theorem p3468721 : Nat.Prime 3468721 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (97, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p149 .nil))))) (by decide +kernel)
private theorem p541120477 : Nat.Prime 541120477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (3468721, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3468721 .nil)))) (by decide +kernel)
private theorem p28201 : Nat.Prime 28201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p30062267 : Nat.Prime 30062267 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (41, 1), (28201, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p28201 .nil)))) (by decide +kernel)
private theorem p541120807 : Nat.Prime 541120807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (30062267, 1)]) (.cons p2 (.cons p3 (.cons p30062267 .nil))) (by decide +kernel)
private theorem row5814 : Covered 5814 5815 :=
  one (certified_pair (j:=5814) (d:=165) p541120477 p541120807 (by decide +kernel))
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p25423 : Nat.Prime 25423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p223 .nil)))) (by decide +kernel)
private theorem p541306517 : Nat.Prime 541306517 :=
  certified_prime (a:=2) (f:=[(2, 2), (5323, 1), (25423, 1)]) (.cons p2 (.cons p5323 (.cons p25423 .nil))) (by decide +kernel)
private theorem p164531 : Nat.Prime 164531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (16453, 1)]) (.cons p2 (.cons p5 (.cons p16453 .nil))) (by decide +kernel)
private theorem p541306991 : Nat.Prime 541306991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (47, 1), (164531, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p164531 .nil))))) (by decide +kernel)
private theorem row5815 : Covered 5815 5816 :=
  one (certified_pair (j:=5815) (d:=237) p541306517 p541306991 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p67686599 : Nat.Prime 67686599 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (1741, 1), (2777, 1)]) (.cons p2 (.cons p7 (.cons p1741 (.cons p2777 .nil)))) (by decide +kernel)
private theorem p541492793 : Nat.Prime 541492793 :=
  certified_prime (a:=3) (f:=[(2, 3), (67686599, 1)]) (.cons p2 (.cons p67686599 .nil)) (by decide +kernel)
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p541493003 : Nat.Prime 541493003 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (37, 1), (71, 1), (4481, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p71 (.cons p4481 .nil))))) (by decide +kernel)
private theorem row5816 : Covered 5816 5817 :=
  one (certified_pair (j:=5816) (d:=105) p541492793 p541493003 (by decide +kernel))
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p22569947 : Nat.Prime 22569947 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (29, 1), (2417, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p29 (.cons p2417 .nil))))) (by decide +kernel)
private theorem p541678729 : Nat.Prime 541678729 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (22569947, 1)]) (.cons p2 (.cons p3 (.cons p22569947 .nil))) (by decide +kernel)
private theorem p541679419 : Nat.Prime 541679419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (47, 1), (73, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p73 (.cons p179 .nil)))))) (by decide +kernel)
private theorem row5817 : Covered 5817 5818 :=
  one (certified_pair (j:=5817) (d:=345) p541678729 p541679419 (by decide +kernel))
private theorem p2257771 : Nat.Prime 2257771 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (19, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p233 .nil)))))) (by decide +kernel)
private theorem p13546627 : Nat.Prime 13546627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2257771, 1)]) (.cons p2 (.cons p3 (.cons p2257771 .nil))) (by decide +kernel)
private theorem p541865081 : Nat.Prime 541865081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13546627, 1)]) (.cons p2 (.cons p5 (.cons p13546627 .nil))) (by decide +kernel)
private theorem p1054213 : Nat.Prime 1054213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p541865483 : Nat.Prime 541865483 :=
  certified_prime (a:=2) (f:=[(2, 1), (257, 1), (1054213, 1)]) (.cons p2 (.cons p257 (.cons p1054213 .nil))) (by decide +kernel)
private theorem row5818 : Covered 5818 5819 :=
  one (certified_pair (j:=5818) (d:=201) p541865081 p541865483 (by decide +kernel))
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p35591 : Nat.Prime 35591 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (3559, 1)]) (.cons p2 (.cons p5 (.cons p3559 .nil))) (by decide +kernel)
private theorem p542050931 : Nat.Prime 542050931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1523, 1), (35591, 1)]) (.cons p2 (.cons p5 (.cons p1523 (.cons p35591 .nil)))) (by decide +kernel)
private theorem p22303 : Nat.Prime 22303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p542052113 : Nat.Prime 542052113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (31, 1), (22303, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p22303 .nil)))) (by decide +kernel)
private theorem row5819 : Covered 5819 5820 :=
  one (certified_pair (j:=5819) (d:=591) p542050931 p542052113 (by decide +kernel))
private theorem p240353 : Nat.Prime 240353 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p37 .nil)))) (by decide +kernel)
private theorem p480707 : Nat.Prime 480707 :=
  certified_prime (a:=2) (f:=[(2, 1), (240353, 1)]) (.cons p2 (.cons p240353 .nil)) (by decide +kernel)
private theorem p542237497 : Nat.Prime 542237497 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (47, 1), (480707, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p480707 .nil)))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p18074603 : Nat.Prime 18074603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (47, 1), (2113, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p47 (.cons p2113 .nil))))) (by decide +kernel)
private theorem p542238091 : Nat.Prime 542238091 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (18074603, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18074603 .nil)))) (by decide +kernel)
private theorem row5820 : Covered 5820 5821 :=
  one (certified_pair (j:=5820) (d:=297) p542237497 p542238091 (by decide +kernel))
private theorem p237073 : Nat.Prime 237073 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (11, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p449 .nil)))) (by decide +kernel)
private theorem p948293 : Nat.Prime 948293 :=
  certified_prime (a:=2) (f:=[(2, 2), (237073, 1)]) (.cons p2 (.cons p237073 .nil)) (by decide +kernel)
private theorem p542423597 : Nat.Prime 542423597 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (948293, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p948293 .nil)))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p77689 : Nat.Prime 77689 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (13, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p542424599 : Nat.Prime 542424599 :=
  certified_prime (a:=13) (f:=[(2, 1), (3491, 1), (77689, 1)]) (.cons p2 (.cons p3491 (.cons p77689 .nil))) (by decide +kernel)
private theorem row5821 : Covered 5821 5822 :=
  one (certified_pair (j:=5821) (d:=501) p542423597 p542424599 (by decide +kernel))
private theorem p35317 : Nat.Prime 35317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p542610389 : Nat.Prime 542610389 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (167, 1), (35317, 1)]) (.cons p2 (.cons p23 (.cons p167 (.cons p35317 .nil)))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p271305239 : Nat.Prime 271305239 :=
  certified_prime (a:=14) (f:=[(2, 1), (37, 1), (1063, 1), (3449, 1)]) (.cons p2 (.cons p37 (.cons p1063 (.cons p3449 .nil)))) (by decide +kernel)
private theorem p542610479 : Nat.Prime 542610479 :=
  certified_prime (a:=11) (f:=[(2, 1), (271305239, 1)]) (.cons p2 (.cons p271305239 .nil)) (by decide +kernel)
private theorem row5822 : Covered 5822 5823 :=
  one (certified_pair (j:=5822) (d:=45) p542610389 p542610479 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p393331 : Nat.Prime 393331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1873 .nil))))) (by decide +kernel)
private theorem p542796781 : Nat.Prime 542796781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (393331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p393331 .nil))))) (by decide +kernel)
private theorem p10051793 : Nat.Prime 10051793 :=
  certified_prime (a:=3) (f:=[(2, 4), (647, 1), (971, 1)]) (.cons p2 (.cons p647 (.cons p971 .nil))) (by decide +kernel)
private theorem p542796823 : Nat.Prime 542796823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (10051793, 1)]) (.cons p2 (.cons p3 (.cons p10051793 .nil))) (by decide +kernel)
private theorem row5823 : Covered 5823 5824 :=
  one (certified_pair (j:=5823) (d:=21) p542796781 p542796823 (by decide +kernel))
private theorem p164341 : Nat.Prime 164341 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p83 .nil))))) (by decide +kernel)
private theorem p19392239 : Nat.Prime 19392239 :=
  certified_prime (a:=11) (f:=[(2, 1), (59, 1), (164341, 1)]) (.cons p2 (.cons p59 (.cons p164341 .nil))) (by decide +kernel)
private theorem p38784479 : Nat.Prime 38784479 :=
  certified_prime (a:=13) (f:=[(2, 1), (19392239, 1)]) (.cons p2 (.cons p19392239 .nil)) (by decide +kernel)
private theorem p542982707 : Nat.Prime 542982707 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (38784479, 1)]) (.cons p2 (.cons p7 (.cons p38784479 .nil))) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p88607 : Nat.Prime 88607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (6329, 1)]) (.cons p2 (.cons p7 (.cons p6329 .nil))) (by decide +kernel)
private theorem p542983697 : Nat.Prime 542983697 :=
  certified_prime (a:=3) (f:=[(2, 4), (383, 1), (88607, 1)]) (.cons p2 (.cons p383 (.cons p88607 .nil))) (by decide +kernel)
private theorem row5824 : Covered 5824 5825 :=
  one (certified_pair (j:=5824) (d:=495) p542982707 p542983697 (by decide +kernel))
private theorem p11808031 : Nat.Prime 11808031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 2), (17, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p543169427 : Nat.Prime 543169427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (11808031, 1)]) (.cons p2 (.cons p23 (.cons p11808031 .nil))) (by decide +kernel)
private theorem p295201 : Nat.Prime 295201 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 2), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p543169841 : Nat.Prime 543169841 :=
  certified_prime (a:=15) (f:=[(2, 4), (5, 1), (23, 1), (295201, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p295201 .nil)))) (by decide +kernel)
private theorem row5825 : Covered 5825 5826 :=
  one (certified_pair (j:=5825) (d:=207) p543169427 p543169841 (by decide +kernel))
private theorem p156677 : Nat.Prime 156677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p131 .nil)))) (by decide +kernel)
private theorem p90559307 : Nat.Prime 90559307 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (156677, 1)]) (.cons p2 (.cons p17 (.cons p156677 .nil))) (by decide +kernel)
private theorem p543355843 : Nat.Prime 543355843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (90559307, 1)]) (.cons p2 (.cons p3 (.cons p90559307 .nil))) (by decide +kernel)
private theorem p12251 : Nat.Prime 12251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p543356353 : Nat.Prime 543356353 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (7, 1), (11, 1), (12251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p12251 .nil))))) (by decide +kernel)
private theorem row5826 : Covered 5826 5827 :=
  one (certified_pair (j:=5826) (d:=255) p543355843 p543356353 (by decide +kernel))
private theorem p659639 : Nat.Prime 659639 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 2), (53, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p127 .nil)))) (by decide +kernel)
private theorem p543542537 : Nat.Prime 543542537 :=
  certified_prime (a:=3) (f:=[(2, 3), (103, 1), (659639, 1)]) (.cons p2 (.cons p103 (.cons p659639 .nil))) (by decide +kernel)
private theorem p53551 : Nat.Prime 53551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p543542651 : Nat.Prime 543542651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (29, 1), (53551, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p53551 .nil))))) (by decide +kernel)
private theorem row5827 : Covered 5827 5828 :=
  one (certified_pair (j:=5827) (d:=57) p543542537 p543542651 (by decide +kernel))
private theorem p8769821 : Nat.Prime 8769821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (277, 1), (1583, 1)]) (.cons p2 (.cons p5 (.cons p277 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p543728903 : Nat.Prime 543728903 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (8769821, 1)]) (.cons p2 (.cons p31 (.cons p8769821 .nil))) (by decide +kernel)
private theorem p543729341 : Nat.Prime 543729341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (443, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p443 (.cons p797 .nil)))))) (by decide +kernel)
private theorem row5828 : Covered 5828 5829 :=
  one (certified_pair (j:=5828) (d:=219) p543728903 p543729341 (by decide +kernel))
private theorem p888751 : Nat.Prime 888751 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 4), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p543915613 : Nat.Prime 543915613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (888751, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p888751 .nil)))) (by decide +kernel)
private theorem p543915751 : Nat.Prime 543915751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (313, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p313 (.cons p331 .nil)))))) (by decide +kernel)
private theorem row5829 : Covered 5829 5830 :=
  one (certified_pair (j:=5829) (d:=69) p543915613 p543915751 (by decide +kernel))
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p54410227 : Nat.Prime 54410227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (23, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p2333 .nil))))) (by decide +kernel)
private theorem p544102271 : Nat.Prime 544102271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (54410227, 1)]) (.cons p2 (.cons p5 (.cons p54410227 .nil))) (by decide +kernel)
private theorem p544102277 : Nat.Prime 544102277 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 2), (109, 2)]) (.cons p2 (.cons p107 (.cons p109 .nil))) (by decide +kernel)
private theorem row5830 : Covered 5830 5831 :=
  one (certified_pair (j:=5830) (d:=3) p544102271 p544102277 (by decide +kernel))
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p544288403 : Nat.Prime 544288403 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (607, 1), (3371, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p607 (.cons p3371 .nil))))) (by decide +kernel)
private theorem p5669681 : Nat.Prime 5669681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (131, 1), (541, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p541 .nil)))) (by decide +kernel)
private theorem p34018087 : Nat.Prime 34018087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (5669681, 1)]) (.cons p2 (.cons p3 (.cons p5669681 .nil))) (by decide +kernel)
private theorem p544289393 : Nat.Prime 544289393 :=
  certified_prime (a:=3) (f:=[(2, 4), (34018087, 1)]) (.cons p2 (.cons p34018087 .nil)) (by decide +kernel)
private theorem row5831 : Covered 5831 5832 :=
  one (certified_pair (j:=5831) (d:=495) p544288403 p544289393 (by decide +kernel))
private theorem p1019617 : Nat.Prime 1019617 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (13, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p43 .nil))))) (by decide +kernel)
private theorem p544475479 : Nat.Prime 544475479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (1019617, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1019617 .nil)))) (by decide +kernel)
private theorem p265339 : Nat.Prime 265339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (14741, 1)]) (.cons p2 (.cons p3 (.cons p14741 .nil))) (by decide +kernel)
private theorem p544475629 : Nat.Prime 544475629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (19, 1), (265339, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p265339 .nil)))) (by decide +kernel)
private theorem row5832 : Covered 5832 5833 :=
  one (certified_pair (j:=5832) (d:=75) p544475479 p544475629 (by decide +kernel))
private theorem p27233111 : Nat.Prime 27233111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (37, 1), (89, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p89 (.cons p827 .nil))))) (by decide +kernel)
private theorem p544662221 : Nat.Prime 544662221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (27233111, 1)]) (.cons p2 (.cons p5 (.cons p27233111 .nil))) (by decide +kernel)
private theorem p12377 : Nat.Prime 12377 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p22003 : Nat.Prime 22003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p193 .nil)))) (by decide +kernel)
private theorem p544662263 : Nat.Prime 544662263 :=
  certified_prime (a:=5) (f:=[(2, 1), (12377, 1), (22003, 1)]) (.cons p2 (.cons p12377 (.cons p22003 .nil))) (by decide +kernel)
private theorem row5833 : Covered 5833 5834 :=
  one (certified_pair (j:=5833) (d:=21) p544662221 p544662263 (by decide +kernel))
private theorem p30637 : Nat.Prime 30637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p136212103 : Nat.Prime 136212103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1), (30637, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p30637 .nil))))) (by decide +kernel)
private theorem p544848413 : Nat.Prime 544848413 :=
  certified_prime (a:=2) (f:=[(2, 2), (136212103, 1)]) (.cons p2 (.cons p136212103 .nil)) (by decide +kernel)
private theorem p14057 : Nat.Prime 14057 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (251, 1)]) (.cons p2 (.cons p7 (.cons p251 .nil))) (by decide +kernel)
private theorem p2867629 : Nat.Prime 2867629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (14057, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p14057 .nil)))) (by decide +kernel)
private theorem p544849511 : Nat.Prime 544849511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (2867629, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2867629 .nil)))) (by decide +kernel)
private theorem row5834 : Covered 5834 5835 :=
  one (certified_pair (j:=5834) (d:=549) p544848413 p544849511 (by decide +kernel))
private theorem p117973 : Nat.Prime 117973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (29, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p113 .nil)))) (by decide +kernel)
private theorem p8258111 : Nat.Prime 8258111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (117973, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p117973 .nil)))) (by decide +kernel)
private theorem p545035327 : Nat.Prime 545035327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (8258111, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8258111 .nil)))) (by decide +kernel)
private theorem p545036101 : Nat.Prime 545036101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (53, 1), (59, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 (.cons p59 (.cons p83 .nil))))))) (by decide +kernel)
private theorem row5835 : Covered 5835 5836 :=
  one (certified_pair (j:=5835) (d:=387) p545035327 p545036101 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11689 : Nat.Prime 11689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p487 .nil))) (by decide +kernel)
private theorem p11852647 : Nat.Prime 11852647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (11689, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p11689 .nil)))) (by decide +kernel)
private theorem p545221763 : Nat.Prime 545221763 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (11852647, 1)]) (.cons p2 (.cons p23 (.cons p11852647 .nil))) (by decide +kernel)
private theorem p78157 : Nat.Prime 78157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p545223233 : Nat.Prime 545223233 :=
  certified_prime (a:=3) (f:=[(2, 6), (109, 1), (78157, 1)]) (.cons p2 (.cons p109 (.cons p78157 .nil))) (by decide +kernel)
private theorem row5836 : Covered 5836 5837 :=
  one (certified_pair (j:=5836) (d:=735) p545221763 p545223233 (by decide +kernel))
private theorem p27827 : Nat.Prime 27827 :=
  certified_prime (a:=2) (f:=[(2, 1), (13913, 1)]) (.cons p2 (.cons p13913 .nil)) (by decide +kernel)
private theorem p5565401 : Nat.Prime 5565401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (27827, 1)]) (.cons p2 (.cons p5 (.cons p27827 .nil))) (by decide +kernel)
private theorem p545409299 : Nat.Prime 545409299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (5565401, 1)]) (.cons p2 (.cons p7 (.cons p5565401 .nil))) (by decide +kernel)
private theorem p5839 : Nat.Prime 5839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p34088083 : Nat.Prime 34088083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (139, 1), (5839, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 (.cons p5839 .nil))))) (by decide +kernel)
private theorem p545409329 : Nat.Prime 545409329 :=
  certified_prime (a:=3) (f:=[(2, 4), (34088083, 1)]) (.cons p2 (.cons p34088083 .nil)) (by decide +kernel)
private theorem row5837 : Covered 5837 5838 :=
  one (certified_pair (j:=5837) (d:=15) p545409299 p545409329 (by decide +kernel))
private theorem p74413 : Nat.Prime 74413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p90932687 : Nat.Prime 90932687 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1), (74413, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p74413 .nil)))) (by decide +kernel)
private theorem p545596123 : Nat.Prime 545596123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (90932687, 1)]) (.cons p2 (.cons p3 (.cons p90932687 .nil))) (by decide +kernel)
private theorem p545596201 : Nat.Prime 545596201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (61, 1), (4969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p4969 .nil))))) (by decide +kernel)
private theorem row5838 : Covered 5838 5839 :=
  one (certified_pair (j:=5838) (d:=39) p545596123 p545596201 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p272891513 : Nat.Prime 272891513 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (881, 1), (1249, 1)]) (.cons p2 (.cons p31 (.cons p881 (.cons p1249 .nil)))) (by decide +kernel)
private theorem p545783027 : Nat.Prime 545783027 :=
  certified_prime (a:=2) (f:=[(2, 1), (272891513, 1)]) (.cons p2 (.cons p272891513 .nil)) (by decide +kernel)
private theorem p545783057 : Nat.Prime 545783057 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (19, 1), (109, 1), (181, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p109 (.cons p181 .nil)))))) (by decide +kernel)
private theorem row5839 : Covered 5839 5840 :=
  one (certified_pair (j:=5839) (d:=15) p545783027 p545783057 (by decide +kernel))
private theorem p180307 : Nat.Prime 180307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p545969597 : Nat.Prime 545969597 :=
  certified_prime (a:=2) (f:=[(2, 2), (757, 1), (180307, 1)]) (.cons p2 (.cons p757 (.cons p180307 .nil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p10709 : Nat.Prime 10709 :=
  certified_prime (a:=2) (f:=[(2, 2), (2677, 1)]) (.cons p2 (.cons p2677 .nil)) (by decide +kernel)
private theorem p21419 : Nat.Prime 21419 :=
  certified_prime (a:=2) (f:=[(2, 1), (10709, 1)]) (.cons p2 (.cons p10709 .nil)) (by decide +kernel)
private theorem p545970311 : Nat.Prime 545970311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (2549, 1), (21419, 1)]) (.cons p2 (.cons p5 (.cons p2549 (.cons p21419 .nil)))) (by decide +kernel)
private theorem row5840 : Covered 5840 5841 :=
  one (certified_pair (j:=5840) (d:=357) p545969597 p545970311 (by decide +kernel))
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p546156553 : Nat.Prime 546156553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (227, 1), (5897, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p227 (.cons p5897 .nil))))) (by decide +kernel)
private theorem p546157243 : Nat.Prime 546157243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (19, 1), (191, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p191 (.cons p929 .nil))))) (by decide +kernel)
private theorem row5841 : Covered 5841 5842 :=
  one (certified_pair (j:=5841) (d:=345) p546156553 p546157243 (by decide +kernel))
private theorem p24809 : Nat.Prime 24809 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p546343799 : Nat.Prime 546343799 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 2), (13, 1), (24809, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p24809 .nil))))) (by decide +kernel)
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p982633 : Nat.Prime 982633 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (5849, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5849 .nil)))) (by decide +kernel)
private theorem p546343949 : Nat.Prime 546343949 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (982633, 1)]) (.cons p2 (.cons p139 (.cons p982633 .nil))) (by decide +kernel)
private theorem row5842 : Covered 5842 5843 :=
  one (certified_pair (j:=5842) (d:=75) p546343799 p546343949 (by decide +kernel))
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p92413 : Nat.Prime 92413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p151 .nil)))) (by decide +kernel)
private theorem p546530483 : Nat.Prime 546530483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2957, 1), (92413, 1)]) (.cons p2 (.cons p2957 (.cons p92413 .nil))) (by decide +kernel)
private theorem p60457 : Nat.Prime 60457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p229 .nil)))) (by decide +kernel)
private theorem p546531281 : Nat.Prime 546531281 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (113, 1), (60457, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p60457 .nil)))) (by decide +kernel)
private theorem row5843 : Covered 5843 5844 :=
  one (certified_pair (j:=5843) (d:=399) p546530483 p546531281 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p546717211 : Nat.Prime 546717211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 1), (89, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p89 (.cons p829 .nil))))))) (by decide +kernel)
private theorem p52009 : Nat.Prime 52009 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (11, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p197 .nil)))) (by decide +kernel)
private theorem p22779943 : Nat.Prime 22779943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (52009, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p52009 .nil)))) (by decide +kernel)
private theorem p546718633 : Nat.Prime 546718633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (22779943, 1)]) (.cons p2 (.cons p3 (.cons p22779943 .nil))) (by decide +kernel)
private theorem row5844 : Covered 5844 5845 :=
  one (certified_pair (j:=5844) (d:=711) p546717211 p546718633 (by decide +kernel))
private theorem p20129 : Nat.Prime 20129 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p546904931 : Nat.Prime 546904931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (19, 1), (20129, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p19 (.cons p20129 .nil)))))) (by decide +kernel)
private theorem p73351 : Nat.Prime 73351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p546905057 : Nat.Prime 546905057 :=
  certified_prime (a:=3) (f:=[(2, 5), (233, 1), (73351, 1)]) (.cons p2 (.cons p233 (.cons p73351 .nil))) (by decide +kernel)
private theorem row5845 : Covered 5845 5846 :=
  one (certified_pair (j:=5845) (d:=63) p546904931 p546905057 (by decide +kernel))
private theorem p253049 : Nat.Prime 253049 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (673, 1)]) (.cons p2 (.cons p47 (.cons p673 .nil))) (by decide +kernel)
private theorem p547091939 : Nat.Prime 547091939 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (47, 1), (253049, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p253049 .nil)))) (by decide +kernel)
private theorem p192097 : Nat.Prime 192097 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p547092257 : Nat.Prime 547092257 :=
  certified_prime (a:=3) (f:=[(2, 5), (89, 1), (192097, 1)]) (.cons p2 (.cons p89 (.cons p192097 .nil))) (by decide +kernel)
private theorem row5846 : Covered 5846 5847 :=
  one (certified_pair (j:=5846) (d:=159) p547091939 p547092257 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p960139 : Nat.Prime 960139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (41, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1301 .nil)))) (by decide +kernel)
private theorem p547279231 : Nat.Prime 547279231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (960139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p960139 .nil))))) (by decide +kernel)
private theorem p547279237 : Nat.Prime 547279237 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 2), (557, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p557 .nil)))) (by decide +kernel)
private theorem row5847 : Covered 5847 5848 :=
  one (certified_pair (j:=5847) (d:=3) p547279231 p547279237 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p16607 : Nat.Prime 16607 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (23, 1)]) (.cons p2 (.cons p19 (.cons p23 .nil))) (by decide +kernel)
private theorem p547466363 : Nat.Prime 547466363 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (311, 1), (16607, 1)]) (.cons p2 (.cons p53 (.cons p311 (.cons p16607 .nil)))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p16691 : Nat.Prime 16691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1669, 1)]) (.cons p2 (.cons p5 (.cons p1669 .nil))) (by decide +kernel)
private theorem p333821 : Nat.Prime 333821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (16691, 1)]) (.cons p2 (.cons p5 (.cons p16691 .nil))) (by decide +kernel)
private theorem p547466441 : Nat.Prime 547466441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (333821, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p333821 .nil)))) (by decide +kernel)
private theorem row5848 : Covered 5848 5849 :=
  one (certified_pair (j:=5848) (d:=39) p547466363 p547466441 (by decide +kernel))
private theorem p12953 : Nat.Prime 12953 :=
  certified_prime (a:=3) (f:=[(2, 3), (1619, 1)]) (.cons p2 (.cons p1619 .nil)) (by decide +kernel)
private theorem p3911807 : Nat.Prime 3911807 :=
  certified_prime (a:=5) (f:=[(2, 1), (151, 1), (12953, 1)]) (.cons p2 (.cons p151 (.cons p12953 .nil))) (by decide +kernel)
private theorem p547652981 : Nat.Prime 547652981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (3911807, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3911807 .nil)))) (by decide +kernel)
private theorem p874847 : Nat.Prime 874847 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (79, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p113 .nil)))) (by decide +kernel)
private theorem p547654223 : Nat.Prime 547654223 :=
  certified_prime (a:=5) (f:=[(2, 1), (313, 1), (874847, 1)]) (.cons p2 (.cons p313 (.cons p874847 .nil))) (by decide +kernel)
private theorem row5849 : Covered 5849 5850 :=
  one (certified_pair (j:=5849) (d:=621) p547652981 p547654223 (by decide +kernel))
private theorem p18261343 : Nat.Prime 18261343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (71, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 (.cons p433 .nil))))) (by decide +kernel)
private theorem p547840291 : Nat.Prime 547840291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (18261343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18261343 .nil)))) (by decide +kernel)
private theorem p547841377 : Nat.Prime 547841377 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (1249, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p1249 (.cons p1523 .nil)))) (by decide +kernel)
private theorem row5850 : Covered 5850 5851 :=
  one (certified_pair (j:=5850) (d:=543) p547840291 p547841377 (by decide +kernel))
private theorem p85469 : Nat.Prime 85469 :=
  certified_prime (a:=3) (f:=[(2, 2), (23, 1), (929, 1)]) (.cons p2 (.cons p23 (.cons p929 .nil))) (by decide +kernel)
private theorem p39144803 : Nat.Prime 39144803 :=
  certified_prime (a:=2) (f:=[(2, 1), (229, 1), (85469, 1)]) (.cons p2 (.cons p229 (.cons p85469 .nil))) (by decide +kernel)
private theorem p548027243 : Nat.Prime 548027243 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (39144803, 1)]) (.cons p2 (.cons p7 (.cons p39144803 .nil))) (by decide +kernel)
private theorem p52453 : Nat.Prime 52453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p68503619 : Nat.Prime 68503619 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1), (52453, 1)]) (.cons p2 (.cons p653 (.cons p52453 .nil))) (by decide +kernel)
private theorem p548028953 : Nat.Prime 548028953 :=
  certified_prime (a:=3) (f:=[(2, 3), (68503619, 1)]) (.cons p2 (.cons p68503619 .nil)) (by decide +kernel)
private theorem row5851 : Covered 5851 5852 :=
  one (certified_pair (j:=5851) (d:=855) p548027243 p548028953 (by decide +kernel))
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p548214671 : Nat.Prime 548214671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (73, 1), (503, 1), (1493, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p503 (.cons p1493 .nil))))) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p548216117 : Nat.Prime 548216117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (29, 1), (43, 1), (2243, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p43 (.cons p2243 .nil))))) (by decide +kernel)
private theorem row5852 : Covered 5852 5853 :=
  one (certified_pair (j:=5852) (d:=723) p548214671 p548216117 (by decide +kernel))
private theorem p106033 : Nat.Prime 106033 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (47, 2)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p91400447 : Nat.Prime 91400447 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1), (106033, 1)]) (.cons p2 (.cons p431 (.cons p106033 .nil))) (by decide +kernel)
private theorem p548402683 : Nat.Prime 548402683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (91400447, 1)]) (.cons p2 (.cons p3 (.cons p91400447 .nil))) (by decide +kernel)
private theorem p52529 : Nat.Prime 52529 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p548402761 : Nat.Prime 548402761 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (29, 1), (52529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p52529 .nil))))) (by decide +kernel)
private theorem row5853 : Covered 5853 5854 :=
  one (certified_pair (j:=5853) (d:=39) p548402683 p548402761 (by decide +kernel))
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p548589941 : Nat.Prime 548589941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2341, 1), (11717, 1)]) (.cons p2 (.cons p5 (.cons p2341 (.cons p11717 .nil)))) (by decide +kernel)
private theorem p347209 : Nat.Prime 347209 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (17, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p274295111 : Nat.Prime 274295111 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (79, 1), (347209, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p347209 .nil)))) (by decide +kernel)
private theorem p548590223 : Nat.Prime 548590223 :=
  certified_prime (a:=5) (f:=[(2, 1), (274295111, 1)]) (.cons p2 (.cons p274295111 .nil)) (by decide +kernel)
private theorem row5854 : Covered 5854 5855 :=
  one (certified_pair (j:=5854) (d:=141) p548589941 p548590223 (by decide +kernel))
private theorem p7907 : Nat.Prime 7907 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p59 (.cons p67 .nil))) (by decide +kernel)
private theorem p17351 : Nat.Prime 17351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (347, 1)]) (.cons p2 (.cons p5 (.cons p347 .nil))) (by decide +kernel)
private theorem p548777429 : Nat.Prime 548777429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7907, 1), (17351, 1)]) (.cons p2 (.cons p7907 (.cons p17351 .nil))) (by decide +kernel)
private theorem p6763 : Nat.Prime 6763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p852139 : Nat.Prime 852139 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (7, 1), (6763, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6763 .nil)))) (by decide +kernel)
private theorem p274388759 : Nat.Prime 274388759 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (852139, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p852139 .nil)))) (by decide +kernel)
private theorem p548777519 : Nat.Prime 548777519 :=
  certified_prime (a:=11) (f:=[(2, 1), (274388759, 1)]) (.cons p2 (.cons p274388759 .nil)) (by decide +kernel)
private theorem row5855 : Covered 5855 5856 :=
  one (certified_pair (j:=5855) (d:=45) p548777429 p548777519 (by decide +kernel))
private theorem p7559 : Nat.Prime 7559 :=
  certified_prime (a:=13) (f:=[(2, 1), (3779, 1)]) (.cons p2 (.cons p3779 .nil)) (by decide +kernel)
private theorem p548964817 : Nat.Prime 548964817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (89, 1), (7559, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p89 (.cons p7559 .nil))))) (by decide +kernel)
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p170063 : Nat.Prime 170063 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (3697, 1)]) (.cons p2 (.cons p23 (.cons p3697 .nil))) (by decide +kernel)
private theorem p340127 : Nat.Prime 340127 :=
  certified_prime (a:=5) (f:=[(2, 1), (170063, 1)]) (.cons p2 (.cons p170063 .nil)) (by decide +kernel)
private theorem p548964979 : Nat.Prime 548964979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (269, 1), (340127, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p340127 .nil)))) (by decide +kernel)
private theorem row5856 : Covered 5856 5857 :=
  one (certified_pair (j:=5856) (d:=81) p548964817 p548964979 (by decide +kernel))
private theorem p549151541 : Nat.Prime 549151541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (29, 1), (41, 1), (3299, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p41 (.cons p3299 .nil)))))) (by decide +kernel)
private theorem p676297 : Nat.Prime 676297 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p274576583 : Nat.Prime 274576583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (676297, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p676297 .nil)))) (by decide +kernel)
private theorem p549153167 : Nat.Prime 549153167 :=
  certified_prime (a:=5) (f:=[(2, 1), (274576583, 1)]) (.cons p2 (.cons p274576583 .nil)) (by decide +kernel)
private theorem row5857 : Covered 5857 5858 :=
  one (certified_pair (j:=5857) (d:=813) p549151541 p549153167 (by decide +kernel))
private theorem p549339701 : Nat.Prime 549339701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (13, 1), (17, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p53 (.cons p67 .nil))))))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p114113 : Nat.Prime 114113 :=
  certified_prime (a:=3) (f:=[(2, 6), (1783, 1)]) (.cons p2 (.cons p1783 .nil)) (by decide +kernel)
private theorem p549339983 : Nat.Prime 549339983 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (83, 1), (114113, 1)]) (.cons p2 (.cons p29 (.cons p83 (.cons p114113 .nil)))) (by decide +kernel)
private theorem row5858 : Covered 5858 5859 :=
  one (certified_pair (j:=5858) (d:=141) p549339701 p549339983 (by decide +kernel))
private theorem p8293 : Nat.Prime 8293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p549527353 : Nat.Prime 549527353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (251, 1), (8293, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p251 (.cons p8293 .nil))))) (by decide +kernel)
private theorem p2616797 : Nat.Prime 2616797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 2), (79, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p549527371 : Nat.Prime 549527371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (2616797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2616797 .nil))))) (by decide +kernel)
private theorem row5859 : Covered 5859 5860 :=
  one (certified_pair (j:=5859) (d:=9) p549527353 p549527371 (by decide +kernel))
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p107999 : Nat.Prime 107999 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (4909, 1)]) (.cons p2 (.cons p11 (.cons p4909 .nil))) (by decide +kernel)
private theorem p549714911 : Nat.Prime 549714911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (509, 1), (107999, 1)]) (.cons p2 (.cons p5 (.cons p509 (.cons p107999 .nil)))) (by decide +kernel)
private theorem p549714917 : Nat.Prime 549714917 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 2), (617, 2)]) (.cons p2 (.cons p19 (.cons p617 .nil))) (by decide +kernel)
private theorem row5860 : Covered 5860 5861 :=
  one (certified_pair (j:=5860) (d:=3) p549714911 p549714917 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p549902333 : Nat.Prime 549902333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (19, 1), (41, 1), (1483, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p41 (.cons p1483 .nil)))))) (by decide +kernel)
private theorem p10949 : Nat.Prime 10949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6394217 : Nat.Prime 6394217 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (10949, 1)]) (.cons p2 (.cons p73 (.cons p10949 .nil))) (by decide +kernel)
private theorem p549902663 : Nat.Prime 549902663 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (6394217, 1)]) (.cons p2 (.cons p43 (.cons p6394217 .nil))) (by decide +kernel)
private theorem row5861 : Covered 5861 5862 :=
  one (certified_pair (j:=5861) (d:=165) p549902333 p549902663 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p550090087 : Nat.Prime 550090087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (127, 1), (7933, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p127 (.cons p7933 .nil)))))) (by decide +kernel)
private theorem p9168169 : Nat.Prime 9168169 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (23, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p977 .nil))))) (by decide +kernel)
private theorem p550090141 : Nat.Prime 550090141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (9168169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9168169 .nil)))) (by decide +kernel)
private theorem row5862 : Covered 5862 5863 :=
  one (certified_pair (j:=5862) (d:=27) p550090087 p550090141 (by decide +kernel))
private theorem p1965277 : Nat.Prime 1965277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (31, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p587 .nil)))) (by decide +kernel)
private theorem p550277561 : Nat.Prime 550277561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (1965277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1965277 .nil)))) (by decide +kernel)
private theorem p35933 : Nat.Prime 35933 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (691, 1)]) (.cons p2 (.cons p13 (.cons p691 .nil))) (by decide +kernel)
private theorem p550277963 : Nat.Prime 550277963 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (31, 1), (35933, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p31 (.cons p35933 .nil))))) (by decide +kernel)
private theorem row5863 : Covered 5863 5864 :=
  one (certified_pair (j:=5863) (d:=201) p550277561 p550277963 (by decide +kernel))
private theorem p247067 : Nat.Prime 247067 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (41, 1), (131, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p131 .nil)))) (by decide +kernel)
private theorem p550465277 : Nat.Prime 550465277 :=
  certified_prime (a:=2) (f:=[(2, 2), (557, 1), (247067, 1)]) (.cons p2 (.cons p557 (.cons p247067 .nil))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p13513 : Nat.Prime 13513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p563 .nil))) (by decide +kernel)
private theorem p14485937 : Nat.Prime 14485937 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (13513, 1)]) (.cons p2 (.cons p67 (.cons p13513 .nil))) (by decide +kernel)
private theorem p550465607 : Nat.Prime 550465607 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (14485937, 1)]) (.cons p2 (.cons p19 (.cons p14485937 .nil))) (by decide +kernel)
private theorem row5864 : Covered 5864 5865 :=
  one (certified_pair (j:=5864) (d:=165) p550465277 p550465607 (by decide +kernel))
private theorem p2353217 : Nat.Prime 2353217 :=
  certified_prime (a:=3) (f:=[(2, 6), (83, 1), (443, 1)]) (.cons p2 (.cons p83 (.cons p443 .nil))) (by decide +kernel)
private theorem p550652779 : Nat.Prime 550652779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (2353217, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2353217 .nil)))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p31387 : Nat.Prime 31387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5231, 1)]) (.cons p2 (.cons p3 (.cons p5231 .nil))) (by decide +kernel)
private theorem p550653529 : Nat.Prime 550653529 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (17, 1), (43, 1), (31387, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p43 (.cons p31387 .nil))))) (by decide +kernel)
private theorem row5865 : Covered 5865 5866 :=
  one (certified_pair (j:=5865) (d:=375) p550652779 p550653529 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p27509 : Nat.Prime 27509 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 2)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p550840217 : Nat.Prime 550840217 :=
  certified_prime (a:=3) (f:=[(2, 3), (2503, 1), (27509, 1)]) (.cons p2 (.cons p2503 (.cons p27509 .nil))) (by decide +kernel)
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p2070833 : Nat.Prime 2070833 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (4463, 1)]) (.cons p2 (.cons p29 (.cons p4463 .nil))) (by decide +kernel)
private theorem p550841579 : Nat.Prime 550841579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (2070833, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p2070833 .nil)))) (by decide +kernel)
private theorem row5866 : Covered 5866 5867 :=
  one (certified_pair (j:=5866) (d:=681) p550840217 p550841579 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p5273 : Nat.Prime 5273 :=
  certified_prime (a:=3) (f:=[(2, 3), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p14500751 : Nat.Prime 14500751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (11, 1), (5273, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5273 .nil)))) (by decide +kernel)
private theorem p551028539 : Nat.Prime 551028539 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (14500751, 1)]) (.cons p2 (.cons p19 (.cons p14500751 .nil))) (by decide +kernel)
private theorem p6733 : Nat.Prime 6733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6261691 : Nat.Prime 6261691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (6733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p6733 .nil))))) (by decide +kernel)
private theorem p551028809 : Nat.Prime 551028809 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (6261691, 1)]) (.cons p2 (.cons p11 (.cons p6261691 .nil))) (by decide +kernel)
private theorem row5867 : Covered 5867 5868 :=
  one (certified_pair (j:=5867) (d:=135) p551028539 p551028809 (by decide +kernel))
private theorem p4175881 : Nat.Prime 4175881 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (23, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p551216293 : Nat.Prime 551216293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (4175881, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4175881 .nil)))) (by decide +kernel)
private theorem p1080817 : Nat.Prime 1080817 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (23, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p89 .nil))))) (by decide +kernel)
private theorem p551216671 : Nat.Prime 551216671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (1080817, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1080817 .nil))))) (by decide +kernel)
private theorem row5868 : Covered 5868 5869 :=
  one (certified_pair (j:=5868) (d:=189) p551216293 p551216671 (by decide +kernel))
private theorem p2600963 : Nat.Prime 2600963 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (31, 1), (461, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 (.cons p461 .nil))))) (by decide +kernel)
private theorem p551404157 : Nat.Prime 551404157 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (2600963, 1)]) (.cons p2 (.cons p53 (.cons p2600963 .nil))) (by decide +kernel)
private theorem p953987 : Nat.Prime 953987 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1), (421, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p421 .nil)))) (by decide +kernel)
private theorem p551404487 : Nat.Prime 551404487 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 2), (953987, 1)]) (.cons p2 (.cons p17 (.cons p953987 .nil))) (by decide +kernel)
private theorem row5869 : Covered 5869 5870 :=
  one (certified_pair (j:=5869) (d:=165) p551404157 p551404487 (by decide +kernel))
private theorem p551591921 : Nat.Prime 551591921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (626809, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p626809 .nil)))) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p34474529 : Nat.Prime 34474529 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (37, 1), (2647, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p2647 .nil)))) (by decide +kernel)
private theorem p275796233 : Nat.Prime 275796233 :=
  certified_prime (a:=3) (f:=[(2, 3), (34474529, 1)]) (.cons p2 (.cons p34474529 .nil)) (by decide +kernel)
private theorem p551592467 : Nat.Prime 551592467 :=
  certified_prime (a:=2) (f:=[(2, 1), (275796233, 1)]) (.cons p2 (.cons p275796233 .nil)) (by decide +kernel)
private theorem row5870 : Covered 5870 5871 :=
  one (certified_pair (j:=5870) (d:=273) p551591921 p551592467 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p466819 : Nat.Prime 466819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (643, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p643 .nil)))) (by decide +kernel)
private theorem p551780059 : Nat.Prime 551780059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (197, 1), (466819, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p466819 .nil)))) (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p551780137 : Nat.Prime 551780137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (61, 1), (73, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p73 (.cons p1721 .nil))))) (by decide +kernel)
private theorem row5871 : Covered 5871 5872 :=
  one (certified_pair (j:=5871) (d:=39) p551780059 p551780137 (by decide +kernel))
private theorem p551967851 : Nat.Prime 551967851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 2), (37, 1), (6089, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p6089 .nil))))) (by decide +kernel)
private theorem p6803 : Nat.Prime 6803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p19 (.cons p179 .nil))) (by decide +kernel)
private theorem p68996027 : Nat.Prime 68996027 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (461, 1), (6803, 1)]) (.cons p2 (.cons p11 (.cons p461 (.cons p6803 .nil)))) (by decide +kernel)
private theorem p551968217 : Nat.Prime 551968217 :=
  certified_prime (a:=3) (f:=[(2, 3), (68996027, 1)]) (.cons p2 (.cons p68996027 .nil)) (by decide +kernel)
private theorem row5872 : Covered 5872 5873 :=
  one (certified_pair (j:=5872) (d:=183) p551967851 p551968217 (by decide +kernel))
private theorem p5521559 : Nat.Prime 5521559 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (521, 1), (757, 1)]) (.cons p2 (.cons p7 (.cons p521 (.cons p757 .nil)))) (by decide +kernel)
private theorem p11043119 : Nat.Prime 11043119 :=
  certified_prime (a:=31) (f:=[(2, 1), (5521559, 1)]) (.cons p2 (.cons p5521559 .nil)) (by decide +kernel)
private theorem p552155951 : Nat.Prime 552155951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11043119, 1)]) (.cons p2 (.cons p5 (.cons p11043119 .nil))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p25057 : Nat.Prime 25057 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p552156053 : Nat.Prime 552156053 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (787, 1), (25057, 1)]) (.cons p2 (.cons p7 (.cons p787 (.cons p25057 .nil)))) (by decide +kernel)
private theorem row5873 : Covered 5873 5874 :=
  one (certified_pair (j:=5873) (d:=51) p552155951 p552156053 (by decide +kernel))
private theorem p94321 : Nat.Prime 94321 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p552343777 : Nat.Prime 552343777 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (61, 1), (94321, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p94321 .nil)))) (by decide +kernel)
private theorem p116381 : Nat.Prime 116381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (23, 2)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p552344227 : Nat.Prime 552344227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (113, 1), (116381, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p116381 .nil))))) (by decide +kernel)
private theorem row5874 : Covered 5874 5875 :=
  one (certified_pair (j:=5874) (d:=225) p552343777 p552344227 (by decide +kernel))
private theorem p8681 : Nat.Prime 8681 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p156259 : Nat.Prime 156259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (8681, 1)]) (.cons p2 (.cons p3 (.cons p8681 .nil))) (by decide +kernel)
private theorem p5312807 : Nat.Prime 5312807 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (156259, 1)]) (.cons p2 (.cons p17 (.cons p156259 .nil))) (by decide +kernel)
private theorem p552531929 : Nat.Prime 552531929 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (5312807, 1)]) (.cons p2 (.cons p13 (.cons p5312807 .nil))) (by decide +kernel)
private theorem p37313 : Nat.Prime 37313 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p447757 : Nat.Prime 447757 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (37313, 1)]) (.cons p2 (.cons p3 (.cons p37313 .nil))) (by decide +kernel)
private theorem p552532139 : Nat.Prime 552532139 :=
  certified_prime (a:=2) (f:=[(2, 1), (617, 1), (447757, 1)]) (.cons p2 (.cons p617 (.cons p447757 .nil))) (by decide +kernel)
private theorem row5875 : Covered 5875 5876 :=
  one (certified_pair (j:=5875) (d:=105) p552531929 p552532139 (by decide +kernel))
private theorem p24631 : Nat.Prime 24631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p821 .nil)))) (by decide +kernel)
private theorem p25123621 : Nat.Prime 25123621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (24631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p24631 .nil))))) (by decide +kernel)
private theorem p552719663 : Nat.Prime 552719663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (25123621, 1)]) (.cons p2 (.cons p11 (.cons p25123621 .nil))) (by decide +kernel)
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p1518463 : Nat.Prime 1518463 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (7669, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7669 .nil)))) (by decide +kernel)
private theorem p552720533 : Nat.Prime 552720533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (1518463, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1518463 .nil)))) (by decide +kernel)
private theorem row5876 : Covered 5876 5877 :=
  one (certified_pair (j:=5876) (d:=435) p552719663 p552720533 (by decide +kernel))
private theorem p9241 : Nat.Prime 9241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p92151253 : Nat.Prime 92151253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (277, 1), (9241, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p9241 .nil)))) (by decide +kernel)
private theorem p552907519 : Nat.Prime 552907519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (92151253, 1)]) (.cons p2 (.cons p3 (.cons p92151253 .nil))) (by decide +kernel)
private theorem p10169 : Nat.Prime 10169 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p552908869 : Nat.Prime 552908869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (23, 1), (197, 1), (10169, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p197 (.cons p10169 .nil))))) (by decide +kernel)
private theorem row5877 : Covered 5877 5878 :=
  one (certified_pair (j:=5877) (d:=675) p552907519 p552908869 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p68351 : Nat.Prime 68351 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (1367, 1)]) (.cons p2 (.cons p5 (.cons p1367 .nil))) (by decide +kernel)
private theorem p39506879 : Nat.Prime 39506879 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 2), (68351, 1)]) (.cons p2 (.cons p17 (.cons p68351 .nil))) (by decide +kernel)
private theorem p553096307 : Nat.Prime 553096307 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (39506879, 1)]) (.cons p2 (.cons p7 (.cons p39506879 .nil))) (by decide +kernel)
private theorem p7129 : Nat.Prime 7129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p553096337 : Nat.Prime 553096337 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (373, 1), (7129, 1)]) (.cons p2 (.cons p13 (.cons p373 (.cons p7129 .nil)))) (by decide +kernel)
private theorem row5878 : Covered 5878 5879 :=
  one (certified_pair (j:=5878) (d:=15) p553096307 p553096337 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p553284341 : Nat.Prime 553284341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (41, 2), (2351, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p2351 .nil))))) (by decide +kernel)
private theorem p119191 : Nat.Prime 119191 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p137 .nil))))) (by decide +kernel)
private theorem p553284623 : Nat.Prime 553284623 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1), (119191, 1)]) (.cons p2 (.cons p11 (.cons p211 (.cons p119191 .nil)))) (by decide +kernel)
private theorem row5879 : Covered 5879 5880 :=
  one (certified_pair (j:=5879) (d:=141) p553284341 p553284623 (by decide +kernel))
private theorem p781741 : Nat.Prime 781741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (43, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p101 .nil))))) (by decide +kernel)
private theorem p553472629 : Nat.Prime 553472629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (781741, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p781741 .nil)))) (by decide +kernel)
private theorem p7459 : Nat.Prime 7459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 .nil)))) (by decide +kernel)
private theorem p553472719 : Nat.Prime 553472719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (149, 1), (7459, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p149 (.cons p7459 .nil))))) (by decide +kernel)
private theorem row5880 : Covered 5880 5881 :=
  one (certified_pair (j:=5880) (d:=45) p553472629 p553472719 (by decide +kernel))
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p69207587 : Nat.Prime 69207587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1283, 1), (3853, 1)]) (.cons p2 (.cons p7 (.cons p1283 (.cons p3853 .nil)))) (by decide +kernel)
private theorem p553660697 : Nat.Prime 553660697 :=
  certified_prime (a:=3) (f:=[(2, 3), (69207587, 1)]) (.cons p2 (.cons p69207587 .nil)) (by decide +kernel)
private theorem p79549 : Nat.Prime 79549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p947 .nil)))) (by decide +kernel)
private theorem p9545881 : Nat.Prime 9545881 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (79549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79549 .nil)))) (by decide +kernel)
private theorem p553661099 : Nat.Prime 553661099 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (9545881, 1)]) (.cons p2 (.cons p29 (.cons p9545881 .nil))) (by decide +kernel)
private theorem row5881 : Covered 5881 5882 :=
  one (certified_pair (j:=5881) (d:=201) p553660697 p553661099 (by decide +kernel))
private theorem p276924569 : Nat.Prime 276924569 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (131, 1), (2969, 1)]) (.cons p2 (.cons p89 (.cons p131 (.cons p2969 .nil)))) (by decide +kernel)
private theorem p553849139 : Nat.Prime 553849139 :=
  certified_prime (a:=2) (f:=[(2, 1), (276924569, 1)]) (.cons p2 (.cons p276924569 .nil)) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p8101 : Nat.Prime 8101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p553849169 : Nat.Prime 553849169 :=
  certified_prime (a:=3) (f:=[(2, 4), (4273, 1), (8101, 1)]) (.cons p2 (.cons p4273 (.cons p8101 .nil))) (by decide +kernel)
private theorem row5882 : Covered 5882 5883 :=
  one (certified_pair (j:=5882) (d:=15) p553849139 p553849169 (by decide +kernel))
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p6155971 : Nat.Prime 6155971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (157, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p1307 .nil))))) (by decide +kernel)
private theorem p554037391 : Nat.Prime 554037391 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 1), (6155971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6155971 .nil)))) (by decide +kernel)
private theorem p12211 : Nat.Prime 12211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p554037493 : Nat.Prime 554037493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (199, 1), (12211, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p199 (.cons p12211 .nil))))) (by decide +kernel)
private theorem row5883 : Covered 5883 5884 :=
  one (certified_pair (j:=5883) (d:=51) p554037391 p554037493 (by decide +kernel))
private theorem p4948441 : Nat.Prime 4948441 :=
  certified_prime (a:=46) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p554225393 : Nat.Prime 554225393 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (4948441, 1)]) (.cons p2 (.cons p7 (.cons p4948441 .nil))) (by decide +kernel)
private theorem p59149 : Nat.Prime 59149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p554226131 : Nat.Prime 554226131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1), (59149, 1)]) (.cons p2 (.cons p5 (.cons p937 (.cons p59149 .nil)))) (by decide +kernel)
private theorem row5884 : Covered 5884 5885 :=
  one (certified_pair (j:=5884) (d:=369) p554225393 p554226131 (by decide +kernel))
private theorem p554414009 : Nat.Prime 554414009 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (131, 1), (7451, 1)]) (.cons p2 (.cons p71 (.cons p131 (.cons p7451 .nil)))) (by decide +kernel)
private theorem p12781 : Nat.Prime 12781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p554414219 : Nat.Prime 554414219 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 2), (41, 1), (12781, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p12781 .nil)))) (by decide +kernel)
private theorem row5885 : Covered 5885 5886 :=
  one (certified_pair (j:=5885) (d:=105) p554414009 p554414219 (by decide +kernel))
private theorem p770281 : Nat.Prime 770281 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 .nil))))) (by decide +kernel)
private theorem p7702811 : Nat.Prime 7702811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (770281, 1)]) (.cons p2 (.cons p5 (.cons p770281 .nil))) (by decide +kernel)
private theorem p15405623 : Nat.Prime 15405623 :=
  certified_prime (a:=5) (f:=[(2, 1), (7702811, 1)]) (.cons p2 (.cons p7702811 .nil)) (by decide +kernel)
private theorem p554602429 : Nat.Prime 554602429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (15405623, 1)]) (.cons p2 (.cons p3 (.cons p15405623 .nil))) (by decide +kernel)
private theorem p212981 : Nat.Prime 212981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p463 .nil)))) (by decide +kernel)
private theorem p13204823 : Nat.Prime 13204823 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (212981, 1)]) (.cons p2 (.cons p31 (.cons p212981 .nil))) (by decide +kernel)
private theorem p554602567 : Nat.Prime 554602567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13204823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13204823 .nil)))) (by decide +kernel)
private theorem row5886 : Covered 5886 5887 :=
  one (certified_pair (j:=5886) (d:=69) p554602429 p554602567 (by decide +kernel))
private theorem p15797 : Nat.Prime 15797 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (359, 1)]) (.cons p2 (.cons p11 (.cons p359 .nil))) (by decide +kernel)
private theorem p554790641 : Nat.Prime 554790641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (439, 1), (15797, 1)]) (.cons p2 (.cons p5 (.cons p439 (.cons p15797 .nil)))) (by decide +kernel)
private theorem p1824971 : Nat.Prime 1824971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (29, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p31 .nil))))) (by decide +kernel)
private theorem p277395593 : Nat.Prime 277395593 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (1824971, 1)]) (.cons p2 (.cons p19 (.cons p1824971 .nil))) (by decide +kernel)
private theorem p554791187 : Nat.Prime 554791187 :=
  certified_prime (a:=2) (f:=[(2, 1), (277395593, 1)]) (.cons p2 (.cons p277395593 .nil)) (by decide +kernel)
private theorem row5887 : Covered 5887 5888 :=
  one (certified_pair (j:=5887) (d:=273) p554790641 p554791187 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p277489643 : Nat.Prime 277489643 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (859, 1), (8501, 1)]) (.cons p2 (.cons p19 (.cons p859 (.cons p8501 .nil)))) (by decide +kernel)
private theorem p554979287 : Nat.Prime 554979287 :=
  certified_prime (a:=5) (f:=[(2, 1), (277489643, 1)]) (.cons p2 (.cons p277489643 .nil)) (by decide +kernel)
private theorem p554979437 : Nat.Prime 554979437 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (19, 1), (89, 1), (7459, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p89 (.cons p7459 .nil))))) (by decide +kernel)
private theorem row5888 : Covered 5888 5889 :=
  one (certified_pair (j:=5888) (d:=75) p554979287 p554979437 (by decide +kernel))
private theorem p555167761 : Nat.Prime 555167761 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (47, 1), (79, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p79 (.cons p89 .nil))))))) (by decide +kernel)
private theorem p811649 : Nat.Prime 811649 :=
  certified_prime (a:=3) (f:=[(2, 7), (17, 1), (373, 1)]) (.cons p2 (.cons p17 (.cons p373 .nil))) (by decide +kernel)
private theorem p92527987 : Nat.Prime 92527987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (811649, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p811649 .nil)))) (by decide +kernel)
private theorem p555167923 : Nat.Prime 555167923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (92527987, 1)]) (.cons p2 (.cons p3 (.cons p92527987 .nil))) (by decide +kernel)
private theorem row5889 : Covered 5889 5890 :=
  one (certified_pair (j:=5889) (d:=81) p555167761 p555167923 (by decide +kernel))
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p555355751 : Nat.Prime 555355751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (19, 1), (43, 1), (2719, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p2719 .nil))))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p6703 : Nat.Prime 6703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p555356957 : Nat.Prime 555356957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (269, 1), (6703, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p269 (.cons p6703 .nil))))) (by decide +kernel)
private theorem row5890 : Covered 5890 5891 :=
  one (certified_pair (j:=5890) (d:=603) p555355751 p555356957 (by decide +kernel))
private theorem p555544709 : Nat.Prime 555544709 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (373, 1), (6311, 1)]) (.cons p2 (.cons p59 (.cons p373 (.cons p6311 .nil)))) (by decide +kernel)
private theorem p1876841 : Nat.Prime 1876841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (6703, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6703 .nil)))) (by decide +kernel)
private theorem p3753683 : Nat.Prime 3753683 :=
  certified_prime (a:=2) (f:=[(2, 1), (1876841, 1)]) (.cons p2 (.cons p1876841 .nil)) (by decide +kernel)
private theorem p277772543 : Nat.Prime 277772543 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (3753683, 1)]) (.cons p2 (.cons p37 (.cons p3753683 .nil))) (by decide +kernel)
private theorem p555545087 : Nat.Prime 555545087 :=
  certified_prime (a:=5) (f:=[(2, 1), (277772543, 1)]) (.cons p2 (.cons p277772543 .nil)) (by decide +kernel)
private theorem row5891 : Covered 5891 5892 :=
  one (certified_pair (j:=5891) (d:=189) p555544709 p555545087 (by decide +kernel))
private theorem p3859259 : Nat.Prime 3859259 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (151, 1), (983, 1)]) (.cons p2 (.cons p13 (.cons p151 (.cons p983 .nil)))) (by decide +kernel)
private theorem p7718519 : Nat.Prime 7718519 :=
  certified_prime (a:=7) (f:=[(2, 1), (3859259, 1)]) (.cons p2 (.cons p3859259 .nil)) (by decide +kernel)
private theorem p555733369 : Nat.Prime 555733369 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (7718519, 1)]) (.cons p2 (.cons p3 (.cons p7718519 .nil))) (by decide +kernel)
private theorem p369013 : Nat.Prime 369013 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p191 .nil))))) (by decide +kernel)
private theorem p555733579 : Nat.Prime 555733579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (251, 1), (369013, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p369013 .nil)))) (by decide +kernel)
private theorem row5892 : Covered 5892 5893 :=
  one (certified_pair (j:=5892) (d:=105) p555733369 p555733579 (by decide +kernel))
private theorem p11783 : Nat.Prime 11783 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p43 (.cons p137 .nil))) (by decide +kernel)
private theorem p555921941 : Nat.Prime 555921941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (337, 1), (11783, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p337 (.cons p11783 .nil))))) (by decide +kernel)
private theorem p277961111 : Nat.Prime 277961111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (457, 1), (8689, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p457 (.cons p8689 .nil))))) (by decide +kernel)
private theorem p555922223 : Nat.Prime 555922223 :=
  certified_prime (a:=5) (f:=[(2, 1), (277961111, 1)]) (.cons p2 (.cons p277961111 .nil)) (by decide +kernel)
private theorem row5893 : Covered 5893 5894 :=
  one (certified_pair (j:=5893) (d:=141) p555921941 p555922223 (by decide +kernel))
private theorem p3022339 : Nat.Prime 3022339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (23, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p181 .nil))))) (by decide +kernel)
private theorem p556110377 : Nat.Prime 556110377 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (3022339, 1)]) (.cons p2 (.cons p23 (.cons p3022339 .nil))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p556111067 : Nat.Prime 556111067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (1091, 1), (1583, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p1091 (.cons p1583 .nil))))) (by decide +kernel)
private theorem row5894 : Covered 5894 5895 :=
  one (certified_pair (j:=5894) (d:=345) p556110377 p556111067 (by decide +kernel))
private theorem p1854331 : Nat.Prime 1854331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p547 .nil))))) (by decide +kernel)
private theorem p556299301 : Nat.Prime 556299301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (1854331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1854331 .nil)))) (by decide +kernel)
private theorem p5150921 : Nat.Prime 5150921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (131, 1), (983, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p983 .nil)))) (by decide +kernel)
private theorem p30905527 : Nat.Prime 30905527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5150921, 1)]) (.cons p2 (.cons p3 (.cons p5150921 .nil))) (by decide +kernel)
private theorem p556299487 : Nat.Prime 556299487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (30905527, 1)]) (.cons p2 (.cons p3 (.cons p30905527 .nil))) (by decide +kernel)
private theorem row5895 : Covered 5895 5896 :=
  one (certified_pair (j:=5895) (d:=93) p556299301 p556299487 (by decide +kernel))
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p117353 : Nat.Prime 117353 :=
  certified_prime (a:=3) (f:=[(2, 3), (14669, 1)]) (.cons p2 (.cons p14669 .nil)) (by decide +kernel)
private theorem p556487927 : Nat.Prime 556487927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2371, 1), (117353, 1)]) (.cons p2 (.cons p2371 (.cons p117353 .nil))) (by decide +kernel)
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p556488269 : Nat.Prime 556488269 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (257, 1), (4549, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p257 (.cons p4549 .nil))))) (by decide +kernel)
private theorem row5896 : Covered 5896 5897 :=
  one (certified_pair (j:=5896) (d:=171) p556487927 p556488269 (by decide +kernel))
private theorem p9769 : Nat.Prime 9769 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p278338349 : Nat.Prime 278338349 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (419, 1), (9769, 1)]) (.cons p2 (.cons p17 (.cons p419 (.cons p9769 .nil)))) (by decide +kernel)
private theorem p556676699 : Nat.Prime 556676699 :=
  certified_prime (a:=2) (f:=[(2, 1), (278338349, 1)]) (.cons p2 (.cons p278338349 .nil)) (by decide +kernel)
private theorem p95191 : Nat.Prime 95191 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p167 .nil))))) (by decide +kernel)
private theorem p556676969 : Nat.Prime 556676969 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1), (95191, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p95191 .nil)))) (by decide +kernel)
private theorem row5897 : Covered 5897 5898 :=
  one (certified_pair (j:=5897) (d:=135) p556676699 p556676969 (by decide +kernel))
private theorem p6187393 : Nat.Prime 6187393 :=
  certified_prime (a:=15) (f:=[(2, 7), (3, 2), (41, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p131 .nil)))) (by decide +kernel)
private theorem p556865371 : Nat.Prime 556865371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (6187393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6187393 .nil)))) (by decide +kernel)
private theorem p1221197 : Nat.Prime 1221197 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1), (1873, 1)]) (.cons p2 (.cons p163 (.cons p1873 .nil))) (by decide +kernel)
private theorem p556865833 : Nat.Prime 556865833 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (19, 1), (1221197, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1221197 .nil)))) (by decide +kernel)
private theorem row5898 : Covered 5898 5899 :=
  one (certified_pair (j:=5898) (d:=231) p556865371 p556865833 (by decide +kernel))
private theorem p252289 : Nat.Prime 252289 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p3027469 : Nat.Prime 3027469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (252289, 1)]) (.cons p2 (.cons p3 (.cons p252289 .nil))) (by decide +kernel)
private theorem p557054297 : Nat.Prime 557054297 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (3027469, 1)]) (.cons p2 (.cons p23 (.cons p3027469 .nil))) (by decide +kernel)
private theorem p141241 : Nat.Prime 141241 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p107 .nil))))) (by decide +kernel)
private theorem p278527253 : Nat.Prime 278527253 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (141241, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p141241 .nil)))) (by decide +kernel)
private theorem p557054507 : Nat.Prime 557054507 :=
  certified_prime (a:=2) (f:=[(2, 1), (278527253, 1)]) (.cons p2 (.cons p278527253 .nil)) (by decide +kernel)
private theorem row5899 : Covered 5899 5900 :=
  one (certified_pair (j:=5899) (d:=105) p557054297 p557054507 (by decide +kernel))
private theorem p557243021 : Nat.Prime 557243021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (43, 1), (67, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p67 (.cons p509 .nil)))))) (by decide +kernel)
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p535811 : Nat.Prime 535811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (4871, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4871 .nil)))) (by decide +kernel)
private theorem p139310861 : Nat.Prime 139310861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (535811, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p535811 .nil)))) (by decide +kernel)
private theorem p278621723 : Nat.Prime 278621723 :=
  certified_prime (a:=2) (f:=[(2, 1), (139310861, 1)]) (.cons p2 (.cons p139310861 .nil)) (by decide +kernel)
private theorem p557243447 : Nat.Prime 557243447 :=
  certified_prime (a:=5) (f:=[(2, 1), (278621723, 1)]) (.cons p2 (.cons p278621723 .nil)) (by decide +kernel)
private theorem row5900 : Covered 5900 5901 :=
  one (certified_pair (j:=5900) (d:=213) p557243021 p557243447 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p142057 : Nat.Prime 142057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1973, 1)]) (.cons p2 (.cons p3 (.cons p1973 .nil))) (by decide +kernel)
private theorem p557431669 : Nat.Prime 557431669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (109, 1), (142057, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p142057 .nil)))) (by decide +kernel)
private theorem p557432527 : Nat.Prime 557432527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (19, 1), (73, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p73 (.cons p1367 .nil)))))) (by decide +kernel)
private theorem row5901 : Covered 5901 5902 :=
  one (certified_pair (j:=5901) (d:=429) p557431669 p557432527 (by decide +kernel))
private theorem p954829 : Nat.Prime 954829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p421 .nil)))) (by decide +kernel)
private theorem p278810069 : Nat.Prime 278810069 :=
  certified_prime (a:=3) (f:=[(2, 2), (73, 1), (954829, 1)]) (.cons p2 (.cons p73 (.cons p954829 .nil))) (by decide +kernel)
private theorem p557620139 : Nat.Prime 557620139 :=
  certified_prime (a:=2) (f:=[(2, 1), (278810069, 1)]) (.cons p2 (.cons p278810069 .nil)) (by decide +kernel)
private theorem p191491 : Nat.Prime 191491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p491 .nil))))) (by decide +kernel)
private theorem p9957533 : Nat.Prime 9957533 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (191491, 1)]) (.cons p2 (.cons p13 (.cons p191491 .nil))) (by decide +kernel)
private theorem p557621849 : Nat.Prime 557621849 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (9957533, 1)]) (.cons p2 (.cons p7 (.cons p9957533 .nil))) (by decide +kernel)
private theorem row5902 : Covered 5902 5903 :=
  one (certified_pair (j:=5902) (d:=855) p557620139 p557621849 (by decide +kernel))
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p88261 : Nat.Prime 88261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p278904761 : Nat.Prime 278904761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (79, 1), (88261, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p88261 .nil)))) (by decide +kernel)
private theorem p557809523 : Nat.Prime 557809523 :=
  certified_prime (a:=2) (f:=[(2, 1), (278904761, 1)]) (.cons p2 (.cons p278904761 .nil)) (by decide +kernel)
private theorem p134089 : Nat.Prime 134089 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (37, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p151 .nil)))) (by decide +kernel)
private theorem p6972629 : Nat.Prime 6972629 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (134089, 1)]) (.cons p2 (.cons p13 (.cons p134089 .nil))) (by decide +kernel)
private theorem p557810321 : Nat.Prime 557810321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (6972629, 1)]) (.cons p2 (.cons p5 (.cons p6972629 .nil))) (by decide +kernel)
private theorem row5903 : Covered 5903 5904 :=
  one (certified_pair (j:=5903) (d:=399) p557809523 p557810321 (by decide +kernel))
private theorem p232499 : Nat.Prime 232499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (16607, 1)]) (.cons p2 (.cons p7 (.cons p16607 .nil))) (by decide +kernel)
private theorem p464999 : Nat.Prime 464999 :=
  certified_prime (a:=13) (f:=[(2, 1), (232499, 1)]) (.cons p2 (.cons p232499 .nil)) (by decide +kernel)
private theorem p557998801 : Nat.Prime 557998801 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2), (464999, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p464999 .nil)))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p557998963 : Nat.Prime 557998963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (1021, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1021 (.cons p1153 .nil))))) (by decide +kernel)
private theorem row5904 : Covered 5904 5905 :=
  one (certified_pair (j:=5904) (d:=81) p557998801 p557998963 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p558187841 : Nat.Prime 558187841 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (211, 1), (1181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p211 (.cons p1181 .nil))))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p171539 : Nat.Prime 171539 :=
  certified_prime (a:=2) (f:=[(2, 1), (199, 1), (431, 1)]) (.cons p2 (.cons p199 (.cons p431 .nil))) (by decide +kernel)
private theorem p558187907 : Nat.Prime 558187907 :=
  certified_prime (a:=2) (f:=[(2, 1), (1627, 1), (171539, 1)]) (.cons p2 (.cons p1627 (.cons p171539 .nil))) (by decide +kernel)
private theorem row5905 : Covered 5905 5906 :=
  one (certified_pair (j:=5905) (d:=33) p558187841 p558187907 (by decide +kernel))
private theorem p10259 : Nat.Prime 10259 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (223, 1)]) (.cons p2 (.cons p23 (.cons p223 .nil))) (by decide +kernel)
private theorem p558376853 : Nat.Prime 558376853 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1237, 1), (10259, 1)]) (.cons p2 (.cons p11 (.cons p1237 (.cons p10259 .nil)))) (by decide +kernel)
private theorem p5267707 : Nat.Prime 5267707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (127, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p127 (.cons p223 .nil))))) (by decide +kernel)
private theorem p558376943 : Nat.Prime 558376943 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (5267707, 1)]) (.cons p2 (.cons p53 (.cons p5267707 .nil))) (by decide +kernel)
private theorem row5906 : Covered 5906 5907 :=
  one (certified_pair (j:=5906) (d:=45) p558376853 p558376943 (by decide +kernel))
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p8747 : Nat.Prime 8747 :=
  certified_prime (a:=2) (f:=[(2, 1), (4373, 1)]) (.cons p2 (.cons p4373 .nil)) (by decide +kernel)
private theorem p558565927 : Nat.Prime 558565927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (367, 1), (8747, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p367 (.cons p8747 .nil))))) (by decide +kernel)
private theorem p22541 : Nat.Prime 22541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p558565981 : Nat.Prime 558565981 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (59, 1), (22541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p22541 .nil)))))) (by decide +kernel)
private theorem row5907 : Covered 5907 5908 :=
  one (certified_pair (j:=5907) (d:=27) p558565927 p558565981 (by decide +kernel))
private theorem p139688713 : Nat.Prime 139688713 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (73, 1), (2953, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p2953 .nil)))) (by decide +kernel)
private theorem p558754853 : Nat.Prime 558754853 :=
  certified_prime (a:=2) (f:=[(2, 2), (139688713, 1)]) (.cons p2 (.cons p139688713 .nil)) (by decide +kernel)
private theorem p558755231 : Nat.Prime 558755231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (101, 1), (2647, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p101 (.cons p2647 .nil)))))) (by decide +kernel)
private theorem row5908 : Covered 5908 5909 :=
  one (certified_pair (j:=5908) (d:=189) p558754853 p558755231 (by decide +kernel))
private theorem p49307 : Nat.Prime 49307 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (277, 1)]) (.cons p2 (.cons p89 (.cons p277 .nil))) (by decide +kernel)
private theorem p558944153 : Nat.Prime 558944153 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (109, 1), (49307, 1)]) (.cons p2 (.cons p13 (.cons p109 (.cons p49307 .nil)))) (by decide +kernel)
private theorem p16057 : Nat.Prime 16057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p558944171 : Nat.Prime 558944171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 2), (16057, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p16057 .nil)))) (by decide +kernel)
private theorem row5909 : Covered 5909 5910 :=
  one (certified_pair (j:=5909) (d:=9) p558944153 p558944171 (by decide +kernel))
private theorem p10271 : Nat.Prime 10271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p559132699 : Nat.Prime 559132699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (211, 1), (10271, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p211 (.cons p10271 .nil))))) (by decide +kernel)
private theorem p862861 : Nat.Prime 862861 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (73, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p197 .nil))))) (by decide +kernel)
private theorem p559133929 : Nat.Prime 559133929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 4), (862861, 1)]) (.cons p2 (.cons p3 (.cons p862861 .nil))) (by decide +kernel)
private theorem row5910 : Covered 5910 5911 :=
  one (certified_pair (j:=5910) (d:=615) p559132699 p559133929 (by decide +kernel))
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p792241 : Nat.Prime 792241 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (3301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3301 .nil)))) (by decide +kernel)
private theorem p559322147 : Nat.Prime 559322147 :=
  certified_prime (a:=2) (f:=[(2, 1), (353, 1), (792241, 1)]) (.cons p2 (.cons p353 (.cons p792241 .nil))) (by decide +kernel)
private theorem p20983 : Nat.Prime 20983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p269 .nil)))) (by decide +kernel)
private theorem p559322849 : Nat.Prime 559322849 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 2), (17, 1), (20983, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p20983 .nil)))) (by decide +kernel)
private theorem row5911 : Covered 5911 5912 :=
  one (certified_pair (j:=5911) (d:=351) p559322147 p559322849 (by decide +kernel))
private theorem p16141 : Nat.Prime 16141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 .nil)))) (by decide +kernel)
private theorem p279755813 : Nat.Prime 279755813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (619, 1), (16141, 1)]) (.cons p2 (.cons p7 (.cons p619 (.cons p16141 .nil)))) (by decide +kernel)
private theorem p559511627 : Nat.Prime 559511627 :=
  certified_prime (a:=2) (f:=[(2, 1), (279755813, 1)]) (.cons p2 (.cons p279755813 .nil)) (by decide +kernel)
private theorem p121633 : Nat.Prime 121633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p559511801 : Nat.Prime 559511801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (23, 1), (121633, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p121633 .nil)))) (by decide +kernel)
private theorem row5912 : Covered 5912 5913 :=
  one (certified_pair (j:=5912) (d:=87) p559511627 p559511801 (by decide +kernel))
private theorem p6218897 : Nat.Prime 6218897 :=
  certified_prime (a:=3) (f:=[(2, 4), (197, 1), (1973, 1)]) (.cons p2 (.cons p197 (.cons p1973 .nil))) (by decide +kernel)
private theorem p559700731 : Nat.Prime 559700731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (6218897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6218897 .nil)))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p559701193 : Nat.Prime 559701193 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (47, 1), (127, 1), (3907, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p127 (.cons p3907 .nil))))) (by decide +kernel)
private theorem row5913 : Covered 5913 5914 :=
  one (certified_pair (j:=5913) (d:=231) p559700731 p559701193 (by decide +kernel))
private theorem p3499313 : Nat.Prime 3499313 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (37, 1), (257, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p257 .nil)))) (by decide +kernel)
private theorem p6998627 : Nat.Prime 6998627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3499313, 1)]) (.cons p2 (.cons p3499313 .nil)) (by decide +kernel)
private theorem p559890161 : Nat.Prime 559890161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (6998627, 1)]) (.cons p2 (.cons p5 (.cons p6998627 .nil))) (by decide +kernel)
private theorem p95479 : Nat.Prime 95479 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (15913, 1)]) (.cons p2 (.cons p3 (.cons p15913 .nil))) (by decide +kernel)
private theorem p381917 : Nat.Prime 381917 :=
  certified_prime (a:=2) (f:=[(2, 2), (95479, 1)]) (.cons p2 (.cons p95479 .nil)) (by decide +kernel)
private theorem p559890323 : Nat.Prime 559890323 :=
  certified_prime (a:=2) (f:=[(2, 1), (733, 1), (381917, 1)]) (.cons p2 (.cons p733 (.cons p381917 .nil))) (by decide +kernel)
private theorem row5914 : Covered 5914 5915 :=
  one (certified_pair (j:=5914) (d:=81) p559890161 p559890323 (by decide +kernel))
private theorem p288403 : Nat.Prime 288403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p677 .nil)))) (by decide +kernel)
private theorem p560078627 : Nat.Prime 560078627 :=
  certified_prime (a:=2) (f:=[(2, 1), (971, 1), (288403, 1)]) (.cons p2 (.cons p971 (.cons p288403 .nil))) (by decide +kernel)
private theorem p6353 : Nat.Prime 6353 :=
  certified_prime (a:=3) (f:=[(2, 4), (397, 1)]) (.cons p2 (.cons p397 .nil)) (by decide +kernel)
private theorem p560080481 : Nat.Prime 560080481 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1), (29, 1), (6353, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p6353 .nil))))) (by decide +kernel)
private theorem row5915 : Covered 5915 5916 :=
  one (certified_pair (j:=5915) (d:=927) p560078627 p560080481 (by decide +kernel))
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p11069 : Nat.Prime 11069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2767, 1)]) (.cons p2 (.cons p2767 .nil)) (by decide +kernel)
private theorem p2457319 : Nat.Prime 2457319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (11069, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p11069 .nil)))) (by decide +kernel)
private theorem p560268733 : Nat.Prime 560268733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (2457319, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2457319 .nil)))) (by decide +kernel)
private theorem p560269063 : Nat.Prime 560269063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (89, 1), (12953, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p12953 .nil)))) (by decide +kernel)
private theorem row5916 : Covered 5916 5917 :=
  one (certified_pair (j:=5916) (d:=165) p560268733 p560269063 (by decide +kernel))
private theorem p22709 : Nat.Prime 22709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (811, 1)]) (.cons p2 (.cons p7 (.cons p811 .nil))) (by decide +kernel)
private theorem p560458121 : Nat.Prime 560458121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (617, 1), (22709, 1)]) (.cons p2 (.cons p5 (.cons p617 (.cons p22709 .nil)))) (by decide +kernel)
private theorem p560458427 : Nat.Prime 560458427 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (199, 1), (313, 1), (409, 1)]) (.cons p2 (.cons p11 (.cons p199 (.cons p313 (.cons p409 .nil))))) (by decide +kernel)
private theorem row5917 : Covered 5917 5918 :=
  one (certified_pair (j:=5917) (d:=153) p560458121 p560458427 (by decide +kernel))
private theorem p34883 : Nat.Prime 34883 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (163, 1)]) (.cons p2 (.cons p107 (.cons p163 .nil))) (by decide +kernel)
private theorem p69767 : Nat.Prime 69767 :=
  certified_prime (a:=5) (f:=[(2, 1), (34883, 1)]) (.cons p2 (.cons p34883 .nil)) (by decide +kernel)
private theorem p560647613 : Nat.Prime 560647613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (41, 1), (69767, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p69767 .nil)))) (by decide +kernel)
private theorem p28751 : Nat.Prime 28751 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 4), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p172507 : Nat.Prime 172507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (28751, 1)]) (.cons p2 (.cons p3 (.cons p28751 .nil))) (by decide +kernel)
private theorem p560647751 : Nat.Prime 560647751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (13, 1), (172507, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p172507 .nil)))) (by decide +kernel)
private theorem row5918 : Covered 5918 5919 :=
  one (certified_pair (j:=5918) (d:=69) p560647613 p560647751 (by decide +kernel))
private theorem p238451 : Nat.Prime 238451 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (19, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p251 .nil)))) (by decide +kernel)
private theorem p560836753 : Nat.Prime 560836753 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 2), (238451, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p238451 .nil)))) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p560837491 : Nat.Prime 560837491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (149, 1), (3391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p149 (.cons p3391 .nil)))))) (by decide +kernel)
private theorem row5919 : Covered 5919 5920 :=
  one (certified_pair (j:=5919) (d:=369) p560836753 p560837491 (by decide +kernel))
private theorem p922741 : Nat.Prime 922741 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (13, 3)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p14763857 : Nat.Prime 14763857 :=
  certified_prime (a:=3) (f:=[(2, 4), (922741, 1)]) (.cons p2 (.cons p922741 .nil)) (by decide +kernel)
private theorem p561026567 : Nat.Prime 561026567 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (14763857, 1)]) (.cons p2 (.cons p19 (.cons p14763857 .nil))) (by decide +kernel)
private theorem p364303 : Nat.Prime 364303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (37, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p547 .nil)))) (by decide +kernel)
private theorem p561026621 : Nat.Prime 561026621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (364303, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p364303 .nil))))) (by decide +kernel)
private theorem row5920 : Covered 5920 5921 :=
  one (certified_pair (j:=5920) (d:=27) p561026567 p561026621 (by decide +kernel))
private theorem p35076001 : Nat.Prime 35076001 :=
  certified_prime (a:=29) (f:=[(2, 5), (3, 1), (5, 3), (37, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p79 .nil))))) (by decide +kernel)
private theorem p561216017 : Nat.Prime 561216017 :=
  certified_prime (a:=3) (f:=[(2, 4), (35076001, 1)]) (.cons p2 (.cons p35076001 .nil)) (by decide +kernel)
private theorem p9676141 : Nat.Prime 9676141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (67, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p67 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p561216179 : Nat.Prime 561216179 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (9676141, 1)]) (.cons p2 (.cons p29 (.cons p9676141 .nil))) (by decide +kernel)
private theorem row5921 : Covered 5921 5922 :=
  one (certified_pair (j:=5921) (d:=81) p561216017 p561216179 (by decide +kernel))
private theorem p2399167 : Nat.Prime 2399167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p577 .nil))))) (by decide +kernel)
private theorem p561405079 : Nat.Prime 561405079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (13, 1), (2399167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2399167 .nil)))) (by decide +kernel)
private theorem p21017 : Nat.Prime 21017 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (71, 1)]) (.cons p2 (.cons p37 (.cons p71 .nil))) (by decide +kernel)
private theorem p6683407 : Nat.Prime 6683407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (21017, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p21017 .nil)))) (by decide +kernel)
private theorem p561406189 : Nat.Prime 561406189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (6683407, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6683407 .nil)))) (by decide +kernel)
private theorem row5922 : Covered 5922 5923 :=
  one (certified_pair (j:=5922) (d:=555) p561405079 p561406189 (by decide +kernel))
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5923 : Nat.Prime 5923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p35099699 : Nat.Prime 35099699 :=
  certified_prime (a:=2) (f:=[(2, 1), (2963, 1), (5923, 1)]) (.cons p2 (.cons p2963 (.cons p5923 .nil))) (by decide +kernel)
private theorem p70199399 : Nat.Prime 70199399 :=
  certified_prime (a:=7) (f:=[(2, 1), (35099699, 1)]) (.cons p2 (.cons p35099699 .nil)) (by decide +kernel)
private theorem p561595193 : Nat.Prime 561595193 :=
  certified_prime (a:=3) (f:=[(2, 3), (70199399, 1)]) (.cons p2 (.cons p70199399 .nil)) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p14713 : Nat.Prime 14713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p613 .nil))) (by decide +kernel)
private theorem p561595211 : Nat.Prime 561595211 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (347, 1), (14713, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p347 (.cons p14713 .nil))))) (by decide +kernel)
private theorem row5923 : Covered 5923 5924 :=
  one (certified_pair (j:=5923) (d:=9) p561595193 p561595211 (by decide +kernel))
private theorem p11113 : Nat.Prime 11113 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p1578047 : Nat.Prime 1578047 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (11113, 1)]) (.cons p2 (.cons p71 (.cons p11113 .nil))) (by decide +kernel)
private theorem p561784733 : Nat.Prime 561784733 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (1578047, 1)]) (.cons p2 (.cons p89 (.cons p1578047 .nil))) (by decide +kernel)
private theorem p561784871 : Nat.Prime 561784871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (41, 1), (1063, 1), (1289, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1063 (.cons p1289 .nil))))) (by decide +kernel)
private theorem row5924 : Covered 5924 5925 :=
  one (certified_pair (j:=5924) (d:=69) p561784733 p561784871 (by decide +kernel))
private theorem p561974011 : Nat.Prime 561974011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 2), (199, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p199 (.cons p557 .nil)))))) (by decide +kernel)
private theorem p1232401 : Nat.Prime 1232401 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 2), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p79 .nil))))) (by decide +kernel)
private theorem p561974857 : Nat.Prime 561974857 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (19, 1), (1232401, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1232401 .nil)))) (by decide +kernel)
private theorem row5925 : Covered 5925 5926 :=
  one (certified_pair (j:=5925) (d:=423) p561974011 p561974857 (by decide +kernel))
private theorem p140540977 : Nat.Prime 140540977 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (659, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p659 (.cons p1481 .nil)))) (by decide +kernel)
private theorem p562163909 : Nat.Prime 562163909 :=
  certified_prime (a:=2) (f:=[(2, 2), (140540977, 1)]) (.cons p2 (.cons p140540977 .nil)) (by decide +kernel)
private theorem p23557 : Nat.Prime 23557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p151 .nil)))) (by decide +kernel)
private theorem p14793797 : Nat.Prime 14793797 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (23557, 1)]) (.cons p2 (.cons p157 (.cons p23557 .nil))) (by decide +kernel)
private theorem p562164287 : Nat.Prime 562164287 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (14793797, 1)]) (.cons p2 (.cons p19 (.cons p14793797 .nil))) (by decide +kernel)
private theorem row5926 : Covered 5926 5927 :=
  one (certified_pair (j:=5926) (d:=189) p562163909 p562164287 (by decide +kernel))
private theorem p155863 : Nat.Prime 155863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1237 .nil)))) (by decide +kernel)
private theorem p281176853 : Nat.Prime 281176853 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (41, 1), (155863, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p155863 .nil)))) (by decide +kernel)
private theorem p562353707 : Nat.Prime 562353707 :=
  certified_prime (a:=2) (f:=[(2, 1), (281176853, 1)]) (.cons p2 (.cons p281176853 .nil)) (by decide +kernel)
private theorem p75181 : Nat.Prime 75181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p179 .nil))))) (by decide +kernel)
private theorem p562353881 : Nat.Prime 562353881 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1), (75181, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p75181 .nil))))) (by decide +kernel)
private theorem row5927 : Covered 5927 5928 :=
  one (certified_pair (j:=5927) (d:=87) p562353707 p562353881 (by decide +kernel))
private theorem p40693 : Nat.Prime 40693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3391, 1)]) (.cons p2 (.cons p3 (.cons p3391 .nil))) (by decide +kernel)
private theorem p244159 : Nat.Prime 244159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (40693, 1)]) (.cons p2 (.cons p3 (.cons p40693 .nil))) (by decide +kernel)
private theorem p976637 : Nat.Prime 976637 :=
  certified_prime (a:=2) (f:=[(2, 2), (244159, 1)]) (.cons p2 (.cons p244159 .nil)) (by decide +kernel)
private theorem p562542913 : Nat.Prime 562542913 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (976637, 1)]) (.cons p2 (.cons p3 (.cons p976637 .nil))) (by decide +kernel)
private theorem p143141 : Nat.Prime 143141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p421 .nil)))) (by decide +kernel)
private theorem p562544131 : Nat.Prime 562544131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1), (143141, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p143141 .nil))))) (by decide +kernel)
private theorem row5928 : Covered 5928 5929 :=
  one (certified_pair (j:=5928) (d:=609) p562542913 p562544131 (by decide +kernel))
private theorem p562733033 : Nat.Prime 562733033 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1), (131, 1), (479, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p131 (.cons p479 .nil))))) (by decide +kernel)
private theorem p358429 : Nat.Prime 358429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p251 .nil))))) (by decide +kernel)
private theorem p562733531 : Nat.Prime 562733531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1), (358429, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p358429 .nil)))) (by decide +kernel)
private theorem row5929 : Covered 5929 5930 :=
  one (certified_pair (j:=5929) (d:=249) p562733033 p562733531 (by decide +kernel))
private theorem p116789 : Nat.Prime 116789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p97 .nil)))) (by decide +kernel)
private theorem p562922981 : Nat.Prime 562922981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (241, 1), (116789, 1)]) (.cons p2 (.cons p5 (.cons p241 (.cons p116789 .nil)))) (by decide +kernel)
private theorem p109903 : Nat.Prime 109903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p562923167 : Nat.Prime 562923167 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (197, 1), (109903, 1)]) (.cons p2 (.cons p13 (.cons p197 (.cons p109903 .nil)))) (by decide +kernel)
private theorem row5930 : Covered 5930 5931 :=
  one (certified_pair (j:=5930) (d:=93) p562922981 p562923167 (by decide +kernel))
private theorem p19577 : Nat.Prime 19577 :=
  certified_prime (a:=3) (f:=[(2, 3), (2447, 1)]) (.cons p2 (.cons p2447 .nil)) (by decide +kernel)
private theorem p563112829 : Nat.Prime 563112829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (47, 1), (19577, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p19577 .nil))))) (by decide +kernel)
private theorem p563112967 : Nat.Prime 563112967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (107, 1), (109, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 (.cons p109 (.cons p619 .nil)))))) (by decide +kernel)
private theorem row5931 : Covered 5931 5932 :=
  one (certified_pair (j:=5931) (d:=69) p563112829 p563112967 (by decide +kernel))
private theorem p29483 : Nat.Prime 29483 :=
  certified_prime (a:=2) (f:=[(2, 1), (14741, 1)]) (.cons p2 (.cons p14741 .nil)) (by decide +kernel)
private theorem p563302199 : Nat.Prime 563302199 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (233, 1), (29483, 1)]) (.cons p2 (.cons p41 (.cons p233 (.cons p29483 .nil)))) (by decide +kernel)
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p21487 : Nat.Prime 21487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3581, 1)]) (.cons p2 (.cons p3 (.cons p3581 .nil))) (by decide +kernel)
private theorem p4856063 : Nat.Prime 4856063 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (21487, 1)]) (.cons p2 (.cons p113 (.cons p21487 .nil))) (by decide +kernel)
private theorem p563303309 : Nat.Prime 563303309 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (4856063, 1)]) (.cons p2 (.cons p29 (.cons p4856063 .nil))) (by decide +kernel)
private theorem row5932 : Covered 5932 5933 :=
  one (certified_pair (j:=5932) (d:=555) p563302199 p563303309 (by decide +kernel))
private theorem p12541 : Nat.Prime 12541 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p563492213 : Nat.Prime 563492213 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (239, 1), (12541, 1)]) (.cons p2 (.cons p47 (.cons p239 (.cons p12541 .nil)))) (by decide +kernel)
private theorem p563493071 : Nat.Prime 563493071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (43, 1), (59, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p43 (.cons p59 (.cons p167 .nil))))))) (by decide +kernel)
private theorem row5933 : Covered 5933 5934 :=
  one (certified_pair (j:=5933) (d:=429) p563492213 p563493071 (by decide +kernel))
private theorem p563682397 : Nat.Prime 563682397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (29, 1), (151, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p151 (.cons p631 .nil)))))) (by decide +kernel)
private theorem p4513 : Nat.Prime 4513 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p563682727 : Nat.Prime 563682727 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 5), (257, 1), (4513, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p4513 .nil)))) (by decide +kernel)
private theorem row5934 : Covered 5934 5935 :=
  one (certified_pair (j:=5934) (d:=165) p563682397 p563682727 (by decide +kernel))
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p805531 : Nat.Prime 805531 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (2441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2441 .nil))))) (by decide +kernel)
private theorem p563871701 : Nat.Prime 563871701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (805531, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p805531 .nil)))) (by decide +kernel)
private theorem p10729 : Nat.Prime 10729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p281936663 : Nat.Prime 281936663 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1877, 1), (10729, 1)]) (.cons p2 (.cons p7 (.cons p1877 (.cons p10729 .nil)))) (by decide +kernel)
private theorem p563873327 : Nat.Prime 563873327 :=
  certified_prime (a:=5) (f:=[(2, 1), (281936663, 1)]) (.cons p2 (.cons p281936663 .nil)) (by decide +kernel)
private theorem row5935 : Covered 5935 5936 :=
  one (certified_pair (j:=5935) (d:=813) p563871701 p563873327 (by decide +kernel))
private theorem p139343 : Nat.Prime 139343 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p269 .nil)))) (by decide +kernel)
private theorem p278687 : Nat.Prime 278687 :=
  certified_prime (a:=5) (f:=[(2, 1), (139343, 1)]) (.cons p2 (.cons p139343 .nil)) (by decide +kernel)
private theorem p564062489 : Nat.Prime 564062489 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (278687, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p278687 .nil)))) (by decide +kernel)
private theorem p34913 : Nat.Prime 34913 :=
  certified_prime (a:=3) (f:=[(2, 5), (1091, 1)]) (.cons p2 (.cons p1091 .nil)) (by decide +kernel)
private theorem p69827 : Nat.Prime 69827 :=
  certified_prime (a:=2) (f:=[(2, 1), (34913, 1)]) (.cons p2 (.cons p34913 .nil)) (by decide +kernel)
private theorem p564062507 : Nat.Prime 564062507 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (577, 1), (69827, 1)]) (.cons p2 (.cons p7 (.cons p577 (.cons p69827 .nil)))) (by decide +kernel)
private theorem row5936 : Covered 5936 5937 :=
  one (certified_pair (j:=5936) (d:=9) p564062489 p564062507 (by decide +kernel))
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p13434583 : Nat.Prime 13434583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (79, 1), (4049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p4049 .nil))))) (by decide +kernel)
private theorem p564252487 : Nat.Prime 564252487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13434583, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13434583 .nil)))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p15217 : Nat.Prime 15217 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p91303 : Nat.Prime 91303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (15217, 1)]) (.cons p2 (.cons p3 (.cons p15217 .nil))) (by decide +kernel)
private theorem p564252541 : Nat.Prime 564252541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (103, 1), (91303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p91303 .nil))))) (by decide +kernel)
private theorem row5937 : Covered 5937 5938 :=
  one (certified_pair (j:=5937) (d:=27) p564252487 p564252541 (by decide +kernel))
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p564442061 : Nat.Prime 564442061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (103, 1), (3011, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p103 (.cons p3011 .nil)))))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p589189 : Nat.Prime 589189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p564443063 : Nat.Prime 564443063 :=
  certified_prime (a:=5) (f:=[(2, 1), (479, 1), (589189, 1)]) (.cons p2 (.cons p479 (.cons p589189 .nil))) (by decide +kernel)
private theorem row5938 : Covered 5938 5939 :=
  one (certified_pair (j:=5938) (d:=501) p564442061 p564443063 (by decide +kernel))
private theorem p62723 : Nat.Prime 62723 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2851, 1)]) (.cons p2 (.cons p11 (.cons p2851 .nil))) (by decide +kernel)
private theorem p564632447 : Nat.Prime 564632447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (643, 1), (62723, 1)]) (.cons p2 (.cons p7 (.cons p643 (.cons p62723 .nil)))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p8539 : Nat.Prime 8539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p564632837 : Nat.Prime 564632837 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (271, 1), (8539, 1)]) (.cons p2 (.cons p61 (.cons p271 (.cons p8539 .nil)))) (by decide +kernel)
private theorem row5939 : Covered 5939 5940 :=
  one (certified_pair (j:=5939) (d:=195) p564632447 p564632837 (by decide +kernel))
private theorem p31379 : Nat.Prime 31379 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (541, 1)]) (.cons p2 (.cons p29 (.cons p541 .nil))) (by decide +kernel)
private theorem p1568951 : Nat.Prime 1568951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (31379, 1)]) (.cons p2 (.cons p5 (.cons p31379 .nil))) (by decide +kernel)
private theorem p3137903 : Nat.Prime 3137903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1568951, 1)]) (.cons p2 (.cons p1568951 .nil)) (by decide +kernel)
private theorem p564822541 : Nat.Prime 564822541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (3137903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3137903 .nil)))) (by decide +kernel)
private theorem p9661 : Nat.Prime 9661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p270509 : Nat.Prime 270509 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (9661, 1)]) (.cons p2 (.cons p7 (.cons p9661 .nil))) (by decide +kernel)
private theorem p3246109 : Nat.Prime 3246109 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (270509, 1)]) (.cons p2 (.cons p3 (.cons p270509 .nil))) (by decide +kernel)
private theorem p564822967 : Nat.Prime 564822967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (3246109, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p3246109 .nil)))) (by decide +kernel)
private theorem row5940 : Covered 5940 5941 :=
  one (certified_pair (j:=5940) (d:=213) p564822541 p564822967 (by decide +kernel))
private theorem p6661 : Nat.Prime 6661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p282506333 : Nat.Prime 282506333 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (461, 1), (6661, 1)]) (.cons p2 (.cons p23 (.cons p461 (.cons p6661 .nil)))) (by decide +kernel)
private theorem p565012667 : Nat.Prime 565012667 :=
  certified_prime (a:=2) (f:=[(2, 1), (282506333, 1)]) (.cons p2 (.cons p282506333 .nil)) (by decide +kernel)
private theorem p1722601 : Nat.Prime 1722601 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 3), (5, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p565013129 : Nat.Prime 565013129 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (1722601, 1)]) (.cons p2 (.cons p41 (.cons p1722601 .nil))) (by decide +kernel)
private theorem row5941 : Covered 5941 5942 :=
  one (certified_pair (j:=5941) (d:=231) p565012667 p565013129 (by decide +kernel))
private theorem p565202357 : Nat.Prime 565202357 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (269, 1), (3779, 1)]) (.cons p2 (.cons p139 (.cons p269 (.cons p3779 .nil)))) (by decide +kernel)
private theorem p56520379 : Nat.Prime 56520379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 1), (199, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p199 (.cons p509 .nil))))) (by decide +kernel)
private theorem p565203791 : Nat.Prime 565203791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (56520379, 1)]) (.cons p2 (.cons p5 (.cons p56520379 .nil))) (by decide +kernel)
private theorem row5942 : Covered 5942 5943 :=
  one (certified_pair (j:=5942) (d:=717) p565202357 p565203791 (by decide +kernel))
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p565392577 : Nat.Prime 565392577 :=
  certified_prime (a:=30) (f:=[(2, 6), (3, 1), (7, 2), (19, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p3163 .nil))))) (by decide +kernel)
private theorem p101653 : Nat.Prime 101653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (43, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p197 .nil)))) (by decide +kernel)
private theorem p565393987 : Nat.Prime 565393987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (103, 1), (101653, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p101653 .nil)))) (by decide +kernel)
private theorem row5943 : Covered 5943 5944 :=
  one (certified_pair (j:=5943) (d:=705) p565392577 p565393987 (by decide +kernel))
private theorem p58573 : Nat.Prime 58573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1627, 1)]) (.cons p2 (.cons p3 (.cons p1627 .nil))) (by decide +kernel)
private theorem p234293 : Nat.Prime 234293 :=
  certified_prime (a:=2) (f:=[(2, 2), (58573, 1)]) (.cons p2 (.cons p58573 .nil)) (by decide +kernel)
private theorem p565583303 : Nat.Prime 565583303 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (71, 1), (234293, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p234293 .nil)))) (by decide +kernel)
private theorem p11213 : Nat.Prime 11213 :=
  certified_prime (a:=2) (f:=[(2, 2), (2803, 1)]) (.cons p2 (.cons p2803 .nil)) (by decide +kernel)
private theorem p28279187 : Nat.Prime 28279187 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (97, 1), (11213, 1)]) (.cons p2 (.cons p13 (.cons p97 (.cons p11213 .nil)))) (by decide +kernel)
private theorem p565583741 : Nat.Prime 565583741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (28279187, 1)]) (.cons p2 (.cons p5 (.cons p28279187 .nil))) (by decide +kernel)
private theorem row5944 : Covered 5944 5945 :=
  one (certified_pair (j:=5944) (d:=219) p565583303 p565583741 (by decide +kernel))
private theorem p19001 : Nat.Prime 19001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p282886889 : Nat.Prime 282886889 :=
  certified_prime (a:=3) (f:=[(2, 3), (1861, 1), (19001, 1)]) (.cons p2 (.cons p1861 (.cons p19001 .nil))) (by decide +kernel)
private theorem p565773779 : Nat.Prime 565773779 :=
  certified_prime (a:=2) (f:=[(2, 1), (282886889, 1)]) (.cons p2 (.cons p282886889 .nil)) (by decide +kernel)
private theorem p30829 : Nat.Prime 30829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 .nil)))) (by decide +kernel)
private theorem p565773809 : Nat.Prime 565773809 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (37, 1), (30829, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p30829 .nil)))) (by decide +kernel)
private theorem row5945 : Covered 5945 5946 :=
  one (certified_pair (j:=5945) (d:=15) p565773779 p565773809 (by decide +kernel))
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p22039 : Nat.Prime 22039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (3673, 1)]) (.cons p2 (.cons p3 (.cons p3673 .nil))) (by decide +kernel)
private theorem p220391 : Nat.Prime 220391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (22039, 1)]) (.cons p2 (.cons p5 (.cons p22039 .nil))) (by decide +kernel)
private theorem p565964089 : Nat.Prime 565964089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (107, 1), (220391, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p220391 .nil)))) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p34949 : Nat.Prime 34949 :=
  certified_prime (a:=2) (f:=[(2, 2), (8737, 1)]) (.cons p2 (.cons p8737 .nil)) (by decide +kernel)
private theorem p565964107 : Nat.Prime 565964107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2699, 1), (34949, 1)]) (.cons p2 (.cons p3 (.cons p2699 (.cons p34949 .nil)))) (by decide +kernel)
private theorem row5946 : Covered 5946 5947 :=
  one (certified_pair (j:=5946) (d:=9) p565964089 p565964107 (by decide +kernel))
private theorem p566154401 : Nat.Prime 566154401 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (7, 1), (17, 1), (19, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p19 (.cons p313 .nil)))))) (by decide +kernel)
private theorem p15809 : Nat.Prime 15809 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (19, 1)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p221327 : Nat.Prime 221327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (15809, 1)]) (.cons p2 (.cons p7 (.cons p15809 .nil))) (by decide +kernel)
private theorem p566154467 : Nat.Prime 566154467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1279, 1), (221327, 1)]) (.cons p2 (.cons p1279 (.cons p221327 .nil))) (by decide +kernel)
private theorem row5947 : Covered 5947 5948 :=
  one (certified_pair (j:=5947) (d:=33) p566154401 p566154467 (by decide +kernel))
private theorem p98873 : Nat.Prime 98873 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (727, 1)]) (.cons p2 (.cons p17 (.cons p727 .nil))) (by decide +kernel)
private theorem p283172273 : Nat.Prime 283172273 :=
  certified_prime (a:=3) (f:=[(2, 4), (179, 1), (98873, 1)]) (.cons p2 (.cons p179 (.cons p98873 .nil))) (by decide +kernel)
private theorem p566344547 : Nat.Prime 566344547 :=
  certified_prime (a:=2) (f:=[(2, 1), (283172273, 1)]) (.cons p2 (.cons p283172273 .nil)) (by decide +kernel)
private theorem p89839 : Nat.Prime 89839 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p566345057 : Nat.Prime 566345057 :=
  certified_prime (a:=3) (f:=[(2, 5), (197, 1), (89839, 1)]) (.cons p2 (.cons p197 (.cons p89839 .nil))) (by decide +kernel)
private theorem row5948 : Covered 5948 5949 :=
  one (certified_pair (j:=5948) (d:=255) p566344547 p566345057 (by decide +kernel))
private theorem p566534893 : Nat.Prime 566534893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (487, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p487 (.cons p1259 .nil)))))) (by decide +kernel)
private theorem p286129 : Nat.Prime 286129 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (1987, 1)]) (.cons p2 (.cons p3 (.cons p1987 .nil))) (by decide +kernel)
private theorem p6294839 : Nat.Prime 6294839 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (286129, 1)]) (.cons p2 (.cons p11 (.cons p286129 .nil))) (by decide +kernel)
private theorem p566535511 : Nat.Prime 566535511 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (6294839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6294839 .nil)))) (by decide +kernel)
private theorem row5949 : Covered 5949 5950 :=
  one (certified_pair (j:=5949) (d:=309) p566534893 p566535511 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p736007 : Nat.Prime 736007 :=
  certified_prime (a:=5) (f:=[(2, 1), (229, 1), (1607, 1)]) (.cons p2 (.cons p229 (.cons p1607 .nil))) (by decide +kernel)
private theorem p566725391 : Nat.Prime 566725391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (736007, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p736007 .nil))))) (by decide +kernel)
private theorem p5147 : Nat.Prime 5147 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p31 (.cons p83 .nil))) (by decide +kernel)
private theorem p13763 : Nat.Prime 13763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (983, 1)]) (.cons p2 (.cons p7 (.cons p983 .nil))) (by decide +kernel)
private theorem p27527 : Nat.Prime 27527 :=
  certified_prime (a:=5) (f:=[(2, 1), (13763, 1)]) (.cons p2 (.cons p13763 .nil)) (by decide +kernel)
private theorem p566725877 : Nat.Prime 566725877 :=
  certified_prime (a:=2) (f:=[(2, 2), (5147, 1), (27527, 1)]) (.cons p2 (.cons p5147 (.cons p27527 .nil))) (by decide +kernel)
private theorem row5950 : Covered 5950 5951 :=
  one (certified_pair (j:=5950) (d:=243) p566725391 p566725877 (by decide +kernel))
private theorem p9871 : Nat.Prime 9871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p118453 : Nat.Prime 118453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (9871, 1)]) (.cons p2 (.cons p3 (.cons p9871 .nil))) (by decide +kernel)
private theorem p566916059 : Nat.Prime 566916059 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1), (118453, 1)]) (.cons p2 (.cons p2393 (.cons p118453 .nil))) (by decide +kernel)
private theorem p4168501 : Nat.Prime 4168501 :=
  certified_prime (a:=26) (f:=[(2, 2), (3, 1), (5, 3), (7, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p397 .nil))))) (by decide +kernel)
private theorem p566916137 : Nat.Prime 566916137 :=
  certified_prime (a:=5) (f:=[(2, 3), (17, 1), (4168501, 1)]) (.cons p2 (.cons p17 (.cons p4168501 .nil))) (by decide +kernel)
private theorem row5951 : Covered 5951 5952 :=
  one (certified_pair (j:=5951) (d:=39) p566916059 p566916137 (by decide +kernel))
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p15077 : Nat.Prime 15077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3769, 1)]) (.cons p2 (.cons p3769 .nil)) (by decide +kernel)
private theorem p567106279 : Nat.Prime 567106279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6269, 1), (15077, 1)]) (.cons p2 (.cons p3 (.cons p6269 (.cons p15077 .nil)))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p567106909 : Nat.Prime 567106909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (1151, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1151 (.cons p2161 .nil))))) (by decide +kernel)
private theorem row5952 : Covered 5952 5953 :=
  one (certified_pair (j:=5952) (d:=315) p567106279 p567106909 (by decide +kernel))
private theorem p25786231 : Nat.Prime 25786231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (19, 2), (2381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p2381 .nil))))) (by decide +kernel)
private theorem p567297083 : Nat.Prime 567297083 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (25786231, 1)]) (.cons p2 (.cons p11 (.cons p25786231 .nil))) (by decide +kernel)
private theorem p267593 : Nat.Prime 267593 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p83 .nil)))) (by decide +kernel)
private theorem p567297161 : Nat.Prime 567297161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (267593, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p267593 .nil)))) (by decide +kernel)
private theorem row5953 : Covered 5953 5954 :=
  one (certified_pair (j:=5953) (d:=39) p567297083 p567297161 (by decide +kernel))
private theorem p441281 : Nat.Prime 441281 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (7, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p197 .nil)))) (by decide +kernel)
private theorem p567487367 : Nat.Prime 567487367 :=
  certified_prime (a:=5) (f:=[(2, 1), (643, 1), (441281, 1)]) (.cons p2 (.cons p643 (.cons p441281 .nil))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p792581 : Nat.Prime 792581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (23, 1), (1723, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p567487997 : Nat.Prime 567487997 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (792581, 1)]) (.cons p2 (.cons p179 (.cons p792581 .nil))) (by decide +kernel)
private theorem row5954 : Covered 5954 5955 :=
  one (certified_pair (j:=5954) (d:=315) p567487367 p567487997 (by decide +kernel))
private theorem p567676507 : Nat.Prime 567676507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (257, 1), (569, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p569 (.cons p647 .nil))))) (by decide +kernel)
private theorem p1576889 : Nat.Prime 1576889 :=
  certified_prime (a:=3) (f:=[(2, 3), (439, 1), (449, 1)]) (.cons p2 (.cons p439 (.cons p449 .nil))) (by decide +kernel)
private theorem p567680041 : Nat.Prime 567680041 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 2), (5, 1), (1576889, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1576889 .nil)))) (by decide +kernel)
private theorem row5955 : Covered 5955 5956 :=
  one (certified_pair (j:=5955) (d:=1767) p567676507 p567680041 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p14951 : Nat.Prime 14951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p567868883 : Nat.Prime 567868883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2713, 1), (14951, 1)]) (.cons p2 (.cons p7 (.cons p2713 (.cons p14951 .nil)))) (by decide +kernel)
private theorem p88069 : Nat.Prime 88069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p179 .nil)))) (by decide +kernel)
private theorem p567868913 : Nat.Prime 567868913 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1), (88069, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p88069 .nil)))) (by decide +kernel)
private theorem row5956 : Covered 5956 5957 :=
  one (certified_pair (j:=5956) (d:=15) p567868883 p567868913 (by decide +kernel))
private theorem p1145281 : Nat.Prime 1145281 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (5, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p568059377 : Nat.Prime 568059377 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (1145281, 1)]) (.cons p2 (.cons p31 (.cons p1145281 .nil))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p568059731 : Nat.Prime 568059731 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (2207, 1), (3677, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2207 (.cons p3677 .nil))))) (by decide +kernel)
private theorem row5957 : Covered 5957 5958 :=
  one (certified_pair (j:=5957) (d:=177) p568059377 p568059731 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6911 : Nat.Prime 6911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p691 .nil))) (by decide +kernel)
private theorem p31569449 : Nat.Prime 31569449 :=
  certified_prime (a:=3) (f:=[(2, 3), (571, 1), (6911, 1)]) (.cons p2 (.cons p571 (.cons p6911 .nil))) (by decide +kernel)
private theorem p568250083 : Nat.Prime 568250083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31569449, 1)]) (.cons p2 (.cons p3 (.cons p31569449 .nil))) (by decide +kernel)
private theorem p23677 : Nat.Prime 23677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p1973 .nil))) (by decide +kernel)
private theorem p236771 : Nat.Prime 236771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (23677, 1)]) (.cons p2 (.cons p5 (.cons p23677 .nil))) (by decide +kernel)
private theorem p568250401 : Nat.Prime 568250401 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 2), (236771, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p236771 .nil)))) (by decide +kernel)
private theorem row5958 : Covered 5958 5959 :=
  one (certified_pair (j:=5958) (d:=159) p568250083 p568250401 (by decide +kernel))
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p12413 : Nat.Prime 12413 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (107, 1)]) (.cons p2 (.cons p29 (.cons p107 .nil))) (by decide +kernel)
private theorem p568440923 : Nat.Prime 568440923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3271, 1), (12413, 1)]) (.cons p2 (.cons p7 (.cons p3271 (.cons p12413 .nil)))) (by decide +kernel)
private theorem p568441 : Nat.Prime 568441 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1579 .nil)))) (by decide +kernel)
private theorem p568441001 : Nat.Prime 568441001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (568441, 1)]) (.cons p2 (.cons p5 (.cons p568441 .nil))) (by decide +kernel)
private theorem row5959 : Covered 5959 5960 :=
  one (certified_pair (j:=5959) (d:=39) p568440923 p568441001 (by decide +kernel))
private theorem p9157 : Nat.Prime 9157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p568631387 : Nat.Prime 568631387 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (509, 1), (9157, 1)]) (.cons p2 (.cons p61 (.cons p509 (.cons p9157 .nil)))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p568632041 : Nat.Prime 568632041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (73, 1), (193, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p193 (.cons p1009 .nil))))) (by decide +kernel)
private theorem row5960 : Covered 5960 5961 :=
  one (certified_pair (j:=5960) (d:=327) p568631387 p568632041 (by decide +kernel))
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p568822477 : Nat.Prime 568822477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (409, 1), (5039, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p409 (.cons p5039 .nil))))) (by decide +kernel)
private theorem p5851 : Nat.Prime 5851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p568822519 : Nat.Prime 568822519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (491, 1), (5851, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p491 (.cons p5851 .nil))))) (by decide +kernel)
private theorem row5961 : Covered 5961 5962 :=
  one (certified_pair (j:=5961) (d:=21) p568822477 p568822519 (by decide +kernel))
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p2634319 : Nat.Prime 2634319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (4721, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p4721 .nil)))) (by decide +kernel)
private theorem p142253227 : Nat.Prime 142253227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (2634319, 1)]) (.cons p2 (.cons p3 (.cons p2634319 .nil))) (by decide +kernel)
private theorem p569012909 : Nat.Prime 569012909 :=
  certified_prime (a:=2) (f:=[(2, 2), (142253227, 1)]) (.cons p2 (.cons p142253227 .nil)) (by decide +kernel)
private theorem p15031 : Nat.Prime 15031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p3126449 : Nat.Prime 3126449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (15031, 1)]) (.cons p2 (.cons p13 (.cons p15031 .nil))) (by decide +kernel)
private theorem p569013719 : Nat.Prime 569013719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (3126449, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p3126449 .nil)))) (by decide +kernel)
private theorem row5962 : Covered 5962 5963 :=
  one (certified_pair (j:=5962) (d:=405) p569012909 p569013719 (by decide +kernel))
private theorem p7219 : Nat.Prime 7219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p12936449 : Nat.Prime 12936449 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 1), (7219, 1)]) (.cons p2 (.cons p7 (.cons p7219 .nil))) (by decide +kernel)
private theorem p569203757 : Nat.Prime 569203757 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (12936449, 1)]) (.cons p2 (.cons p11 (.cons p12936449 .nil))) (by decide +kernel)
private theorem p128257 : Nat.Prime 128257 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p569204567 : Nat.Prime 569204567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (317, 1), (128257, 1)]) (.cons p2 (.cons p7 (.cons p317 (.cons p128257 .nil)))) (by decide +kernel)
private theorem row5963 : Covered 5963 5964 :=
  one (certified_pair (j:=5963) (d:=405) p569203757 p569204567 (by decide +kernel))
private theorem p8761 : Nat.Prime 8761 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p569394913 : Nat.Prime 569394913 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (677, 1), (8761, 1)]) (.cons p2 (.cons p3 (.cons p677 (.cons p8761 .nil)))) (by decide +kernel)
private theorem p234319 : Nat.Prime 234319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 2), (797, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p797 .nil)))) (by decide +kernel)
private theorem p569395171 : Nat.Prime 569395171 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5, 1), (234319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p234319 .nil)))) (by decide +kernel)
private theorem row5964 : Covered 5964 5965 :=
  one (certified_pair (j:=5964) (d:=129) p569394913 p569395171 (by decide +kernel))
private theorem p51481 : Nat.Prime 51481 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p142396447 : Nat.Prime 142396447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1), (51481, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p51481 .nil)))) (by decide +kernel)
private theorem p569585789 : Nat.Prime 569585789 :=
  certified_prime (a:=2) (f:=[(2, 2), (142396447, 1)]) (.cons p2 (.cons p142396447 .nil)) (by decide +kernel)
private theorem p7507 : Nat.Prime 7507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p569586119 : Nat.Prime 569586119 :=
  certified_prime (a:=7) (f:=[(2, 1), (59, 1), (643, 1), (7507, 1)]) (.cons p2 (.cons p59 (.cons p643 (.cons p7507 .nil)))) (by decide +kernel)
private theorem row5965 : Covered 5965 5966 :=
  one (certified_pair (j:=5965) (d:=165) p569585789 p569586119 (by decide +kernel))
private theorem p104623 : Nat.Prime 104623 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p53 .nil))))) (by decide +kernel)
private theorem p569776859 : Nat.Prime 569776859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (389, 1), (104623, 1)]) (.cons p2 (.cons p7 (.cons p389 (.cons p104623 .nil)))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p2543647 : Nat.Prime 2543647 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (71, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p853 .nil))))) (by decide +kernel)
private theorem p71222117 : Nat.Prime 71222117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2543647, 1)]) (.cons p2 (.cons p7 (.cons p2543647 .nil))) (by decide +kernel)
private theorem p569776937 : Nat.Prime 569776937 :=
  certified_prime (a:=3) (f:=[(2, 3), (71222117, 1)]) (.cons p2 (.cons p71222117 .nil)) (by decide +kernel)
private theorem row5966 : Covered 5966 5967 :=
  one (certified_pair (j:=5966) (d:=39) p569776859 p569776937 (by decide +kernel))
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p67181 : Nat.Prime 67181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3359, 1)]) (.cons p2 (.cons p5 (.cons p3359 .nil))) (by decide +kernel)
private theorem p134363 : Nat.Prime 134363 :=
  certified_prime (a:=2) (f:=[(2, 1), (67181, 1)]) (.cons p2 (.cons p67181 .nil)) (by decide +kernel)
private theorem p569967847 : Nat.Prime 569967847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (101, 1), (134363, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p134363 .nil))))) (by decide +kernel)
private theorem p14503 : Nat.Prime 14503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p569967901 : Nat.Prime 569967901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (131, 1), (14503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p14503 .nil))))) (by decide +kernel)
private theorem row5967 : Covered 5967 5968 :=
  one (certified_pair (j:=5967) (d:=27) p569967847 p569967901 (by decide +kernel))
private theorem p25609 : Nat.Prime 25609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p570158777 : Nat.Prime 570158777 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (23, 1), (25609, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p25609 .nil)))) (by decide +kernel)
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p28793 : Nat.Prime 28793 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (61, 1)]) (.cons p2 (.cons p59 (.cons p61 .nil))) (by decide +kernel)
private theorem p570158987 : Nat.Prime 570158987 :=
  certified_prime (a:=2) (f:=[(2, 1), (9901, 1), (28793, 1)]) (.cons p2 (.cons p9901 (.cons p28793 .nil))) (by decide +kernel)
private theorem row5968 : Covered 5968 5969 :=
  one (certified_pair (j:=5968) (d:=105) p570158777 p570158987 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p225613 : Nat.Prime 225613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (2089, 1)]) (.cons p2 (.cons p3 (.cons p2089 .nil))) (by decide +kernel)
private theorem p285174833 : Nat.Prime 285174833 :=
  certified_prime (a:=3) (f:=[(2, 4), (79, 1), (225613, 1)]) (.cons p2 (.cons p79 (.cons p225613 .nil))) (by decide +kernel)
private theorem p570349667 : Nat.Prime 570349667 :=
  certified_prime (a:=2) (f:=[(2, 1), (285174833, 1)]) (.cons p2 (.cons p285174833 .nil)) (by decide +kernel)
private theorem p570350177 : Nat.Prime 570350177 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (557, 1), (2909, 1)]) (.cons p2 (.cons p11 (.cons p557 (.cons p2909 .nil)))) (by decide +kernel)
private theorem row5969 : Covered 5969 5970 :=
  one (certified_pair (j:=5969) (d:=255) p570349667 p570350177 (by decide +kernel))
private theorem p570540931 : Nat.Prime 570540931 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (61, 2), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p61 (.cons p269 .nil)))))) (by decide +kernel)
private theorem p92861 : Nat.Prime 92861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4643, 1)]) (.cons p2 (.cons p5 (.cons p4643 .nil))) (by decide +kernel)
private theorem p185723 : Nat.Prime 185723 :=
  certified_prime (a:=2) (f:=[(2, 1), (92861, 1)]) (.cons p2 (.cons p92861 .nil)) (by decide +kernel)
private theorem p570541057 : Nat.Prime 570541057 :=
  certified_prime (a:=5) (f:=[(2, 10), (3, 1), (185723, 1)]) (.cons p2 (.cons p3 (.cons p185723 .nil))) (by decide +kernel)
private theorem row5970 : Covered 5970 5971 :=
  one (certified_pair (j:=5970) (d:=63) p570540931 p570541057 (by decide +kernel))
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p570731897 : Nat.Prime 570731897 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (3067, 1), (3323, 1)]) (.cons p2 (.cons p7 (.cons p3067 (.cons p3323 .nil)))) (by decide +kernel)
private theorem p23431 : Nat.Prime 23431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 .nil))))) (by decide +kernel)
private theorem p570732299 : Nat.Prime 570732299 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (641, 1), (23431, 1)]) (.cons p2 (.cons p19 (.cons p641 (.cons p23431 .nil)))) (by decide +kernel)
private theorem row5971 : Covered 5971 5972 :=
  one (certified_pair (j:=5971) (d:=201) p570731897 p570732299 (by decide +kernel))
private theorem p2798641 : Nat.Prime 2798641 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (13, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p16791847 : Nat.Prime 16791847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2798641, 1)]) (.cons p2 (.cons p3 (.cons p2798641 .nil))) (by decide +kernel)
private theorem p570922799 : Nat.Prime 570922799 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (16791847, 1)]) (.cons p2 (.cons p17 (.cons p16791847 .nil))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p28759 : Nat.Prime 28759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4793, 1)]) (.cons p2 (.cons p3 (.cons p4793 .nil))) (by decide +kernel)
private theorem p570923669 : Nat.Prime 570923669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (709, 1), (28759, 1)]) (.cons p2 (.cons p7 (.cons p709 (.cons p28759 .nil)))) (by decide +kernel)
private theorem row5972 : Covered 5972 5973 :=
  one (certified_pair (j:=5972) (d:=435) p570922799 p570923669 (by decide +kernel))
private theorem p37357 : Nat.Prime 37357 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1045997 : Nat.Prime 1045997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37357, 1)]) (.cons p2 (.cons p7 (.cons p37357 .nil))) (by decide +kernel)
private theorem p571114363 : Nat.Prime 571114363 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (1045997, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1045997 .nil))))) (by decide +kernel)
private theorem p122033 : Nat.Prime 122033 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (263, 1)]) (.cons p2 (.cons p29 (.cons p263 .nil))) (by decide +kernel)
private theorem p571114441 : Nat.Prime 571114441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (122033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p122033 .nil))))) (by decide +kernel)
private theorem row5973 : Covered 5973 5974 :=
  one (certified_pair (j:=5973) (d:=39) p571114363 p571114441 (by decide +kernel))
private theorem p571305461 : Nat.Prime 571305461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (1087, 1), (2389, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1087 (.cons p2389 .nil))))) (by decide +kernel)
private theorem p13151 : Nat.Prime 13151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p571305743 : Nat.Prime 571305743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (107, 1), (13151, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p107 (.cons p13151 .nil))))) (by decide +kernel)
private theorem row5974 : Covered 5974 5975 :=
  one (certified_pair (j:=5974) (d:=141) p571305461 p571305743 (by decide +kernel))
private theorem p1124993 : Nat.Prime 1124993 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p2249987 : Nat.Prime 2249987 :=
  certified_prime (a:=2) (f:=[(2, 1), (1124993, 1)]) (.cons p2 (.cons p1124993 .nil)) (by decide +kernel)
private theorem p571496699 : Nat.Prime 571496699 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (2249987, 1)]) (.cons p2 (.cons p127 (.cons p2249987 .nil))) (by decide +kernel)
private theorem p9511 : Nat.Prime 9511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p317 .nil)))) (by decide +kernel)
private theorem p571496969 : Nat.Prime 571496969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (37, 1), (9511, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p37 (.cons p9511 .nil))))) (by decide +kernel)
private theorem row5975 : Covered 5975 5976 :=
  one (certified_pair (j:=5975) (d:=135) p571496699 p571496969 (by decide +kernel))
private theorem p95281297 : Nat.Prime 95281297 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (181, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p181 (.cons p997 .nil))))) (by decide +kernel)
private theorem p571687783 : Nat.Prime 571687783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (95281297, 1)]) (.cons p2 (.cons p3 (.cons p95281297 .nil))) (by decide +kernel)
private theorem p476407 : Nat.Prime 476407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p199 .nil))))) (by decide +kernel)
private theorem p47640701 : Nat.Prime 47640701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (476407, 1)]) (.cons p2 (.cons p5 (.cons p476407 .nil))) (by decide +kernel)
private theorem p571688413 : Nat.Prime 571688413 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (47640701, 1)]) (.cons p2 (.cons p3 (.cons p47640701 .nil))) (by decide +kernel)
private theorem row5976 : Covered 5976 5977 :=
  one (certified_pair (j:=5976) (d:=315) p571687783 p571688413 (by decide +kernel))
private theorem p17747 : Nat.Prime 17747 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (467, 1)]) (.cons p2 (.cons p19 (.cons p467 .nil))) (by decide +kernel)
private theorem p15049457 : Nat.Prime 15049457 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (17747, 1)]) (.cons p2 (.cons p53 (.cons p17747 .nil))) (by decide +kernel)
private theorem p571879367 : Nat.Prime 571879367 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (15049457, 1)]) (.cons p2 (.cons p19 (.cons p15049457 .nil))) (by decide +kernel)
private theorem p571879421 : Nat.Prime 571879421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (29, 1), (79, 1), (1783, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p79 (.cons p1783 .nil)))))) (by decide +kernel)
private theorem row5977 : Covered 5977 5978 :=
  one (certified_pair (j:=5977) (d:=27) p571879367 p571879421 (by decide +kernel))
private theorem p88969 : Nat.Prime 88969 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p337 .nil)))) (by decide +kernel)
private theorem p572070671 : Nat.Prime 572070671 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (643, 1), (88969, 1)]) (.cons p2 (.cons p5 (.cons p643 (.cons p88969 .nil)))) (by decide +kernel)
private theorem p572070773 : Nat.Prime 572070773 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (19, 1), (181, 1), (457, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p181 (.cons p457 .nil)))))) (by decide +kernel)
private theorem row5978 : Covered 5978 5979 :=
  one (certified_pair (j:=5978) (d:=51) p572070671 p572070773 (by decide +kernel))
private theorem p4663 : Nat.Prime 4663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p572262013 : Nat.Prime 572262013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (487, 1), (4663, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p487 (.cons p4663 .nil))))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3815081 : Nat.Prime 3815081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1), (751, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p751 .nil)))) (by decide +kernel)
private theorem p572262151 : Nat.Prime 572262151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (3815081, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3815081 .nil)))) (by decide +kernel)
private theorem row5979 : Covered 5979 5980 :=
  one (certified_pair (j:=5979) (d:=69) p572262013 p572262151 (by decide +kernel))
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p572453207 : Nat.Prime 572453207 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (367, 1), (3529, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p367 (.cons p3529 .nil))))) (by decide +kernel)
private theorem p572453741 : Nat.Prime 572453741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1), (277, 1), (541, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p277 (.cons p541 .nil))))) (by decide +kernel)
private theorem row5980 : Covered 5980 5981 :=
  one (certified_pair (j:=5980) (d:=267) p572453207 p572453741 (by decide +kernel))
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p60623 : Nat.Prime 60623 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1783, 1)]) (.cons p2 (.cons p17 (.cons p1783 .nil))) (by decide +kernel)
private theorem p572644859 : Nat.Prime 572644859 :=
  certified_prime (a:=2) (f:=[(2, 1), (4723, 1), (60623, 1)]) (.cons p2 (.cons p4723 (.cons p60623 .nil))) (by decide +kernel)
private theorem p8947577 : Nat.Prime 8947577 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (5981, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p5981 .nil)))) (by decide +kernel)
private theorem p71580617 : Nat.Prime 71580617 :=
  certified_prime (a:=3) (f:=[(2, 3), (8947577, 1)]) (.cons p2 (.cons p8947577 .nil)) (by decide +kernel)
private theorem p572644937 : Nat.Prime 572644937 :=
  certified_prime (a:=3) (f:=[(2, 3), (71580617, 1)]) (.cons p2 (.cons p71580617 .nil)) (by decide +kernel)
private theorem row5981 : Covered 5981 5982 :=
  one (certified_pair (j:=5981) (d:=39) p572644859 p572644937 (by decide +kernel))
private theorem p954727 : Nat.Prime 954727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (3881, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3881 .nil)))) (by decide +kernel)
private theorem p3818909 : Nat.Prime 3818909 :=
  certified_prime (a:=2) (f:=[(2, 2), (954727, 1)]) (.cons p2 (.cons p954727 .nil)) (by decide +kernel)
private theorem p572836351 : Nat.Prime 572836351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (3818909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3818909 .nil)))) (by decide +kernel)
private theorem p572836357 : Nat.Prime 572836357 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (3989, 2)]) (.cons p2 (.cons p3 (.cons p3989 .nil))) (by decide +kernel)
private theorem row5982 : Covered 5982 5983 :=
  one (certified_pair (j:=5982) (d:=3) p572836351 p572836357 (by decide +kernel))
private theorem p71628467 : Nat.Prime 71628467 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (103, 1), (3821, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p103 (.cons p3821 .nil))))) (by decide +kernel)
private theorem p573027737 : Nat.Prime 573027737 :=
  certified_prime (a:=3) (f:=[(2, 3), (71628467, 1)]) (.cons p2 (.cons p71628467 .nil)) (by decide +kernel)
private theorem p13381 : Nat.Prime 13381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p286513973 : Nat.Prime 286513973 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (101, 1), (13381, 1)]) (.cons p2 (.cons p53 (.cons p101 (.cons p13381 .nil)))) (by decide +kernel)
private theorem p573027947 : Nat.Prime 573027947 :=
  certified_prime (a:=2) (f:=[(2, 1), (286513973, 1)]) (.cons p2 (.cons p286513973 .nil)) (by decide +kernel)
private theorem row5983 : Covered 5983 5984 :=
  one (certified_pair (j:=5983) (d:=105) p573027737 p573027947 (by decide +kernel))
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p573219263 : Nat.Prime 573219263 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (1373, 1), (2711, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1373 (.cons p2711 .nil))))) (by decide +kernel)
private theorem p10099 : Nat.Prime 10099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2605543 : Nat.Prime 2605543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (43, 1), (10099, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p10099 .nil)))) (by decide +kernel)
private theorem p573219461 : Nat.Prime 573219461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (2605543, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2605543 .nil)))) (by decide +kernel)
private theorem row5984 : Covered 5984 5985 :=
  one (certified_pair (j:=5984) (d:=99) p573219263 p573219461 (by decide +kernel))
private theorem p317503 : Nat.Prime 317503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p569 .nil)))) (by decide +kernel)
private theorem p573410419 : Nat.Prime 573410419 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (317503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p317503 .nil))))) (by decide +kernel)
private theorem p32027 : Nat.Prime 32027 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (239, 1)]) (.cons p2 (.cons p67 (.cons p239 .nil))) (by decide +kernel)
private theorem p573411409 : Nat.Prime 573411409 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (373, 1), (32027, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p32027 .nil)))) (by decide +kernel)
private theorem row5985 : Covered 5985 5986 :=
  one (certified_pair (j:=5985) (d:=495) p573410419 p573411409 (by decide +kernel))
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p11171 : Nat.Prime 11171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1117, 1)]) (.cons p2 (.cons p5 (.cons p1117 .nil))) (by decide +kernel)
private theorem p22343 : Nat.Prime 22343 :=
  certified_prime (a:=5) (f:=[(2, 1), (11171, 1)]) (.cons p2 (.cons p11171 .nil)) (by decide +kernel)
private theorem p44687 : Nat.Prime 44687 :=
  certified_prime (a:=5) (f:=[(2, 1), (22343, 1)]) (.cons p2 (.cons p22343 .nil)) (by decide +kernel)
private theorem p573602333 : Nat.Prime 573602333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3209, 1), (44687, 1)]) (.cons p2 (.cons p3209 (.cons p44687 .nil))) (by decide +kernel)
private theorem p205151 : Nat.Prime 205151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p373 .nil)))) (by decide +kernel)
private theorem p1230907 : Nat.Prime 1230907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (205151, 1)]) (.cons p2 (.cons p3 (.cons p205151 .nil))) (by decide +kernel)
private theorem p573602663 : Nat.Prime 573602663 :=
  certified_prime (a:=5) (f:=[(2, 1), (233, 1), (1230907, 1)]) (.cons p2 (.cons p233 (.cons p1230907 .nil))) (by decide +kernel)
private theorem row5986 : Covered 5986 5987 :=
  one (certified_pair (j:=5986) (d:=165) p573602333 p573602663 (by decide +kernel))
private theorem p573794009 : Nat.Prime 573794009 :=
  certified_prime (a:=3) (f:=[(2, 3), (241, 1), (359, 1), (829, 1)]) (.cons p2 (.cons p241 (.cons p359 (.cons p829 .nil)))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p573794219 : Nat.Prime 573794219 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (1151, 1), (4703, 1)]) (.cons p2 (.cons p53 (.cons p1151 (.cons p4703 .nil)))) (by decide +kernel)
private theorem row5987 : Covered 5987 5988 :=
  one (certified_pair (j:=5987) (d:=105) p573794009 p573794219 (by decide +kernel))
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p573985681 : Nat.Prime 573985681 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (167, 1), (14321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p14321 .nil))))) (by decide +kernel)
private theorem p95664307 : Nat.Prime 95664307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (192097, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p192097 .nil)))) (by decide +kernel)
private theorem p573985843 : Nat.Prime 573985843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (95664307, 1)]) (.cons p2 (.cons p3 (.cons p95664307 .nil))) (by decide +kernel)
private theorem row5988 : Covered 5988 5989 :=
  one (certified_pair (j:=5988) (d:=81) p573985681 p573985843 (by decide +kernel))
private theorem p574177421 : Nat.Prime 574177421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (211, 1), (359, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p359 (.cons p379 .nil))))) (by decide +kernel)
private theorem p60811 : Nat.Prime 60811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2027 .nil)))) (by decide +kernel)
private theorem p574177463 : Nat.Prime 574177463 :=
  certified_prime (a:=5) (f:=[(2, 1), (4721, 1), (60811, 1)]) (.cons p2 (.cons p4721 (.cons p60811 .nil))) (by decide +kernel)
private theorem row5989 : Covered 5989 5990 :=
  one (certified_pair (j:=5989) (d:=21) p574177421 p574177463 (by decide +kernel))
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p32159 : Nat.Prime 32159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2297, 1)]) (.cons p2 (.cons p7 (.cons p2297 .nil))) (by decide +kernel)
private theorem p64319 : Nat.Prime 64319 :=
  certified_prime (a:=13) (f:=[(2, 1), (32159, 1)]) (.cons p2 (.cons p32159 .nil)) (by decide +kernel)
private theorem p574368671 : Nat.Prime 574368671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (47, 1), (64319, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47 (.cons p64319 .nil))))) (by decide +kernel)
private theorem p58657 : Nat.Prime 58657 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1994339 : Nat.Prime 1994339 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (58657, 1)]) (.cons p2 (.cons p17 (.cons p58657 .nil))) (by decide +kernel)
private theorem p143592409 : Nat.Prime 143592409 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (1994339, 1)]) (.cons p2 (.cons p3 (.cons p1994339 .nil))) (by decide +kernel)
private theorem p574369637 : Nat.Prime 574369637 :=
  certified_prime (a:=2) (f:=[(2, 2), (143592409, 1)]) (.cons p2 (.cons p143592409 .nil)) (by decide +kernel)
private theorem row5990 : Covered 5990 5991 :=
  one (certified_pair (j:=5990) (d:=483) p574368671 p574369637 (by decide +kernel))
private theorem p574560667 : Nat.Prime 574560667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (3677, 1), (8681, 1)]) (.cons p2 (.cons p3 (.cons p3677 (.cons p8681 .nil)))) (by decide +kernel)
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p451699 : Nat.Prime 451699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (5791, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5791 .nil)))) (by decide +kernel)
private theorem p574561129 : Nat.Prime 574561129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (53, 1), (451699, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p451699 .nil)))) (by decide +kernel)
private theorem row5991 : Covered 5991 5992 :=
  one (certified_pair (j:=5991) (d:=231) p574560667 p574561129 (by decide +kernel))
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p574752539 : Nat.Prime 574752539 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (359, 1), (5843, 1)]) (.cons p2 (.cons p137 (.cons p359 (.cons p5843 .nil)))) (by decide +kernel)
private theorem p5413 : Nat.Prime 5413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p32479 : Nat.Prime 32479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5413, 1)]) (.cons p2 (.cons p3 (.cons p5413 .nil))) (by decide +kernel)
private theorem p129917 : Nat.Prime 129917 :=
  certified_prime (a:=2) (f:=[(2, 2), (32479, 1)]) (.cons p2 (.cons p32479 .nil)) (by decide +kernel)
private theorem p574752809 : Nat.Prime 574752809 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (79, 1), (129917, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p129917 .nil)))) (by decide +kernel)
private theorem row5992 : Covered 5992 5993 :=
  one (certified_pair (j:=5992) (d:=135) p574752539 p574752809 (by decide +kernel))
private theorem p139753 : Nat.Prime 139753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (647, 1)]) (.cons p2 (.cons p3 (.cons p647 .nil))) (by decide +kernel)
private theorem p574943843 : Nat.Prime 574943843 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 2), (17, 1), (139753, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p139753 .nil)))) (by decide +kernel)
private theorem p3593407 : Nat.Prime 3593407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (613, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p613 (.cons p977 .nil)))) (by decide +kernel)
private theorem p574945121 : Nat.Prime 574945121 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (3593407, 1)]) (.cons p2 (.cons p5 (.cons p3593407 .nil))) (by decide +kernel)
private theorem row5993 : Covered 5993 5994 :=
  one (certified_pair (j:=5993) (d:=639) p574943843 p574945121 (by decide +kernel))
private theorem p435709 : Nat.Prime 435709 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (7, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p9585599 : Nat.Prime 9585599 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (435709, 1)]) (.cons p2 (.cons p11 (.cons p435709 .nil))) (by decide +kernel)
private theorem p575135941 : Nat.Prime 575135941 :=
  certified_prime (a:=19) (f:=[(2, 2), (3, 1), (5, 1), (9585599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9585599 .nil)))) (by decide +kernel)
private theorem p17761 : Nat.Prime 17761 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p575136703 : Nat.Prime 575136703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (257, 1), (17761, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 (.cons p17761 .nil))))) (by decide +kernel)
private theorem row5994 : Covered 5994 5995 :=
  one (certified_pair (j:=5994) (d:=381) p575135941 p575136703 (by decide +kernel))
private theorem p95633 : Nat.Prime 95633 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (139, 1)]) (.cons p2 (.cons p43 (.cons p139 .nil))) (by decide +kernel)
private theorem p71916017 : Nat.Prime 71916017 :=
  certified_prime (a:=3) (f:=[(2, 4), (47, 1), (95633, 1)]) (.cons p2 (.cons p47 (.cons p95633 .nil))) (by decide +kernel)
private theorem p575328137 : Nat.Prime 575328137 :=
  certified_prime (a:=3) (f:=[(2, 3), (71916017, 1)]) (.cons p2 (.cons p71916017 .nil)) (by decide +kernel)
private theorem p6203 : Nat.Prime 6203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p575328251 : Nat.Prime 575328251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (7, 1), (53, 1), (6203, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p6203 .nil))))) (by decide +kernel)
private theorem row5995 : Covered 5995 5996 :=
  one (certified_pair (j:=5995) (d:=57) p575328137 p575328251 (by decide +kernel))
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p182473 : Nat.Prime 182473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7603, 1)]) (.cons p2 (.cons p3 (.cons p7603 .nil))) (by decide +kernel)
private theorem p575519843 : Nat.Prime 575519843 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (83, 1), (182473, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p182473 .nil)))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p575520353 : Nat.Prime 575520353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (23, 1), (67, 1), (1061, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p67 (.cons p1061 .nil))))) (by decide +kernel)
private theorem row5996 : Covered 5996 5997 :=
  one (certified_pair (j:=5996) (d:=255) p575519843 p575520353 (by decide +kernel))
private theorem p10661327 : Nat.Prime 10661327 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (433, 1), (947, 1)]) (.cons p2 (.cons p13 (.cons p433 (.cons p947 .nil)))) (by decide +kernel)
private theorem p575711659 : Nat.Prime 575711659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (10661327, 1)]) (.cons p2 (.cons p3 (.cons p10661327 .nil))) (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p26683 : Nat.Prime 26683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4447, 1)]) (.cons p2 (.cons p3 (.cons p4447 .nil))) (by decide +kernel)
private theorem p575712409 : Nat.Prime 575712409 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (29, 1), (31, 1), (26683, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 (.cons p26683 .nil))))) (by decide +kernel)
private theorem row5997 : Covered 5997 5998 :=
  one (certified_pair (j:=5997) (d:=375) p575711659 p575712409 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p57590371 : Nat.Prime 57590371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (577, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p577 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p575903711 : Nat.Prime 575903711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (57590371, 1)]) (.cons p2 (.cons p5 (.cons p57590371 .nil))) (by decide +kernel)
private theorem p143976073 : Nat.Prime 143976073 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (19, 1), (71, 1), (4447, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 (.cons p4447 .nil))))) (by decide +kernel)
private theorem p575904293 : Nat.Prime 575904293 :=
  certified_prime (a:=2) (f:=[(2, 2), (143976073, 1)]) (.cons p2 (.cons p143976073 .nil)) (by decide +kernel)
private theorem row5998 : Covered 5998 5999 :=
  one (certified_pair (j:=5998) (d:=291) p575903711 p575904293 (by decide +kernel))
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p63671 : Nat.Prime 63671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (6367, 1)]) (.cons p2 (.cons p5 (.cons p6367 .nil))) (by decide +kernel)
private theorem p764053 : Nat.Prime 764053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (63671, 1)]) (.cons p2 (.cons p3 (.cons p63671 .nil))) (by decide +kernel)
private theorem p576095963 : Nat.Prime 576095963 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (764053, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p764053 .nil)))) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p576096041 : Nat.Prime 576096041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (241, 1), (4597, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p241 (.cons p4597 .nil))))) (by decide +kernel)
private theorem row5999 : Covered 5999 6000 :=
  one (certified_pair (j:=5999) (d:=39) p576095963 p576096041 (by decide +kernel))
private theorem p1655999 : Nat.Prime 1655999 :=
  certified_prime (a:=7) (f:=[(2, 1), (47, 1), (79, 1), (223, 1)]) (.cons p2 (.cons p47 (.cons p79 (.cons p223 .nil)))) (by decide +kernel)
private theorem p3311999 : Nat.Prime 3311999 :=
  certified_prime (a:=11) (f:=[(2, 1), (1655999, 1)]) (.cons p2 (.cons p1655999 .nil)) (by decide +kernel)
private theorem p576287827 : Nat.Prime 576287827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (3311999, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p3311999 .nil)))) (by decide +kernel)
private theorem p11489 : Nat.Prime 11489 :=
  certified_prime (a:=3) (f:=[(2, 5), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p576288241 : Nat.Prime 576288241 :=
  certified_prime (a:=43) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (19, 1), (11489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p11489 .nil)))))) (by decide +kernel)
private theorem row6000 : Covered 6000 6001 :=
  one (certified_pair (j:=6000) (d:=207) p576287827 p576288241 (by decide +kernel))
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p113749 : Nat.Prime 113749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (9479, 1)]) (.cons p2 (.cons p3 (.cons p9479 .nil))) (by decide +kernel)
private theorem p576479933 : Nat.Prime 576479933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (181, 1), (113749, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p113749 .nil)))) (by decide +kernel)
private theorem p2693833 : Nat.Prime 2693833 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (107, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p1049 .nil)))) (by decide +kernel)
private theorem p576480263 : Nat.Prime 576480263 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (2693833, 1)]) (.cons p2 (.cons p107 (.cons p2693833 .nil))) (by decide +kernel)
private theorem row6001 : Covered 6001 6002 :=
  one (certified_pair (j:=6001) (d:=165) p576479933 p576480263 (by decide +kernel))
private theorem p292727 : Nat.Prime 292727 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (29, 1), (103, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p103 .nil)))) (by decide +kernel)
private theorem p576672191 : Nat.Prime 576672191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (197, 1), (292727, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p292727 .nil)))) (by decide +kernel)
private theorem p12007 : Nat.Prime 12007 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p576672197 : Nat.Prime 576672197 :=
  certified_prime (a:=2) (f:=[(2, 2), (12007, 2)]) (.cons p2 (.cons p12007 .nil)) (by decide +kernel)
private theorem row6002 : Covered 6002 6003 :=
  one (certified_pair (j:=6002) (d:=3) p576672191 p576672197 (by decide +kernel))
private theorem p576864283 : Nat.Prime 576864283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 2), (229, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p229 (.cons p1163 .nil))))) (by decide +kernel)
private theorem p1602401 : Nat.Prime 1602401 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 2), (2003, 1)]) (.cons p2 (.cons p5 (.cons p2003 .nil))) (by decide +kernel)
private theorem p576864361 : Nat.Prime 576864361 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (1602401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1602401 .nil)))) (by decide +kernel)
private theorem row6003 : Covered 6003 6004 :=
  one (certified_pair (j:=6003) (d:=39) p576864283 p576864361 (by decide +kernel))
private theorem p577056251 : Nat.Prime 577056251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 5), (127, 1), (727, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p727 .nil)))) (by decide +kernel)
private theorem p111487 : Nat.Prime 111487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p577056713 : Nat.Prime 577056713 :=
  certified_prime (a:=3) (f:=[(2, 3), (647, 1), (111487, 1)]) (.cons p2 (.cons p647 (.cons p111487 .nil))) (by decide +kernel)
private theorem row6004 : Covered 6004 6005 :=
  one (certified_pair (j:=6004) (d:=231) p577056251 p577056713 (by decide +kernel))
private theorem p335609 : Nat.Prime 335609 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (461, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p461 .nil)))) (by decide +kernel)
private theorem p671219 : Nat.Prime 671219 :=
  certified_prime (a:=2) (f:=[(2, 1), (335609, 1)]) (.cons p2 (.cons p335609 .nil)) (by decide +kernel)
private theorem p577248341 : Nat.Prime 577248341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (671219, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p671219 .nil)))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p577249007 : Nat.Prime 577249007 :=
  certified_prime (a:=5) (f:=[(2, 1), (197, 1), (809, 1), (1811, 1)]) (.cons p2 (.cons p197 (.cons p809 (.cons p1811 .nil)))) (by decide +kernel)
private theorem row6005 : Covered 6005 6006 :=
  one (certified_pair (j:=6005) (d:=333) p577248341 p577249007 (by decide +kernel))
private theorem p577440793 : Nat.Prime 577440793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (599, 1), (4463, 1)]) (.cons p2 (.cons p3 (.cons p599 (.cons p4463 .nil)))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p54713 : Nat.Prime 54713 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (977, 1)]) (.cons p2 (.cons p7 (.cons p977 .nil))) (by decide +kernel)
private theorem p577441003 : Nat.Prime 577441003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1759, 1), (54713, 1)]) (.cons p2 (.cons p3 (.cons p1759 (.cons p54713 .nil)))) (by decide +kernel)
private theorem row6006 : Covered 6006 6007 :=
  one (certified_pair (j:=6006) (d:=105) p577440793 p577441003 (by decide +kernel))
private theorem p1146097 : Nat.Prime 1146097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (7, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 .nil)))) (by decide +kernel)
private theorem p20629747 : Nat.Prime 20629747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1146097, 1)]) (.cons p2 (.cons p3 (.cons p1146097 .nil))) (by decide +kernel)
private theorem p577632917 : Nat.Prime 577632917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (20629747, 1)]) (.cons p2 (.cons p7 (.cons p20629747 .nil))) (by decide +kernel)
private theorem p165511 : Nat.Prime 165511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p613 .nil)))) (by decide +kernel)
private theorem p577633391 : Nat.Prime 577633391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (349, 1), (165511, 1)]) (.cons p2 (.cons p5 (.cons p349 (.cons p165511 .nil)))) (by decide +kernel)
private theorem row6007 : Covered 6007 6008 :=
  one (certified_pair (j:=6007) (d:=237) p577632917 p577633391 (by decide +kernel))
private theorem p57041 : Nat.Prime 57041 :=
  certified_prime (a:=11) (f:=[(2, 4), (5, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p577825331 : Nat.Prime 577825331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1013, 1), (57041, 1)]) (.cons p2 (.cons p5 (.cons p1013 (.cons p57041 .nil)))) (by decide +kernel)
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p9187 : Nat.Prime 9187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p1531 .nil))) (by decide +kernel)
private theorem p577825553 : Nat.Prime 577825553 :=
  certified_prime (a:=3) (f:=[(2, 4), (3931, 1), (9187, 1)]) (.cons p2 (.cons p3931 (.cons p9187 .nil))) (by decide +kernel)
private theorem row6008 : Covered 6008 6009 :=
  one (certified_pair (j:=6008) (d:=111) p577825331 p577825553 (by decide +kernel))
private theorem p578017621 : Nat.Prime 578017621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (19, 1), (89, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p89 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p1251121 : Nat.Prime 1251121 :=
  certified_prime (a:=34) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p401 .nil))))) (by decide +kernel)
private theorem p578017903 : Nat.Prime 578017903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (1251121, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1251121 .nil))))) (by decide +kernel)
private theorem row6009 : Covered 6009 6010 :=
  one (certified_pair (j:=6009) (d:=141) p578017621 p578017903 (by decide +kernel))
private theorem p133351 : Nat.Prime 133351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p127 .nil))))) (by decide +kernel)
private theorem p578209937 : Nat.Prime 578209937 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1), (133351, 1)]) (.cons p2 (.cons p271 (.cons p133351 .nil))) (by decide +kernel)
private theorem p578210291 : Nat.Prime 578210291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (17, 1), (41, 1), (1693, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p41 (.cons p1693 .nil)))))) (by decide +kernel)
private theorem row6010 : Covered 6010 6011 :=
  one (certified_pair (j:=6010) (d:=177) p578209937 p578210291 (by decide +kernel))
private theorem p288049 : Nat.Prime 288049 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p353 .nil)))) (by decide +kernel)
private theorem p578402393 : Nat.Prime 578402393 :=
  certified_prime (a:=3) (f:=[(2, 3), (251, 1), (288049, 1)]) (.cons p2 (.cons p251 (.cons p288049 .nil))) (by decide +kernel)
private theorem p119653 : Nat.Prime 119653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p578402603 : Nat.Prime 578402603 :=
  certified_prime (a:=2) (f:=[(2, 1), (2417, 1), (119653, 1)]) (.cons p2 (.cons p2417 (.cons p119653 .nil))) (by decide +kernel)
private theorem row6011 : Covered 6011 6012 :=
  one (certified_pair (j:=6011) (d:=105) p578402393 p578402603 (by decide +kernel))
private theorem p1339339 : Nat.Prime 1339339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p223 .nil)))))) (by decide +kernel)
private theorem p578594449 : Nat.Prime 578594449 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (1339339, 1)]) (.cons p2 (.cons p3 (.cons p1339339 .nil))) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p39089 : Nat.Prime 39089 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p349 .nil))) (by decide +kernel)
private theorem p578595379 : Nat.Prime 578595379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2467, 1), (39089, 1)]) (.cons p2 (.cons p3 (.cons p2467 (.cons p39089 .nil)))) (by decide +kernel)
private theorem row6012 : Covered 6012 6013 :=
  one (certified_pair (j:=6012) (d:=465) p578594449 p578595379 (by decide +kernel))
private theorem p279337 : Nat.Prime 279337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p113 .nil)))) (by decide +kernel)
private theorem p1117349 : Nat.Prime 1117349 :=
  certified_prime (a:=2) (f:=[(2, 2), (279337, 1)]) (.cons p2 (.cons p279337 .nil)) (by decide +kernel)
private theorem p578786783 : Nat.Prime 578786783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (1117349, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p1117349 .nil)))) (by decide +kernel)
private theorem p64453 : Nat.Prime 64453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p131 .nil)))) (by decide +kernel)
private theorem p578787941 : Nat.Prime 578787941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (449, 1), (64453, 1)]) (.cons p2 (.cons p5 (.cons p449 (.cons p64453 .nil)))) (by decide +kernel)
private theorem row6013 : Covered 6013 6014 :=
  one (certified_pair (j:=6013) (d:=579) p578786783 p578787941 (by decide +kernel))
private theorem p482483 : Nat.Prime 482483 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p241 .nil))))) (by decide +kernel)
private theorem p14474491 : Nat.Prime 14474491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (482483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p482483 .nil)))) (by decide +kernel)
private theorem p578979641 : Nat.Prime 578979641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (14474491, 1)]) (.cons p2 (.cons p5 (.cons p14474491 .nil))) (by decide +kernel)
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p627961 : Nat.Prime 627961 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (5233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5233 .nil)))) (by decide +kernel)
private theorem p578980043 : Nat.Prime 578980043 :=
  certified_prime (a:=2) (f:=[(2, 1), (461, 1), (627961, 1)]) (.cons p2 (.cons p461 (.cons p627961 .nil))) (by decide +kernel)
private theorem row6014 : Covered 6014 6015 :=
  one (certified_pair (j:=6014) (d:=201) p578979641 p578980043 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p579172351 : Nat.Prime 579172351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (769, 1), (5021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p769 (.cons p5021 .nil))))) (by decide +kernel)
private theorem p579172357 : Nat.Prime 579172357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 2), (191, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p191 .nil)))) (by decide +kernel)
private theorem row6015 : Covered 6015 6016 :=
  one (certified_pair (j:=6015) (d:=3) p579172351 p579172357 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p579364769 : Nat.Prime 579364769 :=
  certified_prime (a:=3) (f:=[(2, 5), (41, 1), (107, 1), (4127, 1)]) (.cons p2 (.cons p41 (.cons p107 (.cons p4127 .nil)))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p317983 : Nat.Prime 317983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p113 .nil))))) (by decide +kernel)
private theorem p579365027 : Nat.Prime 579365027 :=
  certified_prime (a:=2) (f:=[(2, 1), (911, 1), (317983, 1)]) (.cons p2 (.cons p911 (.cons p317983 .nil))) (by decide +kernel)
private theorem row6016 : Covered 6016 6017 :=
  one (certified_pair (j:=6016) (d:=129) p579364769 p579365027 (by decide +kernel))
private theorem p82723 : Nat.Prime 82723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p811 .nil)))) (by decide +kernel)
private theorem p579557339 : Nat.Prime 579557339 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (113, 1), (82723, 1)]) (.cons p2 (.cons p31 (.cons p113 (.cons p82723 .nil)))) (by decide +kernel)
private theorem p579557609 : Nat.Prime 579557609 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (19, 1), (179, 2)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p179 .nil))))) (by decide +kernel)
private theorem row6017 : Covered 6017 6018 :=
  one (certified_pair (j:=6017) (d:=135) p579557339 p579557609 (by decide +kernel))
private theorem p579750001 : Nat.Prime 579750001 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 6), (773, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p773 .nil)))) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p96625027 : Nat.Prime 96625027 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (827, 1), (6491, 1)]) (.cons p2 (.cons p3 (.cons p827 (.cons p6491 .nil)))) (by decide +kernel)
private theorem p579750163 : Nat.Prime 579750163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (96625027, 1)]) (.cons p2 (.cons p3 (.cons p96625027 .nil))) (by decide +kernel)
private theorem row6018 : Covered 6018 6019 :=
  one (certified_pair (j:=6018) (d:=81) p579750001 p579750163 (by decide +kernel))
private theorem p3020533 : Nat.Prime 3020533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (6803, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p6803 .nil)))) (by decide +kernel)
private theorem p72492793 : Nat.Prime 72492793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3020533, 1)]) (.cons p2 (.cons p3 (.cons p3020533 .nil))) (by decide +kernel)
private theorem p289971173 : Nat.Prime 289971173 :=
  certified_prime (a:=2) (f:=[(2, 2), (72492793, 1)]) (.cons p2 (.cons p72492793 .nil)) (by decide +kernel)
private theorem p579942347 : Nat.Prime 579942347 :=
  certified_prime (a:=2) (f:=[(2, 1), (289971173, 1)]) (.cons p2 (.cons p289971173 .nil)) (by decide +kernel)
private theorem p1228693 : Nat.Prime 1228693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (19, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p317 .nil))))) (by decide +kernel)
private theorem p579943097 : Nat.Prime 579943097 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (1228693, 1)]) (.cons p2 (.cons p59 (.cons p1228693 .nil))) (by decide +kernel)
private theorem row6019 : Covered 6019 6020 :=
  one (certified_pair (j:=6019) (d:=375) p579942347 p579943097 (by decide +kernel))
private theorem p9239 : Nat.Prime 9239 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p31 (.cons p149 .nil))) (by decide +kernel)
private theorem p580135289 : Nat.Prime 580135289 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (167, 1), (9239, 1)]) (.cons p2 (.cons p47 (.cons p167 (.cons p9239 .nil)))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p594401 : Nat.Prime 594401 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (743, 1)]) (.cons p2 (.cons p5 (.cons p743 .nil))) (by decide +kernel)
private theorem p4755209 : Nat.Prime 4755209 :=
  certified_prime (a:=3) (f:=[(2, 3), (594401, 1)]) (.cons p2 (.cons p594401 .nil)) (by decide +kernel)
private theorem p580135499 : Nat.Prime 580135499 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (4755209, 1)]) (.cons p2 (.cons p61 (.cons p4755209 .nil))) (by decide +kernel)
private theorem row6020 : Covered 6020 6021 :=
  one (certified_pair (j:=6020) (d:=105) p580135289 p580135499 (by decide +kernel))
private theorem p7043 : Nat.Prime 7043 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (503, 1)]) (.cons p2 (.cons p7 (.cons p503 .nil))) (by decide +kernel)
private theorem p14087 : Nat.Prime 14087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7043, 1)]) (.cons p2 (.cons p7043 .nil)) (by decide +kernel)
private theorem p580328053 : Nat.Prime 580328053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (3433, 1), (14087, 1)]) (.cons p2 (.cons p3 (.cons p3433 (.cons p14087 .nil)))) (by decide +kernel)
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p21701 : Nat.Prime 21701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p580328143 : Nat.Prime 580328143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (4457, 1), (21701, 1)]) (.cons p2 (.cons p3 (.cons p4457 (.cons p21701 .nil)))) (by decide +kernel)
private theorem row6021 : Covered 6021 6022 :=
  one (certified_pair (j:=6021) (d:=45) p580328053 p580328143 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p580520609 : Nat.Prime 580520609 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (509, 1), (1229, 1)]) (.cons p2 (.cons p29 (.cons p509 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p580521059 : Nat.Prime 580521059 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (167, 1), (5813, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p167 (.cons p5813 .nil))))) (by decide +kernel)
private theorem row6022 : Covered 6022 6023 :=
  one (certified_pair (j:=6022) (d:=225) p580520609 p580521059 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p47297 : Nat.Prime 47297 :=
  certified_prime (a:=3) (f:=[(2, 6), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p580712567 : Nat.Prime 580712567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (877, 1), (47297, 1)]) (.cons p2 (.cons p7 (.cons p877 (.cons p47297 .nil)))) (by decide +kernel)
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p580714637 : Nat.Prime 580714637 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (199, 1), (4217, 1)]) (.cons p2 (.cons p173 (.cons p199 (.cons p4217 .nil)))) (by decide +kernel)
private theorem row6023 : Covered 6023 6024 :=
  one (certified_pair (j:=6023) (d:=1035) p580712567 p580714637 (by decide +kernel))
private theorem p4034071 : Nat.Prime 4034071 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 3), (5, 1), (67, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p223 .nil))))) (by decide +kernel)
private theorem p48408853 : Nat.Prime 48408853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4034071, 1)]) (.cons p2 (.cons p3 (.cons p4034071 .nil))) (by decide +kernel)
private theorem p580906237 : Nat.Prime 580906237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (48408853, 1)]) (.cons p2 (.cons p3 (.cons p48408853 .nil))) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p580906567 : Nat.Prime 580906567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 7), (59, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p2251 .nil)))) (by decide +kernel)
private theorem row6024 : Covered 6024 6025 :=
  one (certified_pair (j:=6024) (d:=165) p580906237 p580906567 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p581098961 : Nat.Prime 581098961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (349, 1), (1601, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p349 (.cons p1601 .nil))))) (by decide +kernel)
private theorem p17923 : Nat.Prime 17923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p103 .nil)))) (by decide +kernel)
private theorem p581099507 : Nat.Prime 581099507 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (43, 1), (17923, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p43 (.cons p17923 .nil))))) (by decide +kernel)
private theorem row6025 : Covered 6025 6026 :=
  one (certified_pair (j:=6025) (d:=273) p581098961 p581099507 (by decide +kernel))
private theorem p22037 : Nat.Prime 22037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (787, 1)]) (.cons p2 (.cons p7 (.cons p787 .nil))) (by decide +kernel)
private theorem p581291987 : Nat.Prime 581291987 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (109, 1), (22037, 1)]) (.cons p2 (.cons p11 (.cons p109 (.cons p22037 .nil)))) (by decide +kernel)
private theorem p40867 : Nat.Prime 40867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p581292209 : Nat.Prime 581292209 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (127, 1), (40867, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p40867 .nil)))) (by decide +kernel)
private theorem row6026 : Covered 6026 6027 :=
  one (certified_pair (j:=6026) (d:=111) p581291987 p581292209 (by decide +kernel))
private theorem p117757 : Nat.Prime 117757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (3271, 1)]) (.cons p2 (.cons p3 (.cons p3271 .nil))) (by decide +kernel)
private theorem p581484067 : Nat.Prime 581484067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (823, 1), (117757, 1)]) (.cons p2 (.cons p3 (.cons p823 (.cons p117757 .nil)))) (by decide +kernel)
private theorem p581485921 : Nat.Prime 581485921 :=
  certified_prime (a:=29) (f:=[(2, 5), (3, 1), (5, 1), (383, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 (.cons p3163 .nil))))) (by decide +kernel)
private theorem row6027 : Covered 6027 6028 :=
  one (certified_pair (j:=6027) (d:=927) p581484067 p581485921 (by decide +kernel))
private theorem p9694627 : Nat.Prime 9694627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1091, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p1091 (.cons p1481 .nil)))) (by decide +kernel)
private theorem p58167763 : Nat.Prime 58167763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9694627, 1)]) (.cons p2 (.cons p3 (.cons p9694627 .nil))) (by decide +kernel)
private theorem p581677631 : Nat.Prime 581677631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (58167763, 1)]) (.cons p2 (.cons p5 (.cons p58167763 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p220667 : Nat.Prime 220667 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (5807, 1)]) (.cons p2 (.cons p19 (.cons p5807 .nil))) (by decide +kernel)
private theorem p581678213 : Nat.Prime 581678213 :=
  certified_prime (a:=2) (f:=[(2, 2), (659, 1), (220667, 1)]) (.cons p2 (.cons p659 (.cons p220667 .nil))) (by decide +kernel)
private theorem row6028 : Covered 6028 6029 :=
  one (certified_pair (j:=6028) (d:=291) p581677631 p581678213 (by decide +kernel))
private theorem p12743 : Nat.Prime 12743 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (277, 1)]) (.cons p2 (.cons p23 (.cons p277 .nil))) (by decide +kernel)
private theorem p581870867 : Nat.Prime 581870867 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (79, 1), (12743, 1)]) (.cons p2 (.cons p17 (.cons p79 (.cons p12743 .nil)))) (by decide +kernel)
private theorem p18583 : Nat.Prime 18583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p163 .nil)))) (by decide +kernel)
private theorem p581870897 : Nat.Prime 581870897 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (103, 1), (18583, 1)]) (.cons p2 (.cons p19 (.cons p103 (.cons p18583 .nil)))) (by decide +kernel)
private theorem row6029 : Covered 6029 6030 :=
  one (certified_pair (j:=6029) (d:=15) p581870867 p581870897 (by decide +kernel))
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p3233687 : Nat.Prime 3233687 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (43, 1), (1979, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p1979 .nil)))) (by decide +kernel)
private theorem p97010611 : Nat.Prime 97010611 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (3233687, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3233687 .nil)))) (by decide +kernel)
private theorem p582063667 : Nat.Prime 582063667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97010611, 1)]) (.cons p2 (.cons p3 (.cons p97010611 .nil))) (by decide +kernel)
private theorem p582064081 : Nat.Prime 582064081 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (197, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p197 (.cons p947 .nil)))))) (by decide +kernel)
private theorem row6030 : Covered 6030 6031 :=
  one (certified_pair (j:=6030) (d:=207) p582063667 p582064081 (by decide +kernel))
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p17041 : Nat.Prime 17041 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p582256889 : Nat.Prime 582256889 :=
  certified_prime (a:=3) (f:=[(2, 3), (4271, 1), (17041, 1)]) (.cons p2 (.cons p4271 (.cons p17041 .nil))) (by decide +kernel)
private theorem p582256907 : Nat.Prime 582256907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 4), (11, 1), (73, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p73 (.cons p151 .nil))))) (by decide +kernel)
private theorem row6031 : Covered 6031 6032 :=
  one (certified_pair (j:=6031) (d:=9) p582256889 p582256907 (by decide +kernel))
private theorem p582449687 : Nat.Prime 582449687 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (113, 1), (127, 1), (223, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p113 (.cons p127 (.cons p223 .nil)))))) (by decide +kernel)
private theorem p582450221 : Nat.Prime 582450221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (107, 1), (109, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p107 (.cons p109 (.cons p227 .nil)))))) (by decide +kernel)
private theorem row6032 : Covered 6032 6033 :=
  one (certified_pair (j:=6032) (d:=267) p582449687 p582450221 (by decide +kernel))
private theorem p582642871 : Nat.Prime 582642871 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (1051, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1051 (.cons p1087 .nil)))))) (by decide +kernel)
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p15173 : Nat.Prime 15173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3793, 1)]) (.cons p2 (.cons p3793 .nil)) (by decide +kernel)
private theorem p48553601 : Nat.Prime 48553601 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 2), (15173, 1)]) (.cons p2 (.cons p5 (.cons p15173 .nil))) (by decide +kernel)
private theorem p582643213 : Nat.Prime 582643213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (48553601, 1)]) (.cons p2 (.cons p3 (.cons p48553601 .nil))) (by decide +kernel)
private theorem row6033 : Covered 6033 6034 :=
  one (certified_pair (j:=6033) (d:=171) p582642871 p582643213 (by decide +kernel))
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p737767 : Nat.Prime 737767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2411 .nil)))) (by decide +kernel)
private theorem p582835931 : Nat.Prime 582835931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (737767, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p737767 .nil)))) (by decide +kernel)
private theorem p39043 : Nat.Prime 39043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p234259 : Nat.Prime 234259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (39043, 1)]) (.cons p2 (.cons p3 (.cons p39043 .nil))) (by decide +kernel)
private theorem p582836393 : Nat.Prime 582836393 :=
  certified_prime (a:=3) (f:=[(2, 3), (311, 1), (234259, 1)]) (.cons p2 (.cons p311 (.cons p234259 .nil))) (by decide +kernel)
private theorem row6034 : Covered 6034 6035 :=
  one (certified_pair (j:=6034) (d:=231) p582835931 p582836393 (by decide +kernel))
private theorem p1008701 : Nat.Prime 1008701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p131 .nil))))) (by decide +kernel)
private theorem p583029179 : Nat.Prime 583029179 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (1008701, 1)]) (.cons p2 (.cons p17 (.cons p1008701 .nil))) (by decide +kernel)
private theorem p72878681 : Nat.Prime 72878681 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 2), (19, 2), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p103 .nil))))) (by decide +kernel)
private theorem p583029449 : Nat.Prime 583029449 :=
  certified_prime (a:=3) (f:=[(2, 3), (72878681, 1)]) (.cons p2 (.cons p72878681 .nil)) (by decide +kernel)
private theorem row6035 : Covered 6035 6036 :=
  one (certified_pair (j:=6035) (d:=135) p583029179 p583029449 (by decide +kernel))
private theorem p48601841 : Nat.Prime 48601841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (59, 1), (1471, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p1471 .nil))))) (by decide +kernel)
private theorem p583222093 : Nat.Prime 583222093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (48601841, 1)]) (.cons p2 (.cons p3 (.cons p48601841 .nil))) (by decide +kernel)
private theorem p522601 : Nat.Prime 522601 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 2), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p67 .nil))))) (by decide +kernel)
private theorem p3135607 : Nat.Prime 3135607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (522601, 1)]) (.cons p2 (.cons p3 (.cons p522601 .nil))) (by decide +kernel)
private theorem p583222903 : Nat.Prime 583222903 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (3135607, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p3135607 .nil)))) (by decide +kernel)
private theorem row6036 : Covered 6036 6037 :=
  one (certified_pair (j:=6036) (d:=405) p583222093 p583222903 (by decide +kernel))
private theorem p5503921 : Nat.Prime 5503921 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p583415627 : Nat.Prime 583415627 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (5503921, 1)]) (.cons p2 (.cons p53 (.cons p5503921 .nil))) (by decide +kernel)
private theorem p583415801 : Nat.Prime 583415801 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (11, 1), (509, 1), (521, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p509 (.cons p521 .nil))))) (by decide +kernel)
private theorem row6037 : Covered 6037 6038 :=
  one (certified_pair (j:=6037) (d:=87) p583415627 p583415801 (by decide +kernel))
private theorem p10369 : Nat.Prime 10369 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p14071 : Nat.Prime 14071 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 .nil))))) (by decide +kernel)
private theorem p583608797 : Nat.Prime 583608797 :=
  certified_prime (a:=2) (f:=[(2, 2), (10369, 1), (14071, 1)]) (.cons p2 (.cons p10369 (.cons p14071 .nil))) (by decide +kernel)
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p202361 : Nat.Prime 202361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (5059, 1)]) (.cons p2 (.cons p5 (.cons p5059 .nil))) (by decide +kernel)
private theorem p291804563 : Nat.Prime 291804563 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (103, 1), (202361, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p202361 .nil)))) (by decide +kernel)
private theorem p583609127 : Nat.Prime 583609127 :=
  certified_prime (a:=5) (f:=[(2, 1), (291804563, 1)]) (.cons p2 (.cons p291804563 .nil)) (by decide +kernel)
private theorem row6038 : Covered 6038 6039 :=
  one (certified_pair (j:=6038) (d:=165) p583608797 p583609127 (by decide +kernel))
private theorem p103511 : Nat.Prime 103511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (941, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p941 .nil)))) (by decide +kernel)
private theorem p48650171 : Nat.Prime 48650171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (103511, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p103511 .nil)))) (by decide +kernel)
private theorem p583802053 : Nat.Prime 583802053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (48650171, 1)]) (.cons p2 (.cons p3 (.cons p48650171 .nil))) (by decide +kernel)
private theorem p583802431 : Nat.Prime 583802431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (163, 1), (277, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p277 (.cons p431 .nil)))))) (by decide +kernel)
private theorem row6039 : Covered 6039 6040 :=
  one (certified_pair (j:=6039) (d:=189) p583802053 p583802431 (by decide +kernel))
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p4492273 : Nat.Prime 4492273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (31, 1), (3019, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p3019 .nil)))) (by decide +kernel)
private theorem p583995491 : Nat.Prime 583995491 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (4492273, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p4492273 .nil)))) (by decide +kernel)
private theorem p4261 : Nat.Prime 4261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p4283 : Nat.Prime 4283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2141, 1)]) (.cons p2 (.cons p2141 .nil)) (by decide +kernel)
private theorem p583995617 : Nat.Prime 583995617 :=
  certified_prime (a:=3) (f:=[(2, 5), (4261, 1), (4283, 1)]) (.cons p2 (.cons p4261 (.cons p4283 .nil))) (by decide +kernel)
private theorem row6040 : Covered 6040 6041 :=
  one (certified_pair (j:=6040) (d:=63) p583995491 p583995617 (by decide +kernel))
private theorem p61031 : Nat.Prime 61031 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (17, 1), (359, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p359 .nil)))) (by decide +kernel)
private theorem p584188733 : Nat.Prime 584188733 :=
  certified_prime (a:=2) (f:=[(2, 2), (2393, 1), (61031, 1)]) (.cons p2 (.cons p2393 (.cons p61031 .nil))) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p26171 : Nat.Prime 26171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2617, 1)]) (.cons p2 (.cons p5 (.cons p2617 .nil))) (by decide +kernel)
private theorem p584189063 : Nat.Prime 584189063 :=
  certified_prime (a:=5) (f:=[(2, 1), (11161, 1), (26171, 1)]) (.cons p2 (.cons p11161 (.cons p26171 .nil))) (by decide +kernel)
private theorem row6041 : Covered 6041 6042 :=
  one (certified_pair (j:=6041) (d:=165) p584188733 p584189063 (by decide +kernel))
private theorem p4058209 : Nat.Prime 4058209 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 3), (7, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p61 .nil))))) (by decide +kernel)
private theorem p48698509 : Nat.Prime 48698509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4058209, 1)]) (.cons p2 (.cons p3 (.cons p4058209 .nil))) (by decide +kernel)
private theorem p584382109 : Nat.Prime 584382109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (48698509, 1)]) (.cons p2 (.cons p3 (.cons p48698509 .nil))) (by decide +kernel)
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p584382439 : Nat.Prime 584382439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (113, 1), (3547, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p3547 .nil)))) (by decide +kernel)
private theorem row6042 : Covered 6042 6043 :=
  one (certified_pair (j:=6042) (d:=165) p584382109 p584382439 (by decide +kernel))
private theorem p126641 : Nat.Prime 126641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1583, 1)]) (.cons p2 (.cons p5 (.cons p1583 .nil))) (by decide +kernel)
private theorem p584574857 : Nat.Prime 584574857 :=
  certified_prime (a:=3) (f:=[(2, 3), (577, 1), (126641, 1)]) (.cons p2 (.cons p577 (.cons p126641 .nil))) (by decide +kernel)
private theorem p584576507 : Nat.Prime 584576507 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 2), (307, 1), (431, 1)]) (.cons p2 (.cons p47 (.cons p307 (.cons p431 .nil)))) (by decide +kernel)
private theorem row6043 : Covered 6043 6044 :=
  one (certified_pair (j:=6043) (d:=825) p584574857 p584576507 (by decide +kernel))
private theorem p12553 : Nat.Prime 12553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p146192239 : Nat.Prime 146192239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (647, 1), (12553, 1)]) (.cons p2 (.cons p3 (.cons p647 (.cons p12553 .nil)))) (by decide +kernel)
private theorem p584768957 : Nat.Prime 584768957 :=
  certified_prime (a:=2) (f:=[(2, 2), (146192239, 1)]) (.cons p2 (.cons p146192239 .nil)) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p93683 : Nat.Prime 93683 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (1511, 1)]) (.cons p2 (.cons p31 (.cons p1511 .nil))) (by decide +kernel)
private theorem p584769287 : Nat.Prime 584769287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3121, 1), (93683, 1)]) (.cons p2 (.cons p3121 (.cons p93683 .nil))) (by decide +kernel)
private theorem row6044 : Covered 6044 6045 :=
  one (certified_pair (j:=6044) (d:=165) p584768957 p584769287 (by decide +kernel))
private theorem p601813 : Nat.Prime 601813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (73, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p229 .nil)))) (by decide +kernel)
private theorem p584962237 : Nat.Prime 584962237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (601813, 1)]) (.cons p2 (.cons p3 (.cons p601813 .nil))) (by decide +kernel)
private theorem p27271 : Nat.Prime 27271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p584962951 : Nat.Prime 584962951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (13, 1), (27271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p27271 .nil)))))) (by decide +kernel)
private theorem row6045 : Covered 6045 6046 :=
  one (certified_pair (j:=6045) (d:=357) p584962237 p584962951 (by decide +kernel))
private theorem p6163 : Nat.Prime 6163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p36979 : Nat.Prime 36979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6163, 1)]) (.cons p2 (.cons p3 (.cons p6163 .nil))) (by decide +kernel)
private theorem p292577849 : Nat.Prime 292577849 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (43, 1), (36979, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p36979 .nil)))) (by decide +kernel)
private theorem p585155699 : Nat.Prime 585155699 :=
  certified_prime (a:=2) (f:=[(2, 1), (292577849, 1)]) (.cons p2 (.cons p292577849 .nil)) (by decide +kernel)
private theorem p1179751 : Nat.Prime 1179751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (11, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p585156497 : Nat.Prime 585156497 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (1179751, 1)]) (.cons p2 (.cons p31 (.cons p1179751 .nil))) (by decide +kernel)
private theorem row6046 : Covered 6046 6047 :=
  one (certified_pair (j:=6046) (d:=399) p585155699 p585156497 (by decide +kernel))
private theorem p37217 : Nat.Prime 37217 :=
  certified_prime (a:=3) (f:=[(2, 5), (1163, 1)]) (.cons p2 (.cons p1163 .nil)) (by decide +kernel)
private theorem p585348977 : Nat.Prime 585348977 :=
  certified_prime (a:=3) (f:=[(2, 4), (983, 1), (37217, 1)]) (.cons p2 (.cons p983 (.cons p37217 .nil))) (by decide +kernel)
private theorem p25889 : Nat.Prime 25889 :=
  certified_prime (a:=3) (f:=[(2, 5), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p585350291 : Nat.Prime 585350291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (19, 1), (25889, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p19 (.cons p25889 .nil)))))) (by decide +kernel)
private theorem row6047 : Covered 6047 6048 :=
  one (certified_pair (j:=6047) (d:=657) p585348977 p585350291 (by decide +kernel))
private theorem p585542833 : Nat.Prime 585542833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (17, 1), (23, 1), (4457, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p23 (.cons p4457 .nil)))))) (by decide +kernel)
private theorem p98081 : Nat.Prime 98081 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p585543571 : Nat.Prime 585543571 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (199, 1), (98081, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 (.cons p98081 .nil))))) (by decide +kernel)
private theorem row6048 : Covered 6048 6049 :=
  one (certified_pair (j:=6048) (d:=369) p585542833 p585543571 (by decide +kernel))
private theorem p7707061 : Nat.Prime 7707061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (47, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p911 .nil))))) (by decide +kernel)
private theorem p585736637 : Nat.Prime 585736637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (7707061, 1)]) (.cons p2 (.cons p19 (.cons p7707061 .nil))) (by decide +kernel)
private theorem p953969 : Nat.Prime 953969 :=
  certified_prime (a:=3) (f:=[(2, 4), (109, 1), (547, 1)]) (.cons p2 (.cons p109 (.cons p547 .nil))) (by decide +kernel)
private theorem p585736967 : Nat.Prime 585736967 :=
  certified_prime (a:=5) (f:=[(2, 1), (307, 1), (953969, 1)]) (.cons p2 (.cons p307 (.cons p953969 .nil))) (by decide +kernel)
private theorem row6049 : Covered 6049 6050 :=
  one (certified_pair (j:=6049) (d:=165) p585736637 p585736967 (by decide +kernel))
private theorem p25343 : Nat.Prime 25343 :=
  certified_prime (a:=5) (f:=[(2, 1), (12671, 1)]) (.cons p2 (.cons p12671 .nil)) (by decide +kernel)
private theorem p585930161 : Nat.Prime 585930161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 2), (25343, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p25343 .nil)))) (by decide +kernel)
private theorem p292965353 : Nat.Prime 292965353 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (23, 1), (73, 1), (1283, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p73 (.cons p1283 .nil))))) (by decide +kernel)
private theorem p585930707 : Nat.Prime 585930707 :=
  certified_prime (a:=2) (f:=[(2, 1), (292965353, 1)]) (.cons p2 (.cons p292965353 .nil)) (by decide +kernel)
private theorem row6050 : Covered 6050 6051 :=
  one (certified_pair (j:=6050) (d:=273) p585930161 p585930707 (by decide +kernel))
private theorem p586123177 : Nat.Prime 586123177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 2), (71, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p71 (.cons p409 .nil))))) (by decide +kernel)
private theorem p17911 : Nat.Prime 17911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p107467 : Nat.Prime 107467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17911, 1)]) (.cons p2 (.cons p3 (.cons p17911 .nil))) (by decide +kernel)
private theorem p586125019 : Nat.Prime 586125019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (101, 1), (107467, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p107467 .nil)))) (by decide +kernel)
private theorem row6051 : Covered 6051 6052 :=
  one (certified_pair (j:=6051) (d:=921) p586123177 p586125019 (by decide +kernel))
private theorem p172853 : Nat.Prime 172853 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (547, 1)]) (.cons p2 (.cons p79 (.cons p547 .nil))) (by decide +kernel)
private theorem p586317377 : Nat.Prime 586317377 :=
  certified_prime (a:=5) (f:=[(2, 6), (53, 1), (172853, 1)]) (.cons p2 (.cons p53 (.cons p172853 .nil))) (by decide +kernel)
private theorem p75169 : Nat.Prime 75169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p58631821 : Nat.Prime 58631821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (75169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p75169 .nil))))) (by decide +kernel)
private theorem p586318211 : Nat.Prime 586318211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (58631821, 1)]) (.cons p2 (.cons p5 (.cons p58631821 .nil))) (by decide +kernel)
private theorem row6052 : Covered 6052 6053 :=
  one (certified_pair (j:=6052) (d:=417) p586317377 p586318211 (by decide +kernel))
private theorem p146627801 : Nat.Prime 146627801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (11, 2), (73, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p73 (.cons p83 .nil))))) (by decide +kernel)
private theorem p293255603 : Nat.Prime 293255603 :=
  certified_prime (a:=2) (f:=[(2, 1), (146627801, 1)]) (.cons p2 (.cons p146627801 .nil)) (by decide +kernel)
private theorem p586511207 : Nat.Prime 586511207 :=
  certified_prime (a:=5) (f:=[(2, 1), (293255603, 1)]) (.cons p2 (.cons p293255603 .nil)) (by decide +kernel)
private theorem p115183 : Nat.Prime 115183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p586511837 : Nat.Prime 586511837 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (67, 1), (115183, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p115183 .nil)))) (by decide +kernel)
private theorem row6053 : Covered 6053 6054 :=
  one (certified_pair (j:=6053) (d:=315) p586511207 p586511837 (by decide +kernel))
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p586704721 : Nat.Prime 586704721 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (179, 1), (1951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p179 (.cons p1951 .nil)))))) (by decide +kernel)
private theorem p586705843 : Nat.Prime 586705843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (1063, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p1063 (.cons p3407 .nil)))) (by decide +kernel)
private theorem row6054 : Covered 6054 6055 :=
  one (certified_pair (j:=6054) (d:=561) p586704721 p586705843 (by decide +kernel))
private theorem p12973 : Nat.Prime 12973 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1686491 : Nat.Prime 1686491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (12973, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p12973 .nil)))) (by decide +kernel)
private theorem p10118947 : Nat.Prime 10118947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1686491, 1)]) (.cons p2 (.cons p3 (.cons p1686491 .nil))) (by decide +kernel)
private theorem p586898927 : Nat.Prime 586898927 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (10118947, 1)]) (.cons p2 (.cons p29 (.cons p10118947 .nil))) (by decide +kernel)
private theorem p91703 : Nat.Prime 91703 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (3527, 1)]) (.cons p2 (.cons p13 (.cons p3527 .nil))) (by decide +kernel)
private theorem p29344961 : Nat.Prime 29344961 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (91703, 1)]) (.cons p2 (.cons p5 (.cons p91703 .nil))) (by decide +kernel)
private theorem p586899221 : Nat.Prime 586899221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29344961, 1)]) (.cons p2 (.cons p5 (.cons p29344961 .nil))) (by decide +kernel)
private theorem row6055 : Covered 6055 6056 :=
  one (certified_pair (j:=6055) (d:=147) p586898927 p586899221 (by decide +kernel))
private theorem p10122289 : Nat.Prime 10122289 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 1), (11, 1), (19, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p1009 .nil))))) (by decide +kernel)
private theorem p587092763 : Nat.Prime 587092763 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (10122289, 1)]) (.cons p2 (.cons p29 (.cons p10122289 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p3190723 : Nat.Prime 3190723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (313, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p1699 .nil)))) (by decide +kernel)
private theorem p587093033 : Nat.Prime 587093033 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (3190723, 1)]) (.cons p2 (.cons p23 (.cons p3190723 .nil))) (by decide +kernel)
private theorem row6056 : Covered 6056 6057 :=
  one (certified_pair (j:=6056) (d:=135) p587092763 p587093033 (by decide +kernel))
private theorem p112507 : Nat.Prime 112507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p587286541 : Nat.Prime 587286541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (29, 1), (112507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p112507 .nil))))) (by decide +kernel)
private theorem p699151 : Nat.Prime 699151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (59, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p79 .nil))))) (by decide +kernel)
private theorem p6991511 : Nat.Prime 6991511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (699151, 1)]) (.cons p2 (.cons p5 (.cons p699151 .nil))) (by decide +kernel)
private theorem p13983023 : Nat.Prime 13983023 :=
  certified_prime (a:=5) (f:=[(2, 1), (6991511, 1)]) (.cons p2 (.cons p6991511 .nil)) (by decide +kernel)
private theorem p587286967 : Nat.Prime 587286967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13983023, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13983023 .nil)))) (by decide +kernel)
private theorem row6057 : Covered 6057 6058 :=
  one (certified_pair (j:=6057) (d:=213) p587286541 p587286967 (by decide +kernel))
private theorem p6379 : Nat.Prime 6379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p73435049 : Nat.Prime 73435049 :=
  certified_prime (a:=3) (f:=[(2, 3), (1439, 1), (6379, 1)]) (.cons p2 (.cons p1439 (.cons p6379 .nil))) (by decide +kernel)
private theorem p587480393 : Nat.Prime 587480393 :=
  certified_prime (a:=3) (f:=[(2, 3), (73435049, 1)]) (.cons p2 (.cons p73435049 .nil)) (by decide +kernel)
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12763 : Nat.Prime 12763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (709, 1)]) (.cons p2 (.cons p3 (.cons p709 .nil))) (by decide +kernel)
private theorem p587480891 : Nat.Prime 587480891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4603, 1), (12763, 1)]) (.cons p2 (.cons p5 (.cons p4603 (.cons p12763 .nil)))) (by decide +kernel)
private theorem row6058 : Covered 6058 6059 :=
  one (certified_pair (j:=6058) (d:=249) p587480393 p587480891 (by decide +kernel))
private theorem p7069 : Nat.Prime 7069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p587674247 : Nat.Prime 587674247 :=
  certified_prime (a:=5) (f:=[(2, 1), (197, 1), (211, 1), (7069, 1)]) (.cons p2 (.cons p197 (.cons p211 (.cons p7069 .nil)))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p127423 : Nat.Prime 127423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7079, 1)]) (.cons p2 (.cons p3 (.cons p7079 .nil))) (by decide +kernel)
private theorem p587674877 : Nat.Prime 587674877 :=
  certified_prime (a:=2) (f:=[(2, 2), (1153, 1), (127423, 1)]) (.cons p2 (.cons p1153 (.cons p127423 .nil))) (by decide +kernel)
private theorem row6059 : Covered 6059 6060 :=
  one (certified_pair (j:=6059) (d:=315) p587674247 p587674877 (by decide +kernel))
private theorem p587868319 : Nat.Prime 587868319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (67, 1), (89, 1), (5477, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p89 (.cons p5477 .nil))))) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p95869 : Nat.Prime 95869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (2663, 1)]) (.cons p2 (.cons p3 (.cons p2663 .nil))) (by decide +kernel)
private theorem p587868709 : Nat.Prime 587868709 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (73, 1), (95869, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p95869 .nil))))) (by decide +kernel)
private theorem row6060 : Covered 6060 6061 :=
  one (certified_pair (j:=6060) (d:=195) p587868319 p587868709 (by decide +kernel))
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p588062357 : Nat.Prime 588062357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1733, 1), (12119, 1)]) (.cons p2 (.cons p7 (.cons p1733 (.cons p12119 .nil)))) (by decide +kernel)
private theorem p588062639 : Nat.Prime 588062639 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (103, 1), (173, 1), (569, 1)]) (.cons p2 (.cons p29 (.cons p103 (.cons p173 (.cons p569 .nil))))) (by decide +kernel)
private theorem row6061 : Covered 6061 6062 :=
  one (certified_pair (j:=6061) (d:=141) p588062357 p588062639 (by decide +kernel))
private theorem p82067 : Nat.Prime 82067 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (1109, 1)]) (.cons p2 (.cons p37 (.cons p1109 .nil))) (by decide +kernel)
private theorem p294128129 : Nat.Prime 294128129 :=
  certified_prime (a:=3) (f:=[(2, 9), (7, 1), (82067, 1)]) (.cons p2 (.cons p7 (.cons p82067 .nil))) (by decide +kernel)
private theorem p588256259 : Nat.Prime 588256259 :=
  certified_prime (a:=2) (f:=[(2, 1), (294128129, 1)]) (.cons p2 (.cons p294128129 .nil)) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p588256769 : Nat.Prime 588256769 :=
  certified_prime (a:=6) (f:=[(2, 9), (11, 1), (149, 1), (701, 1)]) (.cons p2 (.cons p11 (.cons p149 (.cons p701 .nil)))) (by decide +kernel)
private theorem row6062 : Covered 6062 6063 :=
  one (certified_pair (j:=6062) (d:=255) p588256259 p588256769 (by decide +kernel))
private theorem p7544237 : Nat.Prime 7544237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (61, 1), (631, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p631 .nil)))) (by decide +kernel)
private theorem p588450487 : Nat.Prime 588450487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (7544237, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p7544237 .nil)))) (by decide +kernel)
private theorem p5448617 : Nat.Prime 5448617 :=
  certified_prime (a:=5) (f:=[(2, 3), (43, 1), (47, 1), (337, 1)]) (.cons p2 (.cons p43 (.cons p47 (.cons p337 .nil)))) (by decide +kernel)
private theorem p588450637 : Nat.Prime 588450637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5448617, 1)]) (.cons p2 (.cons p3 (.cons p5448617 .nil))) (by decide +kernel)
private theorem row6063 : Covered 6063 6064 :=
  one (certified_pair (j:=6063) (d:=75) p588450487 p588450637 (by decide +kernel))
private theorem p21023 : Nat.Prime 21023 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p23 (.cons p457 .nil))) (by decide +kernel)
private theorem p1051151 : Nat.Prime 1051151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (21023, 1)]) (.cons p2 (.cons p5 (.cons p21023 .nil))) (by decide +kernel)
private theorem p588644561 : Nat.Prime 588644561 :=
  certified_prime (a:=11) (f:=[(2, 4), (5, 1), (7, 1), (1051151, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1051151 .nil)))) (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p588644723 : Nat.Prime 588644723 :=
  certified_prime (a:=2) (f:=[(2, 1), (179, 1), (743, 1), (2213, 1)]) (.cons p2 (.cons p179 (.cons p743 (.cons p2213 .nil)))) (by decide +kernel)
private theorem row6064 : Covered 6064 6065 :=
  one (certified_pair (j:=6064) (d:=81) p588644561 p588644723 (by decide +kernel))
private theorem p191929 : Nat.Prime 191929 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (11, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p727 .nil)))) (by decide +kernel)
private theorem p22647623 : Nat.Prime 22647623 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (191929, 1)]) (.cons p2 (.cons p59 (.cons p191929 .nil))) (by decide +kernel)
private theorem p588838199 : Nat.Prime 588838199 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (22647623, 1)]) (.cons p2 (.cons p13 (.cons p22647623 .nil))) (by decide +kernel)
private theorem p63617 : Nat.Prime 63617 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p1654043 : Nat.Prime 1654043 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (63617, 1)]) (.cons p2 (.cons p13 (.cons p63617 .nil))) (by decide +kernel)
private theorem p588839309 : Nat.Prime 588839309 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (1654043, 1)]) (.cons p2 (.cons p89 (.cons p1654043 .nil))) (by decide +kernel)
private theorem row6065 : Covered 6065 6066 :=
  one (certified_pair (j:=6065) (d:=555) p588838199 p588839309 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p589032853 : Nat.Prime 589032853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (1201, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1201 (.cons p1777 .nil))))) (by decide +kernel)
private theorem p98172157 : Nat.Prime 98172157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (733, 1), (11161, 1)]) (.cons p2 (.cons p3 (.cons p733 (.cons p11161 .nil)))) (by decide +kernel)
private theorem p589032943 : Nat.Prime 589032943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (98172157, 1)]) (.cons p2 (.cons p3 (.cons p98172157 .nil))) (by decide +kernel)
private theorem row6066 : Covered 6066 6067 :=
  one (certified_pair (j:=6066) (d:=45) p589032853 p589032943 (by decide +kernel))
private theorem p9433 : Nat.Prime 9433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p150929 : Nat.Prime 150929 :=
  certified_prime (a:=3) (f:=[(2, 4), (9433, 1)]) (.cons p2 (.cons p9433 .nil)) (by decide +kernel)
private theorem p294613409 : Nat.Prime 294613409 :=
  certified_prime (a:=3) (f:=[(2, 5), (61, 1), (150929, 1)]) (.cons p2 (.cons p61 (.cons p150929 .nil))) (by decide +kernel)
private theorem p589226819 : Nat.Prime 589226819 :=
  certified_prime (a:=2) (f:=[(2, 1), (294613409, 1)]) (.cons p2 (.cons p294613409 .nil)) (by decide +kernel)
private theorem p85247 : Nat.Prime 85247 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (6089, 1)]) (.cons p2 (.cons p7 (.cons p6089 .nil))) (by decide +kernel)
private theorem p9206677 : Nat.Prime 9206677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (85247, 1)]) (.cons p2 (.cons p3 (.cons p85247 .nil))) (by decide +kernel)
private theorem p589227329 : Nat.Prime 589227329 :=
  certified_prime (a:=3) (f:=[(2, 6), (9206677, 1)]) (.cons p2 (.cons p9206677 .nil)) (by decide +kernel)
private theorem row6067 : Covered 6067 6068 :=
  one (certified_pair (j:=6067) (d:=255) p589226819 p589227329 (by decide +kernel))
private theorem p5894209 : Nat.Prime 5894209 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 5), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p589420901 : Nat.Prime 589420901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (5894209, 1)]) (.cons p2 (.cons p5 (.cons p5894209 .nil))) (by decide +kernel)
private theorem p589421663 : Nat.Prime 589421663 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 2), (131, 1), (2341, 1)]) (.cons p2 (.cons p31 (.cons p131 (.cons p2341 .nil)))) (by decide +kernel)
private theorem row6068 : Covered 6068 6069 :=
  one (certified_pair (j:=6068) (d:=381) p589420901 p589421663 (by decide +kernel))
private theorem p161627 : Nat.Prime 161627 :=
  certified_prime (a:=2) (f:=[(2, 1), (211, 1), (383, 1)]) (.cons p2 (.cons p211 (.cons p383 .nil))) (by decide +kernel)
private theorem p6141827 : Nat.Prime 6141827 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (161627, 1)]) (.cons p2 (.cons p19 (.cons p161627 .nil))) (by decide +kernel)
private theorem p589615393 : Nat.Prime 589615393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (6141827, 1)]) (.cons p2 (.cons p3 (.cons p6141827 .nil))) (by decide +kernel)
private theorem p589615651 : Nat.Prime 589615651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 2), (7753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p7753 .nil))))) (by decide +kernel)
private theorem row6069 : Covered 6069 6070 :=
  one (certified_pair (j:=6069) (d:=129) p589615393 p589615651 (by decide +kernel))
private theorem p12547 : Nat.Prime 12547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p589809377 : Nat.Prime 589809377 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (113, 1), (12547, 1)]) (.cons p2 (.cons p13 (.cons p113 (.cons p12547 .nil)))) (by decide +kernel)
private theorem p589810211 : Nat.Prime 589810211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (613, 1), (8747, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p613 (.cons p8747 .nil))))) (by decide +kernel)
private theorem row6070 : Covered 6070 6071 :=
  one (certified_pair (j:=6070) (d:=417) p589809377 p589810211 (by decide +kernel))
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p69119 : Nat.Prime 69119 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (4937, 1)]) (.cons p2 (.cons p7 (.cons p4937 .nil))) (by decide +kernel)
private theorem p138239 : Nat.Prime 138239 :=
  certified_prime (a:=17) (f:=[(2, 1), (69119, 1)]) (.cons p2 (.cons p69119 .nil)) (by decide +kernel)
private theorem p590004053 : Nat.Prime 590004053 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (97, 1), (138239, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p138239 .nil)))) (by decide +kernel)
private theorem p8291 : Nat.Prime 8291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p829 .nil))) (by decide +kernel)
private theorem p590004143 : Nat.Prime 590004143 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (17, 1), (23, 1), (8291, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p23 (.cons p8291 .nil)))))) (by decide +kernel)
private theorem row6071 : Covered 6071 6072 :=
  one (certified_pair (j:=6071) (d:=45) p590004053 p590004143 (by decide +kernel))
private theorem p9817 : Nat.Prime 9817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p98366341 : Nat.Prime 98366341 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (167, 1), (9817, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p9817 .nil))))) (by decide +kernel)
private theorem p590198047 : Nat.Prime 590198047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (98366341, 1)]) (.cons p2 (.cons p3 (.cons p98366341 .nil))) (by decide +kernel)
private theorem p9836647 : Nat.Prime 9836647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (857, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p857 (.cons p1913 .nil)))) (by decide +kernel)
private theorem p590198821 : Nat.Prime 590198821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (9836647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9836647 .nil)))) (by decide +kernel)
private theorem row6072 : Covered 6072 6073 :=
  one (certified_pair (j:=6072) (d:=387) p590198047 p590198821 (by decide +kernel))
private theorem p5569741 : Nat.Prime 5569741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p590392547 : Nat.Prime 590392547 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (5569741, 1)]) (.cons p2 (.cons p53 (.cons p5569741 .nil))) (by decide +kernel)
private theorem p1677253 : Nat.Prime 1677253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (59, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p59 (.cons p103 .nil))))) (by decide +kernel)
private theorem p590393057 : Nat.Prime 590393057 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (1677253, 1)]) (.cons p2 (.cons p11 (.cons p1677253 .nil))) (by decide +kernel)
private theorem row6073 : Covered 6073 6074 :=
  one (certified_pair (j:=6073) (d:=255) p590392547 p590393057 (by decide +kernel))
private theorem p45853 : Nat.Prime 45853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (3821, 1)]) (.cons p2 (.cons p3 (.cons p3821 .nil))) (by decide +kernel)
private theorem p590586641 : Nat.Prime 590586641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (23, 1), (45853, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p45853 .nil))))) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p103867 : Nat.Prime 103867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2473, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2473 .nil)))) (by decide +kernel)
private theorem p590587763 : Nat.Prime 590587763 :=
  certified_prime (a:=2) (f:=[(2, 1), (2843, 1), (103867, 1)]) (.cons p2 (.cons p2843 (.cons p103867 .nil))) (by decide +kernel)
private theorem row6074 : Covered 6074 6075 :=
  one (certified_pair (j:=6074) (d:=561) p590586641 p590587763 (by decide +kernel))
private theorem p266839 : Nat.Prime 266839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p311 .nil))))) (by decide +kernel)
private theorem p590781547 : Nat.Prime 590781547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (41, 1), (266839, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p266839 .nil)))) (by decide +kernel)
private theorem p8219 : Nat.Prime 8219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p587 .nil))) (by decide +kernel)
private theorem p590781721 : Nat.Prime 590781721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (599, 1), (8219, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p599 (.cons p8219 .nil))))) (by decide +kernel)
private theorem row6075 : Covered 6075 6076 :=
  one (certified_pair (j:=6075) (d:=87) p590781547 p590781721 (by decide +kernel))
private theorem p16481 : Nat.Prime 16481 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p17929 : Nat.Prime 17929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p590975699 : Nat.Prime 590975699 :=
  certified_prime (a:=2) (f:=[(2, 1), (16481, 1), (17929, 1)]) (.cons p2 (.cons p16481 (.cons p17929 .nil))) (by decide +kernel)
private theorem p71443 : Nat.Prime 71443 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 6), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p590976497 : Nat.Prime 590976497 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1), (71443, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p71443 .nil)))) (by decide +kernel)
private theorem row6076 : Covered 6076 6077 :=
  one (certified_pair (j:=6076) (d:=399) p590975699 p590976497 (by decide +kernel))
private theorem p6073 : Nat.Prime 6073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p147792529 : Nat.Prime 147792529 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (13, 2), (6073, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6073 .nil)))) (by decide +kernel)
private theorem p591170117 : Nat.Prime 591170117 :=
  certified_prime (a:=2) (f:=[(2, 2), (147792529, 1)]) (.cons p2 (.cons p147792529 .nil)) (by decide +kernel)
private theorem p591171071 : Nat.Prime 591171071 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (599, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p599 (.cons p613 .nil)))))) (by decide +kernel)
private theorem row6077 : Covered 6077 6078 :=
  one (certified_pair (j:=6077) (d:=477) p591170117 p591171071 (by decide +kernel))
private theorem p591364993 : Nat.Prime 591364993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (17, 1), (157, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p157 (.cons p577 .nil))))) (by decide +kernel)
private theorem p18773 : Nat.Prime 18773 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 2)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p37547 : Nat.Prime 37547 :=
  certified_prime (a:=2) (f:=[(2, 1), (18773, 1)]) (.cons p2 (.cons p18773 .nil)) (by decide +kernel)
private theorem p591365251 : Nat.Prime 591365251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (7, 1), (37547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37547 .nil))))) (by decide +kernel)
private theorem row6078 : Covered 6078 6079 :=
  one (certified_pair (j:=6078) (d:=129) p591364993 p591365251 (by decide +kernel))
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p21319 : Nat.Prime 21319 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p591559613 : Nat.Prime 591559613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (991, 1), (21319, 1)]) (.cons p2 (.cons p7 (.cons p991 (.cons p21319 .nil)))) (by decide +kernel)
private theorem p591559751 : Nat.Prime 591559751 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 3), (67, 1), (35317, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p35317 .nil)))) (by decide +kernel)
private theorem row6079 : Covered 6079 6080 :=
  one (certified_pair (j:=6079) (d:=69) p591559613 p591559751 (by decide +kernel))
private theorem p22531 : Nat.Prime 22531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p751 .nil)))) (by decide +kernel)
private theorem p42268157 : Nat.Prime 42268157 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1), (22531, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p22531 .nil)))) (by decide +kernel)
private theorem p591754199 : Nat.Prime 591754199 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (42268157, 1)]) (.cons p2 (.cons p7 (.cons p42268157 .nil))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p40609 : Nat.Prime 40609 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p591754349 : Nat.Prime 591754349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3643, 1), (40609, 1)]) (.cons p2 (.cons p3643 (.cons p40609 .nil))) (by decide +kernel)
private theorem row6080 : Covered 6080 6081 :=
  one (certified_pair (j:=6080) (d:=75) p591754199 p591754349 (by decide +kernel))
private theorem p48079 : Nat.Prime 48079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (2671, 1)]) (.cons p2 (.cons p3 (.cons p2671 .nil))) (by decide +kernel)
private theorem p10962013 : Nat.Prime 10962013 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (48079, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p48079 .nil)))) (by decide +kernel)
private theorem p591948703 : Nat.Prime 591948703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (10962013, 1)]) (.cons p2 (.cons p3 (.cons p10962013 .nil))) (by decide +kernel)
private theorem p7333 : Nat.Prime 7333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p591949093 : Nat.Prime 591949093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (31, 2), (7333, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p7333 .nil))))) (by decide +kernel)
private theorem row6081 : Covered 6081 6082 :=
  one (certified_pair (j:=6081) (d:=195) p591948703 p591949093 (by decide +kernel))
private theorem p592143137 : Nat.Prime 592143137 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (53, 1), (107, 1), (251, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p107 (.cons p251 .nil))))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p592143971 : Nat.Prime 592143971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1), (43, 1), (5443, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p43 (.cons p5443 .nil)))))) (by decide +kernel)
private theorem row6082 : Covered 6082 6083 :=
  one (certified_pair (j:=6082) (d:=417) p592143137 p592143971 (by decide +kernel))
private theorem p13751 : Nat.Prime 13751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 4), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p592338077 : Nat.Prime 592338077 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (89, 1), (13751, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p13751 .nil)))) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p592338407 : Nat.Prime 592338407 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (59, 1), (137, 1), (3331, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p137 (.cons p3331 .nil))))) (by decide +kernel)
private theorem row6083 : Covered 6083 6084 :=
  one (certified_pair (j:=6083) (d:=165) p592338077 p592338407 (by decide +kernel))
private theorem p592532821 : Nat.Prime 592532821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 1), (11, 1), (41, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 (.cons p811 .nil)))))) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p59029 : Nat.Prime 59029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4919, 1)]) (.cons p2 (.cons p3 (.cons p4919 .nil))) (by decide +kernel)
private theorem p592533103 : Nat.Prime 592533103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (239, 1), (59029, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 (.cons p59029 .nil))))) (by decide +kernel)
private theorem row6084 : Covered 6084 6085 :=
  one (certified_pair (j:=6084) (d:=141) p592532821 p592533103 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p56087 : Nat.Prime 56087 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (967, 1)]) (.cons p2 (.cons p29 (.cons p967 .nil))) (by decide +kernel)
private theorem p592727417 : Nat.Prime 592727417 :=
  certified_prime (a:=3) (f:=[(2, 3), (1321, 1), (56087, 1)]) (.cons p2 (.cons p1321 (.cons p56087 .nil))) (by decide +kernel)
private theorem p172807 : Nat.Prime 172807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p347 .nil)))) (by decide +kernel)
private theorem p592728011 : Nat.Prime 592728011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 3), (172807, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p172807 .nil)))) (by decide +kernel)
private theorem row6085 : Covered 6085 6086 :=
  one (certified_pair (j:=6085) (d:=297) p592727417 p592728011 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p7411531 : Nat.Prime 7411531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p1217 .nil)))))) (by decide +kernel)
private theorem p296461241 : Nat.Prime 296461241 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7411531, 1)]) (.cons p2 (.cons p5 (.cons p7411531 .nil))) (by decide +kernel)
private theorem p592922483 : Nat.Prime 592922483 :=
  certified_prime (a:=2) (f:=[(2, 1), (296461241, 1)]) (.cons p2 (.cons p296461241 .nil)) (by decide +kernel)
private theorem p21433 : Nat.Prime 21433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p592922513 : Nat.Prime 592922513 :=
  certified_prime (a:=10) (f:=[(2, 4), (7, 1), (13, 1), (19, 1), (21433, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p21433 .nil))))) (by decide +kernel)
private theorem row6086 : Covered 6086 6087 :=
  one (certified_pair (j:=6086) (d:=15) p592922483 p592922513 (by decide +kernel))
private theorem p163393 : Nat.Prime 163393 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p593116591 : Nat.Prime 593116591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (163393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p163393 .nil))))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p35129 : Nat.Prime 35129 :=
  certified_prime (a:=3) (f:=[(2, 3), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p593118037 : Nat.Prime 593118037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (67, 1), (35129, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p35129 .nil))))) (by decide +kernel)
private theorem row6087 : Covered 6087 6088 :=
  one (certified_pair (j:=6087) (d:=723) p593116591 p593118037 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p6569 : Nat.Prime 6569 :=
  certified_prime (a:=3) (f:=[(2, 3), (821, 1)]) (.cons p2 (.cons p821 .nil)) (by decide +kernel)
private theorem p593312081 : Nat.Prime 593312081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1129, 1), (6569, 1)]) (.cons p2 (.cons p5 (.cons p1129 (.cons p6569 .nil)))) (by decide +kernel)
private theorem p5591 : Nat.Prime 5591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p33547 : Nat.Prime 33547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5591, 1)]) (.cons p2 (.cons p3 (.cons p5591 .nil))) (by decide +kernel)
private theorem p593312243 : Nat.Prime 593312243 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (239, 1), (33547, 1)]) (.cons p2 (.cons p37 (.cons p239 (.cons p33547 .nil)))) (by decide +kernel)
private theorem row6088 : Covered 6088 6089 :=
  one (certified_pair (j:=6088) (d:=81) p593312081 p593312243 (by decide +kernel))
private theorem p593506937 : Nat.Prime 593506937 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (37, 1), (73, 1), (227, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p73 (.cons p227 .nil))))) (by decide +kernel)
private theorem p34141 : Nat.Prime 34141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p569 .nil)))) (by decide +kernel)
private theorem p296753573 : Nat.Prime 296753573 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (53, 1), (34141, 1)]) (.cons p2 (.cons p41 (.cons p53 (.cons p34141 .nil)))) (by decide +kernel)
private theorem p593507147 : Nat.Prime 593507147 :=
  certified_prime (a:=2) (f:=[(2, 1), (296753573, 1)]) (.cons p2 (.cons p296753573 .nil)) (by decide +kernel)
private theorem row6089 : Covered 6089 6090 :=
  one (certified_pair (j:=6089) (d:=105) p593506937 p593507147 (by decide +kernel))
private theorem p267433 : Nat.Prime 267433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p593701261 : Nat.Prime 593701261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (37, 1), (267433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p267433 .nil))))) (by decide +kernel)
private theorem p98950441 : Nat.Prime 98950441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (233, 1), (3539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 (.cons p3539 .nil))))) (by decide +kernel)
private theorem p593702647 : Nat.Prime 593702647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (98950441, 1)]) (.cons p2 (.cons p3 (.cons p98950441 .nil))) (by decide +kernel)
private theorem row6090 : Covered 6090 6091 :=
  one (certified_pair (j:=6090) (d:=693) p593701261 p593702647 (by decide +kernel))
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p71399 : Nat.Prime 71399 :=
  certified_prime (a:=11) (f:=[(2, 1), (29, 1), (1231, 1)]) (.cons p2 (.cons p29 (.cons p1231 .nil))) (by decide +kernel)
private theorem p593896883 : Nat.Prime 593896883 :=
  certified_prime (a:=2) (f:=[(2, 1), (4159, 1), (71399, 1)]) (.cons p2 (.cons p4159 (.cons p71399 .nil))) (by decide +kernel)
private theorem p5302651 : Nat.Prime 5302651 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (23, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p29 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p593896913 : Nat.Prime 593896913 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (5302651, 1)]) (.cons p2 (.cons p7 (.cons p5302651 .nil))) (by decide +kernel)
private theorem row6091 : Covered 6091 6092 :=
  one (certified_pair (j:=6091) (d:=15) p593896883 p593896913 (by decide +kernel))
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p594091391 : Nat.Prime 594091391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (29, 1), (523, 1), (3917, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p523 (.cons p3917 .nil))))) (by decide +kernel)
private theorem p1038623 : Nat.Prime 1038623 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (43, 1), (929, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p929 .nil)))) (by decide +kernel)
private theorem p594092357 : Nat.Prime 594092357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (1038623, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p1038623 .nil)))) (by decide +kernel)
private theorem row6092 : Covered 6092 6093 :=
  one (certified_pair (j:=6092) (d:=483) p594091391 p594092357 (by decide +kernel))
private theorem p191953 : Nat.Prime 191953 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2303437 : Nat.Prime 2303437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191953, 1)]) (.cons p2 (.cons p3 (.cons p191953 .nil))) (by decide +kernel)
private theorem p594286747 : Nat.Prime 594286747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (2303437, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2303437 .nil)))) (by decide +kernel)
private theorem p1303261 : Nat.Prime 1303261 :=
  certified_prime (a:=19) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (29, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p594287017 : Nat.Prime 594287017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (1303261, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1303261 .nil)))) (by decide +kernel)
private theorem row6093 : Covered 6093 6094 :=
  one (certified_pair (j:=6093) (d:=135) p594286747 p594287017 (by decide +kernel))
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p594481841 : Nat.Prime 594481841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (521, 1), (839, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p521 (.cons p839 .nil))))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p8731 : Nat.Prime 8731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p104773 : Nat.Prime 104773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8731, 1)]) (.cons p2 (.cons p3 (.cons p8731 .nil))) (by decide +kernel)
private theorem p594482003 : Nat.Prime 594482003 :=
  certified_prime (a:=2) (f:=[(2, 1), (2837, 1), (104773, 1)]) (.cons p2 (.cons p2837 (.cons p104773 .nil))) (by decide +kernel)
private theorem row6094 : Covered 6094 6095 :=
  one (certified_pair (j:=6094) (d:=81) p594481841 p594482003 (by decide +kernel))
private theorem p150551 : Nat.Prime 150551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (3011, 1)]) (.cons p2 (.cons p5 (.cons p3011 .nil))) (by decide +kernel)
private theorem p594676451 : Nat.Prime 594676451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (79, 1), (150551, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p150551 .nil)))) (by decide +kernel)
private theorem p18583673 : Nat.Prime 18583673 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (103, 1), (1187, 1)]) (.cons p2 (.cons p19 (.cons p103 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p594677537 : Nat.Prime 594677537 :=
  certified_prime (a:=3) (f:=[(2, 5), (18583673, 1)]) (.cons p2 (.cons p18583673 .nil)) (by decide +kernel)
private theorem row6095 : Covered 6095 6096 :=
  one (certified_pair (j:=6095) (d:=543) p594676451 p594677537 (by decide +kernel))
private theorem p594872059 : Nat.Prime 594872059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (17, 1), (157, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p157 (.cons p307 .nil)))))) (by decide +kernel)
private theorem p8262113 : Nat.Prime 8262113 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (107, 1), (127, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p127 .nil)))) (by decide +kernel)
private theorem p594872137 : Nat.Prime 594872137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (8262113, 1)]) (.cons p2 (.cons p3 (.cons p8262113 .nil))) (by decide +kernel)
private theorem row6096 : Covered 6096 6097 :=
  one (certified_pair (j:=6096) (d:=39) p594872059 p594872137 (by decide +kernel))
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p595067087 : Nat.Prime 595067087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (2543, 1), (5087, 1)]) (.cons p2 (.cons p23 (.cons p2543 (.cons p5087 .nil)))) (by decide +kernel)
private theorem p22817 : Nat.Prime 22817 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p29753369 : Nat.Prime 29753369 :=
  certified_prime (a:=3) (f:=[(2, 3), (163, 1), (22817, 1)]) (.cons p2 (.cons p163 (.cons p22817 .nil))) (by decide +kernel)
private theorem p595067381 : Nat.Prime 595067381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29753369, 1)]) (.cons p2 (.cons p5 (.cons p29753369 .nil))) (by decide +kernel)
private theorem row6097 : Covered 6097 6098 :=
  one (certified_pair (j:=6097) (d:=147) p595067087 p595067381 (by decide +kernel))
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p11003 : Nat.Prime 11003 :=
  certified_prime (a:=2) (f:=[(2, 1), (5501, 1)]) (.cons p2 (.cons p5501 .nil)) (by decide +kernel)
private theorem p11905247 : Nat.Prime 11905247 :=
  certified_prime (a:=5) (f:=[(2, 1), (541, 1), (11003, 1)]) (.cons p2 (.cons p541 (.cons p11003 .nil))) (by decide +kernel)
private theorem p595262351 : Nat.Prime 595262351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (11905247, 1)]) (.cons p2 (.cons p5 (.cons p11905247 .nil))) (by decide +kernel)
private theorem p16339 : Nat.Prime 16339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p389 .nil)))) (by decide +kernel)
private theorem p148815613 : Nat.Prime 148815613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (23, 1), (16339, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p16339 .nil))))) (by decide +kernel)
private theorem p595262453 : Nat.Prime 595262453 :=
  certified_prime (a:=2) (f:=[(2, 2), (148815613, 1)]) (.cons p2 (.cons p148815613 .nil)) (by decide +kernel)
private theorem row6098 : Covered 6098 6099 :=
  one (certified_pair (j:=6098) (d:=51) p595262351 p595262453 (by decide +kernel))
private theorem p405073 : Nat.Prime 405073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p97 .nil)))) (by decide +kernel)
private theorem p595457311 : Nat.Prime 595457311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (405073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p405073 .nil))))) (by decide +kernel)
private theorem p61261 : Nat.Prime 61261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p612611 : Nat.Prime 612611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (61261, 1)]) (.cons p2 (.cons p5 (.cons p61261 .nil))) (by decide +kernel)
private theorem p595457893 : Nat.Prime 595457893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (612611, 1)]) (.cons p2 (.cons p3 (.cons p612611 .nil))) (by decide +kernel)
private theorem row6099 : Covered 6099 6100 :=
  one (certified_pair (j:=6099) (d:=291) p595457311 p595457893 (by decide +kernel))
private theorem p116293 : Nat.Prime 116293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p881 .nil)))) (by decide +kernel)
private theorem p595652747 : Nat.Prime 595652747 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (197, 1), (116293, 1)]) (.cons p2 (.cons p13 (.cons p197 (.cons p116293 .nil)))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p595652921 : Nat.Prime 595652921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (263, 1), (1381, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p263 (.cons p1381 .nil))))) (by decide +kernel)
private theorem row6100 : Covered 6100 6101 :=
  one (certified_pair (j:=6100) (d:=87) p595652747 p595652921 (by decide +kernel))
private theorem p52249 : Nat.Prime 52249 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p311 .nil)))) (by decide +kernel)
private theorem p595847597 : Nat.Prime 595847597 :=
  certified_prime (a:=2) (f:=[(2, 2), (2851, 1), (52249, 1)]) (.cons p2 (.cons p2851 (.cons p52249 .nil))) (by decide +kernel)
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p595848599 : Nat.Prime 595848599 :=
  certified_prime (a:=11) (f:=[(2, 1), (157, 1), (701, 1), (2707, 1)]) (.cons p2 (.cons p157 (.cons p701 (.cons p2707 .nil)))) (by decide +kernel)
private theorem row6101 : Covered 6101 6102 :=
  one (certified_pair (j:=6101) (d:=501) p595847597 p595848599 (by decide +kernel))
private theorem p23857 : Nat.Prime 23857 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p596043289 : Nat.Prime 596043289 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (347, 1), (23857, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p23857 .nil)))) (by decide +kernel)
private theorem p548843 : Nat.Prime 548843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (197, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p197 (.cons p199 .nil)))) (by decide +kernel)
private theorem p596043499 : Nat.Prime 596043499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (181, 1), (548843, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p548843 .nil)))) (by decide +kernel)
private theorem row6102 : Covered 6102 6103 :=
  one (certified_pair (j:=6102) (d:=105) p596043289 p596043499 (by decide +kernel))
private theorem p149059639 : Nat.Prime 149059639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (17, 1), (53, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p53 (.cons p101 .nil))))))) (by decide +kernel)
private theorem p596238557 : Nat.Prime 596238557 :=
  certified_prime (a:=2) (f:=[(2, 2), (149059639, 1)]) (.cons p2 (.cons p149059639 .nil)) (by decide +kernel)
private theorem p44449 : Nat.Prime 44449 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p596238887 : Nat.Prime 596238887 :=
  certified_prime (a:=10) (f:=[(2, 1), (19, 1), (353, 1), (44449, 1)]) (.cons p2 (.cons p19 (.cons p353 (.cons p44449 .nil)))) (by decide +kernel)
private theorem row6103 : Covered 6103 6104 :=
  one (certified_pair (j:=6103) (d:=165) p596238557 p596238887 (by decide +kernel))
private theorem p312269 : Nat.Prime 312269 :=
  certified_prime (a:=7) (f:=[(2, 2), (11, 1), (47, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p151 .nil)))) (by decide +kernel)
private theorem p596433791 : Nat.Prime 596433791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (191, 1), (312269, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p312269 .nil)))) (by decide +kernel)
private theorem p19913 : Nat.Prime 19913 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (131, 1)]) (.cons p2 (.cons p19 (.cons p131 .nil))) (by decide +kernel)
private theorem p3106429 : Nat.Prime 3106429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (19913, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19913 .nil)))) (by decide +kernel)
private theorem p149108593 : Nat.Prime 149108593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (3106429, 1)]) (.cons p2 (.cons p3 (.cons p3106429 .nil))) (by decide +kernel)
private theorem p596434373 : Nat.Prime 596434373 :=
  certified_prime (a:=2) (f:=[(2, 2), (149108593, 1)]) (.cons p2 (.cons p149108593 .nil)) (by decide +kernel)
private theorem row6104 : Covered 6104 6105 :=
  one (certified_pair (j:=6104) (d:=291) p596433791 p596434373 (by decide +kernel))
private theorem p6737 : Nat.Prime 6737 :=
  certified_prime (a:=3) (f:=[(2, 4), (421, 1)]) (.cons p2 (.cons p421 .nil)) (by decide +kernel)
private theorem p808441 : Nat.Prime 808441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (6737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6737 .nil)))) (by decide +kernel)
private theorem p596629459 : Nat.Prime 596629459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (41, 1), (808441, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p808441 .nil)))) (by decide +kernel)
private theorem p596629489 : Nat.Prime 596629489 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 2), (13, 2), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p79 .nil)))))) (by decide +kernel)
private theorem row6105 : Covered 6105 6106 :=
  one (certified_pair (j:=6105) (d:=15) p596629459 p596629489 (by decide +kernel))
private theorem p7537 : Nat.Prime 7537 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p596824883 : Nat.Prime 596824883 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (137, 1), (7537, 1)]) (.cons p2 (.cons p17 (.cons p137 (.cons p7537 .nil)))) (by decide +kernel)
private theorem p37301557 : Nat.Prime 37301557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (197, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p197 (.cons p509 .nil))))) (by decide +kernel)
private theorem p596824913 : Nat.Prime 596824913 :=
  certified_prime (a:=3) (f:=[(2, 4), (37301557, 1)]) (.cons p2 (.cons p37301557 .nil)) (by decide +kernel)
private theorem row6106 : Covered 6106 6107 :=
  one (certified_pair (j:=6106) (d:=15) p596824883 p596824913 (by decide +kernel))
private theorem p18541 : Nat.Prime 18541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p597020201 : Nat.Prime 597020201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (23, 1), (18541, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p18541 .nil))))) (by decide +kernel)
private theorem p597020507 : Nat.Prime 597020507 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (31, 1), (223, 1), (1489, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p223 (.cons p1489 .nil))))) (by decide +kernel)
private theorem row6107 : Covered 6107 6108 :=
  one (certified_pair (j:=6107) (d:=153) p597020201 p597020507 (by decide +kernel))
private theorem p597215791 : Nat.Prime 597215791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (71, 1), (4919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p71 (.cons p4919 .nil)))))) (by decide +kernel)
private theorem p597215893 : Nat.Prime 597215893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (487, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p487 (.cons p1123 .nil)))))) (by decide +kernel)
private theorem row6108 : Covered 6108 6109 :=
  one (certified_pair (j:=6108) (d:=51) p597215791 p597215893 (by decide +kernel))
private theorem p74047 : Nat.Prime 74047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p43 .nil))))) (by decide +kernel)
private theorem p597411197 : Nat.Prime 597411197 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1), (74047, 1)]) (.cons p2 (.cons p2017 (.cons p74047 .nil))) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p19991 : Nat.Prime 19991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1999, 1)]) (.cons p2 (.cons p5 (.cons p1999 .nil))) (by decide +kernel)
private theorem p1239443 : Nat.Prime 1239443 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (19991, 1)]) (.cons p2 (.cons p31 (.cons p19991 .nil))) (by decide +kernel)
private theorem p597411527 : Nat.Prime 597411527 :=
  certified_prime (a:=5) (f:=[(2, 1), (241, 1), (1239443, 1)]) (.cons p2 (.cons p241 (.cons p1239443 .nil))) (by decide +kernel)
private theorem row6109 : Covered 6109 6110 :=
  one (certified_pair (j:=6109) (d:=165) p597411197 p597411527 (by decide +kernel))
private theorem p14940169 : Nat.Prime 14940169 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (509, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p149401691 : Nat.Prime 149401691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (14940169, 1)]) (.cons p2 (.cons p5 (.cons p14940169 .nil))) (by decide +kernel)
private theorem p298803383 : Nat.Prime 298803383 :=
  certified_prime (a:=5) (f:=[(2, 1), (149401691, 1)]) (.cons p2 (.cons p149401691 .nil)) (by decide +kernel)
private theorem p597606767 : Nat.Prime 597606767 :=
  certified_prime (a:=5) (f:=[(2, 1), (298803383, 1)]) (.cons p2 (.cons p298803383 .nil)) (by decide +kernel)
private theorem p28621 : Nat.Prime 28621 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 3), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1030357 : Nat.Prime 1030357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (28621, 1)]) (.cons p2 (.cons p3 (.cons p28621 .nil))) (by decide +kernel)
private theorem p597607061 : Nat.Prime 597607061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (29, 1), (1030357, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1030357 .nil)))) (by decide +kernel)
private theorem row6110 : Covered 6110 6111 :=
  one (certified_pair (j:=6110) (d:=147) p597606767 p597607061 (by decide +kernel))
private theorem p6607 : Nat.Prime 6607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p858911 : Nat.Prime 858911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (6607, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p6607 .nil)))) (by decide +kernel)
private theorem p597802057 : Nat.Prime 597802057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (858911, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p858911 .nil)))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p36191 : Nat.Prime 36191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p597802939 : Nat.Prime 597802939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2753, 1), (36191, 1)]) (.cons p2 (.cons p3 (.cons p2753 (.cons p36191 .nil)))) (by decide +kernel)
private theorem row6111 : Covered 6111 6112 :=
  one (certified_pair (j:=6111) (d:=441) p597802057 p597802939 (by decide +kernel))
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p597997787 : Nat.Prime 597997787 :=
  certified_prime (a:=5) (f:=[(2, 1), (199, 1), (281, 1), (5347, 1)]) (.cons p2 (.cons p199 (.cons p281 (.cons p5347 .nil)))) (by decide +kernel)
private theorem p31081 : Nat.Prime 31081 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p597998441 : Nat.Prime 597998441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (37, 1), (31081, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p31081 .nil))))) (by decide +kernel)
private theorem row6112 : Covered 6112 6113 :=
  one (certified_pair (j:=6112) (d:=327) p597997787 p597998441 (by decide +kernel))
private theorem p4651 : Nat.Prime 4651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1283677 : Nat.Prime 1283677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (4651, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p4651 .nil)))) (by decide +kernel)
private theorem p598193483 : Nat.Prime 598193483 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1), (1283677, 1)]) (.cons p2 (.cons p233 (.cons p1283677 .nil))) (by decide +kernel)
private theorem p282167 : Nat.Prime 282167 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (43, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p193 .nil)))) (by decide +kernel)
private theorem p598194041 : Nat.Prime 598194041 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (53, 1), (282167, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p282167 .nil)))) (by decide +kernel)
private theorem row6113 : Covered 6113 6114 :=
  one (certified_pair (j:=6113) (d:=279) p598193483 p598194041 (by decide +kernel))
private theorem p3693761 : Nat.Prime 3693761 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (7, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p97 .nil))))) (by decide +kernel)
private theorem p598389283 : Nat.Prime 598389283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (3693761, 1)]) (.cons p2 (.cons p3 (.cons p3693761 .nil))) (by decide +kernel)
private theorem p15583 : Nat.Prime 15583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p249329 : Nat.Prime 249329 :=
  certified_prime (a:=3) (f:=[(2, 4), (15583, 1)]) (.cons p2 (.cons p15583 .nil)) (by decide +kernel)
private theorem p598389601 : Nat.Prime 598389601 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 2), (249329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p249329 .nil)))) (by decide +kernel)
private theorem row6114 : Covered 6114 6115 :=
  one (certified_pair (j:=6114) (d:=159) p598389283 p598389601 (by decide +kernel))
private theorem p168331 : Nat.Prime 168331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p181 .nil))))) (by decide +kernel)
private theorem p598585037 : Nat.Prime 598585037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1), (168331, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p168331 .nil)))) (by decide +kernel)
private theorem p6287 : Nat.Prime 6287 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p7 (.cons p449 .nil))) (by decide +kernel)
private theorem p9521 : Nat.Prime 9521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p598585271 : Nat.Prime 598585271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (6287, 1), (9521, 1)]) (.cons p2 (.cons p5 (.cons p6287 (.cons p9521 .nil)))) (by decide +kernel)
private theorem row6115 : Covered 6115 6116 :=
  one (certified_pair (j:=6115) (d:=117) p598585037 p598585271 (by decide +kernel))
private theorem p46619 : Nat.Prime 46619 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p93239 : Nat.Prime 93239 :=
  certified_prime (a:=11) (f:=[(2, 1), (46619, 1)]) (.cons p2 (.cons p46619 .nil)) (by decide +kernel)
private theorem p598780859 : Nat.Prime 598780859 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 2), (19, 1), (93239, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p93239 .nil)))) (by decide +kernel)
private theorem p598780937 : Nat.Prime 598780937 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (17, 1), (149, 1), (2273, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p149 (.cons p2273 .nil))))) (by decide +kernel)
private theorem row6116 : Covered 6116 6117 :=
  one (certified_pair (j:=6116) (d:=39) p598780859 p598780937 (by decide +kernel))
private theorem p6199 : Nat.Prime 6199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p136379 : Nat.Prime 136379 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (6199, 1)]) (.cons p2 (.cons p11 (.cons p6199 .nil))) (by decide +kernel)
private theorem p598976569 : Nat.Prime 598976569 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (61, 1), (136379, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p136379 .nil)))) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4991473 : Nat.Prime 4991473 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (17, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2039 .nil)))) (by decide +kernel)
private theorem p49914731 : Nat.Prime 49914731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4991473, 1)]) (.cons p2 (.cons p5 (.cons p4991473 .nil))) (by decide +kernel)
private theorem p99829463 : Nat.Prime 99829463 :=
  certified_prime (a:=5) (f:=[(2, 1), (49914731, 1)]) (.cons p2 (.cons p49914731 .nil)) (by decide +kernel)
private theorem p598976779 : Nat.Prime 598976779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (99829463, 1)]) (.cons p2 (.cons p3 (.cons p99829463 .nil))) (by decide +kernel)
private theorem row6117 : Covered 6117 6118 :=
  one (certified_pair (j:=6117) (d:=105) p598976569 p598976779 (by decide +kernel))
private theorem p14831 : Nat.Prime 14831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1483, 1)]) (.cons p2 (.cons p5 (.cons p1483 .nil))) (by decide +kernel)
private theorem p14979311 : Nat.Prime 14979311 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 1), (101, 1), (14831, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p14831 .nil)))) (by decide +kernel)
private theorem p29958623 : Nat.Prime 29958623 :=
  certified_prime (a:=5) (f:=[(2, 1), (14979311, 1)]) (.cons p2 (.cons p14979311 .nil)) (by decide +kernel)
private theorem p599172461 : Nat.Prime 599172461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29958623, 1)]) (.cons p2 (.cons p5 (.cons p29958623 .nil))) (by decide +kernel)
private theorem p389579 : Nat.Prime 389579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (27827, 1)]) (.cons p2 (.cons p7 (.cons p27827 .nil))) (by decide +kernel)
private theorem p599172503 : Nat.Prime 599172503 :=
  certified_prime (a:=5) (f:=[(2, 1), (769, 1), (389579, 1)]) (.cons p2 (.cons p769 (.cons p389579 .nil))) (by decide +kernel)
private theorem row6118 : Covered 6118 6119 :=
  one (certified_pair (j:=6118) (d:=21) p599172461 p599172503 (by decide +kernel))
private theorem p51563 : Nat.Prime 51563 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p127 .nil)))) (by decide +kernel)
private theorem p599368313 : Nat.Prime 599368313 :=
  certified_prime (a:=3) (f:=[(2, 3), (1453, 1), (51563, 1)]) (.cons p2 (.cons p1453 (.cons p51563 .nil))) (by decide +kernel)
private theorem p52901 : Nat.Prime 52901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (23, 2)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p599368331 : Nat.Prime 599368331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (103, 1), (52901, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p103 (.cons p52901 .nil))))) (by decide +kernel)
private theorem row6119 : Covered 6119 6120 :=
  one (certified_pair (j:=6119) (d:=9) p599368313 p599368331 (by decide +kernel))
private theorem p18413 : Nat.Prime 18413 :=
  certified_prime (a:=2) (f:=[(2, 2), (4603, 1)]) (.cons p2 (.cons p4603 .nil)) (by decide +kernel)
private theorem p599564107 : Nat.Prime 599564107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (67, 1), (18413, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p18413 .nil)))) (by decide +kernel)
private theorem p599564281 : Nat.Prime 599564281 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (37, 1), (101, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p101 (.cons p191 .nil))))))) (by decide +kernel)
private theorem row6120 : Covered 6120 6121 :=
  one (certified_pair (j:=6120) (d:=87) p599564107 p599564281 (by decide +kernel))
private theorem p44087 : Nat.Prime 44087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p67 .nil)))) (by decide +kernel)
private theorem p599759549 : Nat.Prime 599759549 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (179, 1), (44087, 1)]) (.cons p2 (.cons p19 (.cons p179 (.cons p44087 .nil)))) (by decide +kernel)
private theorem p17093 : Nat.Prime 17093 :=
  certified_prime (a:=2) (f:=[(2, 2), (4273, 1)]) (.cons p2 (.cons p4273 .nil)) (by decide +kernel)
private theorem p410233 : Nat.Prime 410233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17093, 1)]) (.cons p2 (.cons p3 (.cons p17093 .nil))) (by decide +kernel)
private theorem p599760647 : Nat.Prime 599760647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (43, 1), (410233, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p410233 .nil)))) (by decide +kernel)
private theorem row6121 : Covered 6121 6122 :=
  one (certified_pair (j:=6121) (d:=549) p599759549 p599760647 (by decide +kernel))
private theorem p95231 : Nat.Prime 95231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (89, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p107 .nil)))) (by decide +kernel)
private theorem p59995531 : Nat.Prime 59995531 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (95231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p95231 .nil))))) (by decide +kernel)
private theorem p599955311 : Nat.Prime 599955311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (59995531, 1)]) (.cons p2 (.cons p5 (.cons p59995531 .nil))) (by decide +kernel)
private theorem p12739 : Nat.Prime 12739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p738863 : Nat.Prime 738863 :=
  certified_prime (a:=10) (f:=[(2, 1), (29, 1), (12739, 1)]) (.cons p2 (.cons p29 (.cons p12739 .nil))) (by decide +kernel)
private theorem p599956757 : Nat.Prime 599956757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (738863, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p738863 .nil)))) (by decide +kernel)
private theorem row6122 : Covered 6122 6123 :=
  one (certified_pair (j:=6122) (d:=723) p599955311 p599956757 (by decide +kernel))
private theorem p6668353 : Nat.Prime 6668353 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (17, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p227 .nil)))) (by decide +kernel)
private theorem p600151771 : Nat.Prime 600151771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (6668353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6668353 .nil)))) (by decide +kernel)
private theorem p15551 : Nat.Prime 15551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p93307 : Nat.Prime 93307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (15551, 1)]) (.cons p2 (.cons p3 (.cons p15551 .nil))) (by decide +kernel)
private theorem p373229 : Nat.Prime 373229 :=
  certified_prime (a:=2) (f:=[(2, 2), (93307, 1)]) (.cons p2 (.cons p93307 .nil)) (by decide +kernel)
private theorem p600152233 : Nat.Prime 600152233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (67, 1), (373229, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p373229 .nil)))) (by decide +kernel)
private theorem row6123 : Covered 6123 6124 :=
  one (certified_pair (j:=6123) (d:=231) p600151771 p600152233 (by decide +kernel))
private theorem p12409 : Nat.Prime 12409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1464263 : Nat.Prime 1464263 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (12409, 1)]) (.cons p2 (.cons p59 (.cons p12409 .nil))) (by decide +kernel)
private theorem p600347831 : Nat.Prime 600347831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (41, 1), (1464263, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1464263 .nil)))) (by decide +kernel)
private theorem p600348173 : Nat.Prime 600348173 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (211, 1), (13421, 1)]) (.cons p2 (.cons p53 (.cons p211 (.cons p13421 .nil)))) (by decide +kernel)
private theorem row6124 : Covered 6124 6125 :=
  one (certified_pair (j:=6124) (d:=171) p600347831 p600348173 (by decide +kernel))
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p600543737 : Nat.Prime 600543737 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (1873, 1), (3083, 1)]) (.cons p2 (.cons p13 (.cons p1873 (.cons p3083 .nil)))) (by decide +kernel)
private theorem p13879 : Nat.Prime 13879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p600544331 : Nat.Prime 600544331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4327, 1), (13879, 1)]) (.cons p2 (.cons p5 (.cons p4327 (.cons p13879 .nil)))) (by decide +kernel)
private theorem row6125 : Covered 6125 6126 :=
  one (certified_pair (j:=6125) (d:=297) p600543737 p600544331 (by decide +kernel))
private theorem p600740083 : Nat.Prime 600740083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (167, 1), (8689, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p167 (.cons p8689 .nil))))) (by decide +kernel)
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p600740113 : Nat.Prime 600740113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (499, 1), (3583, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p499 (.cons p3583 .nil))))) (by decide +kernel)
private theorem row6126 : Covered 6126 6127 :=
  one (certified_pair (j:=6126) (d:=15) p600740083 p600740113 (by decide +kernel))
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p600936029 : Nat.Prime 600936029 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (19, 1), (29, 1), (3541, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p29 (.cons p3541 .nil)))))) (by decide +kernel)
private theorem p600936359 : Nat.Prime 600936359 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (59, 1), (233, 1), (1987, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p233 (.cons p1987 .nil))))) (by decide +kernel)
private theorem row6127 : Covered 6127 6128 :=
  one (certified_pair (j:=6127) (d:=165) p600936029 p600936359 (by decide +kernel))
private theorem p601132187 : Nat.Prime 601132187 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (61, 1), (283, 1), (757, 1)]) (.cons p2 (.cons p23 (.cons p61 (.cons p283 (.cons p757 .nil))))) (by decide +kernel)
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p601132457 : Nat.Prime 601132457 :=
  certified_prime (a:=3) (f:=[(2, 3), (3733, 1), (20129, 1)]) (.cons p2 (.cons p3733 (.cons p20129 .nil))) (by decide +kernel)
private theorem row6128 : Covered 6128 6129 :=
  one (certified_pair (j:=6128) (d:=135) p601132187 p601132457 (by decide +kernel))
private theorem p601328461 : Nat.Prime 601328461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (53, 1), (263, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p263 (.cons p719 .nil)))))) (by decide +kernel)
private theorem p14633 : Nat.Prime 14633 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p601328503 : Nat.Prime 601328503 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 3), (761, 1), (14633, 1)]) (.cons p2 (.cons p3 (.cons p761 (.cons p14633 .nil)))) (by decide +kernel)
private theorem row6129 : Covered 6129 6130 :=
  one (certified_pair (j:=6129) (d:=21) p601328461 p601328503 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p23135561 : Nat.Prime 23135561 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (53, 1), (1559, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p601524587 : Nat.Prime 601524587 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23135561, 1)]) (.cons p2 (.cons p13 (.cons p23135561 .nil))) (by decide +kernel)
private theorem p62921 : Nat.Prime 62921 :=
  certified_prime (a:=14) (f:=[(2, 3), (5, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p601524761 : Nat.Prime 601524761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (239, 1), (62921, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p62921 .nil)))) (by decide +kernel)
private theorem row6130 : Covered 6130 6131 :=
  one (certified_pair (j:=6130) (d:=87) p601524587 p601524761 (by decide +kernel))
private theorem p601720619 : Nat.Prime 601720619 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (83, 1), (359, 1), (439, 1)]) (.cons p2 (.cons p23 (.cons p83 (.cons p359 (.cons p439 .nil))))) (by decide +kernel)
private theorem p26017 : Nat.Prime 26017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p601721177 : Nat.Prime 601721177 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (59, 1), (26017, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p26017 .nil)))) (by decide +kernel)
private theorem row6131 : Covered 6131 6132 :=
  one (certified_pair (j:=6131) (d:=279) p601720619 p601721177 (by decide +kernel))
private theorem p52967 : Nat.Prime 52967 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (373, 1)]) (.cons p2 (.cons p71 (.cons p373 .nil))) (by decide +kernel)
private theorem p601916989 : Nat.Prime 601916989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (947, 1), (52967, 1)]) (.cons p2 (.cons p3 (.cons p947 (.cons p52967 .nil)))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p601917319 : Nat.Prime 601917319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (1097, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p1097 (.cons p1129 .nil)))) (by decide +kernel)
private theorem row6132 : Covered 6132 6133 :=
  one (certified_pair (j:=6132) (d:=165) p601916989 p601917319 (by decide +kernel))
private theorem p602113373 : Nat.Prime 602113373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (31, 1), (41, 1), (2417, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p41 (.cons p2417 .nil))))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p602113511 : Nat.Prime 602113511 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (79, 1), (379, 1), (2011, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p379 (.cons p2011 .nil))))) (by decide +kernel)
private theorem row6133 : Covered 6133 6134 :=
  one (certified_pair (j:=6133) (d:=69) p602113373 p602113511 (by decide +kernel))
private theorem p77239 : Nat.Prime 77239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p613 .nil)))) (by decide +kernel)
private theorem p602309723 : Nat.Prime 602309723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (557, 1), (77239, 1)]) (.cons p2 (.cons p7 (.cons p557 (.cons p77239 .nil)))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p17509 : Nat.Prime 17509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p1459 .nil))) (by decide +kernel)
private theorem p3011549 : Nat.Prime 3011549 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (17509, 1)]) (.cons p2 (.cons p43 (.cons p17509 .nil))) (by decide +kernel)
private theorem p602309801 : Nat.Prime 602309801 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (3011549, 1)]) (.cons p2 (.cons p5 (.cons p3011549 .nil))) (by decide +kernel)
private theorem row6134 : Covered 6134 6135 :=
  one (certified_pair (j:=6134) (d:=39) p602309723 p602309801 (by decide +kernel))
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p602505847 : Nat.Prime 602505847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (233, 1), (7561, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p233 (.cons p7561 .nil))))) (by decide +kernel)
private theorem p5393 : Nat.Prime 5393 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p1434539 : Nat.Prime 1434539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (5393, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p5393 .nil)))) (by decide +kernel)
private theorem p602506381 : Nat.Prime 602506381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1434539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1434539 .nil))))) (by decide +kernel)
private theorem row6135 : Covered 6135 6136 :=
  one (certified_pair (j:=6135) (d:=267) p602505847 p602506381 (by decide +kernel))
private theorem p10061 : Nat.Prime 10061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p80489 : Nat.Prime 80489 :=
  certified_prime (a:=3) (f:=[(2, 3), (10061, 1)]) (.cons p2 (.cons p10061 .nil)) (by decide +kernel)
private theorem p1448803 : Nat.Prime 1448803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (80489, 1)]) (.cons p2 (.cons p3 (.cons p80489 .nil))) (by decide +kernel)
private theorem p5795213 : Nat.Prime 5795213 :=
  certified_prime (a:=2) (f:=[(2, 2), (1448803, 1)]) (.cons p2 (.cons p1448803 .nil)) (by decide +kernel)
private theorem p602702153 : Nat.Prime 602702153 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (5795213, 1)]) (.cons p2 (.cons p13 (.cons p5795213 .nil))) (by decide +kernel)
private theorem p602702843 : Nat.Prime 602702843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (37, 1), (359, 1), (463, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p359 (.cons p463 .nil))))) (by decide +kernel)
private theorem row6136 : Covered 6136 6137 :=
  one (certified_pair (j:=6136) (d:=345) p602702153 p602702843 (by decide +kernel))
private theorem p5197403 : Nat.Prime 5197403 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (16141, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p16141 .nil)))) (by decide +kernel)
private theorem p602898749 : Nat.Prime 602898749 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (5197403, 1)]) (.cons p2 (.cons p29 (.cons p5197403 .nil))) (by decide +kernel)
private theorem p602899079 : Nat.Prime 602899079 :=
  certified_prime (a:=17) (f:=[(2, 1), (443, 1), (457, 1), (1489, 1)]) (.cons p2 (.cons p443 (.cons p457 (.cons p1489 .nil)))) (by decide +kernel)
private theorem row6137 : Covered 6137 6138 :=
  one (certified_pair (j:=6137) (d:=165) p602898749 p602899079 (by decide +kernel))
private theorem p76847 : Nat.Prime 76847 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (499, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p499 .nil)))) (by decide +kernel)
private theorem p16752647 : Nat.Prime 16752647 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (76847, 1)]) (.cons p2 (.cons p109 (.cons p76847 .nil))) (by decide +kernel)
private theorem p603095293 : Nat.Prime 603095293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (16752647, 1)]) (.cons p2 (.cons p3 (.cons p16752647 .nil))) (by decide +kernel)
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p603095431 : Nat.Prime 603095431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (83, 1), (4943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 (.cons p4943 .nil)))))) (by decide +kernel)
private theorem row6138 : Covered 6138 6139 :=
  one (certified_pair (j:=6138) (d:=69) p603095293 p603095431 (by decide +kernel))
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p154849 : Nat.Prime 154849 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p1613 .nil))) (by decide +kernel)
private theorem p301645853 : Nat.Prime 301645853 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1), (154849, 1)]) (.cons p2 (.cons p487 (.cons p154849 .nil))) (by decide +kernel)
private theorem p603291707 : Nat.Prime 603291707 :=
  certified_prime (a:=2) (f:=[(2, 1), (301645853, 1)]) (.cons p2 (.cons p301645853 .nil)) (by decide +kernel)
private theorem p10773071 : Nat.Prime 10773071 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (17, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p823 .nil)))))) (by decide +kernel)
private theorem p603291977 : Nat.Prime 603291977 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (10773071, 1)]) (.cons p2 (.cons p7 (.cons p10773071 .nil))) (by decide +kernel)
private theorem row6139 : Covered 6139 6140 :=
  one (certified_pair (j:=6139) (d:=135) p603291707 p603291977 (by decide +kernel))
private theorem p8269 : Nat.Prime 8269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p603488159 : Nat.Prime 603488159 :=
  certified_prime (a:=21) (f:=[(2, 1), (7, 1), (13, 1), (401, 1), (8269, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p401 (.cons p8269 .nil))))) (by decide +kernel)
private theorem p967129 : Nat.Prime 967129 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (59, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p683 .nil)))) (by decide +kernel)
private theorem p11605549 : Nat.Prime 11605549 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (967129, 1)]) (.cons p2 (.cons p3 (.cons p967129 .nil))) (by decide +kernel)
private theorem p603488549 : Nat.Prime 603488549 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (11605549, 1)]) (.cons p2 (.cons p13 (.cons p11605549 .nil))) (by decide +kernel)
private theorem row6140 : Covered 6140 6141 :=
  one (certified_pair (j:=6140) (d:=195) p603488159 p603488549 (by decide +kernel))
private theorem p9146737 : Nat.Prime 9146737 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (31, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p683 .nil)))) (by decide +kernel)
private theorem p603684643 : Nat.Prime 603684643 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (9146737, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9146737 .nil)))) (by decide +kernel)
private theorem p299447 : Nat.Prime 299447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (73, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p293 .nil)))) (by decide +kernel)
private theorem p603685153 : Nat.Prime 603685153 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (299447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p299447 .nil)))) (by decide +kernel)
private theorem row6141 : Covered 6141 6142 :=
  one (certified_pair (j:=6141) (d:=255) p603684643 p603685153 (by decide +kernel))
private theorem p23203 : Nat.Prime 23203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p603881279 : Nat.Prime 603881279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (13, 2), (23203, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p23203 .nil))))) (by decide +kernel)
private theorem p603881669 : Nat.Prime 603881669 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (661, 1), (17569, 1)]) (.cons p2 (.cons p13 (.cons p661 (.cons p17569 .nil)))) (by decide +kernel)
private theorem row6142 : Covered 6142 6143 :=
  one (certified_pair (j:=6142) (d:=195) p603881279 p603881669 (by decide +kernel))
private theorem p63241 : Nat.Prime 63241 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p151019509 : Nat.Prime 151019509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1), (63241, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p63241 .nil)))) (by decide +kernel)
private theorem p604078037 : Nat.Prime 604078037 :=
  certified_prime (a:=2) (f:=[(2, 2), (151019509, 1)]) (.cons p2 (.cons p151019509 .nil)) (by decide +kernel)
private theorem p252541 : Nat.Prime 252541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p61 .nil))))) (by decide +kernel)
private theorem p11616887 : Nat.Prime 11616887 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (252541, 1)]) (.cons p2 (.cons p23 (.cons p252541 .nil))) (by decide +kernel)
private theorem p302039063 : Nat.Prime 302039063 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (11616887, 1)]) (.cons p2 (.cons p13 (.cons p11616887 .nil))) (by decide +kernel)
private theorem p604078127 : Nat.Prime 604078127 :=
  certified_prime (a:=5) (f:=[(2, 1), (302039063, 1)]) (.cons p2 (.cons p302039063 .nil)) (by decide +kernel)
private theorem row6143 : Covered 6143 6144 :=
  one (certified_pair (j:=6143) (d:=45) p604078037 p604078127 (by decide +kernel))

theorem block5632 : Covered 5632 6144 :=
  (join (join (join (join (join (join (join (join (join row5632 row5633) (join row5634 row5635)) (join (join row5636 row5637) (join row5638 row5639))) (join (join (join row5640 row5641) (join row5642 row5643)) (join (join row5644 row5645) (join row5646 row5647)))) (join (join (join (join row5648 row5649) (join row5650 row5651)) (join (join row5652 row5653) (join row5654 row5655))) (join (join (join row5656 row5657) (join row5658 row5659)) (join (join row5660 row5661) (join row5662 row5663))))) (join (join (join (join (join row5664 row5665) (join row5666 row5667)) (join (join row5668 row5669) (join row5670 row5671))) (join (join (join row5672 row5673) (join row5674 row5675)) (join (join row5676 row5677) (join row5678 row5679)))) (join (join (join (join row5680 row5681) (join row5682 row5683)) (join (join row5684 row5685) (join row5686 row5687))) (join (join (join row5688 row5689) (join row5690 row5691)) (join (join row5692 row5693) (join row5694 row5695)))))) (join (join (join (join (join (join row5696 row5697) (join row5698 row5699)) (join (join row5700 row5701) (join row5702 row5703))) (join (join (join row5704 row5705) (join row5706 row5707)) (join (join row5708 row5709) (join row5710 row5711)))) (join (join (join (join row5712 row5713) (join row5714 row5715)) (join (join row5716 row5717) (join row5718 row5719))) (join (join (join row5720 row5721) (join row5722 row5723)) (join (join row5724 row5725) (join row5726 row5727))))) (join (join (join (join (join row5728 row5729) (join row5730 row5731)) (join (join row5732 row5733) (join row5734 row5735))) (join (join (join row5736 row5737) (join row5738 row5739)) (join (join row5740 row5741) (join row5742 row5743)))) (join (join (join (join row5744 row5745) (join row5746 row5747)) (join (join row5748 row5749) (join row5750 row5751))) (join (join (join row5752 row5753) (join row5754 row5755)) (join (join row5756 row5757) (join row5758 row5759))))))) (join (join (join (join (join (join (join row5760 row5761) (join row5762 row5763)) (join (join row5764 row5765) (join row5766 row5767))) (join (join (join row5768 row5769) (join row5770 row5771)) (join (join row5772 row5773) (join row5774 row5775)))) (join (join (join (join row5776 row5777) (join row5778 row5779)) (join (join row5780 row5781) (join row5782 row5783))) (join (join (join row5784 row5785) (join row5786 row5787)) (join (join row5788 row5789) (join row5790 row5791))))) (join (join (join (join (join row5792 row5793) (join row5794 row5795)) (join (join row5796 row5797) (join row5798 row5799))) (join (join (join row5800 row5801) (join row5802 row5803)) (join (join row5804 row5805) (join row5806 row5807)))) (join (join (join (join row5808 row5809) (join row5810 row5811)) (join (join row5812 row5813) (join row5814 row5815))) (join (join (join row5816 row5817) (join row5818 row5819)) (join (join row5820 row5821) (join row5822 row5823)))))) (join (join (join (join (join (join row5824 row5825) (join row5826 row5827)) (join (join row5828 row5829) (join row5830 row5831))) (join (join (join row5832 row5833) (join row5834 row5835)) (join (join row5836 row5837) (join row5838 row5839)))) (join (join (join (join row5840 row5841) (join row5842 row5843)) (join (join row5844 row5845) (join row5846 row5847))) (join (join (join row5848 row5849) (join row5850 row5851)) (join (join row5852 row5853) (join row5854 row5855))))) (join (join (join (join (join row5856 row5857) (join row5858 row5859)) (join (join row5860 row5861) (join row5862 row5863))) (join (join (join row5864 row5865) (join row5866 row5867)) (join (join row5868 row5869) (join row5870 row5871)))) (join (join (join (join row5872 row5873) (join row5874 row5875)) (join (join row5876 row5877) (join row5878 row5879))) (join (join (join row5880 row5881) (join row5882 row5883)) (join (join row5884 row5885) (join row5886 row5887)))))))) (join (join (join (join (join (join (join (join row5888 row5889) (join row5890 row5891)) (join (join row5892 row5893) (join row5894 row5895))) (join (join (join row5896 row5897) (join row5898 row5899)) (join (join row5900 row5901) (join row5902 row5903)))) (join (join (join (join row5904 row5905) (join row5906 row5907)) (join (join row5908 row5909) (join row5910 row5911))) (join (join (join row5912 row5913) (join row5914 row5915)) (join (join row5916 row5917) (join row5918 row5919))))) (join (join (join (join (join row5920 row5921) (join row5922 row5923)) (join (join row5924 row5925) (join row5926 row5927))) (join (join (join row5928 row5929) (join row5930 row5931)) (join (join row5932 row5933) (join row5934 row5935)))) (join (join (join (join row5936 row5937) (join row5938 row5939)) (join (join row5940 row5941) (join row5942 row5943))) (join (join (join row5944 row5945) (join row5946 row5947)) (join (join row5948 row5949) (join row5950 row5951)))))) (join (join (join (join (join (join row5952 row5953) (join row5954 row5955)) (join (join row5956 row5957) (join row5958 row5959))) (join (join (join row5960 row5961) (join row5962 row5963)) (join (join row5964 row5965) (join row5966 row5967)))) (join (join (join (join row5968 row5969) (join row5970 row5971)) (join (join row5972 row5973) (join row5974 row5975))) (join (join (join row5976 row5977) (join row5978 row5979)) (join (join row5980 row5981) (join row5982 row5983))))) (join (join (join (join (join row5984 row5985) (join row5986 row5987)) (join (join row5988 row5989) (join row5990 row5991))) (join (join (join row5992 row5993) (join row5994 row5995)) (join (join row5996 row5997) (join row5998 row5999)))) (join (join (join (join row6000 row6001) (join row6002 row6003)) (join (join row6004 row6005) (join row6006 row6007))) (join (join (join row6008 row6009) (join row6010 row6011)) (join (join row6012 row6013) (join row6014 row6015))))))) (join (join (join (join (join (join (join row6016 row6017) (join row6018 row6019)) (join (join row6020 row6021) (join row6022 row6023))) (join (join (join row6024 row6025) (join row6026 row6027)) (join (join row6028 row6029) (join row6030 row6031)))) (join (join (join (join row6032 row6033) (join row6034 row6035)) (join (join row6036 row6037) (join row6038 row6039))) (join (join (join row6040 row6041) (join row6042 row6043)) (join (join row6044 row6045) (join row6046 row6047))))) (join (join (join (join (join row6048 row6049) (join row6050 row6051)) (join (join row6052 row6053) (join row6054 row6055))) (join (join (join row6056 row6057) (join row6058 row6059)) (join (join row6060 row6061) (join row6062 row6063)))) (join (join (join (join row6064 row6065) (join row6066 row6067)) (join (join row6068 row6069) (join row6070 row6071))) (join (join (join row6072 row6073) (join row6074 row6075)) (join (join row6076 row6077) (join row6078 row6079)))))) (join (join (join (join (join (join row6080 row6081) (join row6082 row6083)) (join (join row6084 row6085) (join row6086 row6087))) (join (join (join row6088 row6089) (join row6090 row6091)) (join (join row6092 row6093) (join row6094 row6095)))) (join (join (join (join row6096 row6097) (join row6098 row6099)) (join (join row6100 row6101) (join row6102 row6103))) (join (join (join row6104 row6105) (join row6106 row6107)) (join (join row6108 row6109) (join row6110 row6111))))) (join (join (join (join (join row6112 row6113) (join row6114 row6115)) (join (join row6116 row6117) (join row6118 row6119))) (join (join (join row6120 row6121) (join row6122 row6123)) (join (join row6124 row6125) (join row6126 row6127)))) (join (join (join (join row6128 row6129) (join row6130 row6131)) (join (join row6132 row6133) (join row6134 row6135))) (join (join (join row6136 row6137) (join row6138 row6139)) (join (join row6140 row6141) (join row6142 row6143)))))))))

end Erdos470PrimePairs.Finite
