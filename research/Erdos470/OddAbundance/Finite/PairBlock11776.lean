module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p41617 : Nat.Prime 41617 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p10986889 : Nat.Prime 10986889 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (11, 1), (41617, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41617 .nil)))) (by decide +kernel)
private theorem p2219351579 : Nat.Prime 2219351579 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (10986889, 1)]) (.cons p2 (.cons p101 (.cons p10986889 .nil))) (by decide +kernel)
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p2219352617 : Nat.Prime 2219352617 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (23, 1), (149, 1), (479, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p149 (.cons p479 .nil))))) (by decide +kernel)
private theorem row11776 : Covered 11776 11777 :=
  one (certified_pair (j:=11776) (d:=519) p2219351579 p2219352617 (by decide +kernel))
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4021247 : Nat.Prime 4021247 :=
  certified_prime (a:=5) (f:=[(2, 1), (1259, 1), (1597, 1)]) (.cons p2 (.cons p1259 (.cons p1597 .nil))) (by decide +kernel)
private theorem p554932087 : Nat.Prime 554932087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (4021247, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p4021247 .nil)))) (by decide +kernel)
private theorem p2219728349 : Nat.Prime 2219728349 :=
  certified_prime (a:=2) (f:=[(2, 2), (554932087, 1)]) (.cons p2 (.cons p554932087 .nil)) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p671831 : Nat.Prime 671831 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (23, 2), (127, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p127 .nil)))) (by decide +kernel)
private theorem p158552117 : Nat.Prime 158552117 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (671831, 1)]) (.cons p2 (.cons p59 (.cons p671831 .nil))) (by decide +kernel)
private theorem p2219729639 : Nat.Prime 2219729639 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (158552117, 1)]) (.cons p2 (.cons p7 (.cons p158552117 .nil))) (by decide +kernel)
private theorem row11777 : Covered 11777 11778 :=
  one (certified_pair (j:=11777) (d:=645) p2219728349 p2219729639 (by decide +kernel))
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p18047 : Nat.Prime 18047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1289, 1)]) (.cons p2 (.cons p7 (.cons p1289 .nil))) (by decide +kernel)
private theorem p2220105847 : Nat.Prime 2220105847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (101, 1), (18047, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p101 (.cons p18047 .nil)))))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p8387 : Nat.Prime 8387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p599 .nil))) (by decide +kernel)
private theorem p2220105997 : Nat.Prime 2220105997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (19, 1), (43, 1), (8387, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p8387 .nil))))) (by decide +kernel)
private theorem row11778 : Covered 11778 11779 :=
  one (certified_pair (j:=11778) (d:=75) p2220105847 p2220105997 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p186157 : Nat.Prime 186157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (5171, 1)]) (.cons p2 (.cons p3 (.cons p5171 .nil))) (by decide +kernel)
private theorem p1116943 : Nat.Prime 1116943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (186157, 1)]) (.cons p2 (.cons p3 (.cons p186157 .nil))) (by decide +kernel)
private theorem p1110241343 : Nat.Prime 1110241343 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (71, 1), (1116943, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p1116943 .nil)))) (by decide +kernel)
private theorem p2220482687 : Nat.Prime 2220482687 :=
  certified_prime (a:=5) (f:=[(2, 1), (1110241343, 1)]) (.cons p2 (.cons p1110241343 .nil)) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p79302967 : Nat.Prime 79302967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (331, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p331 (.cons p547 .nil))))) (by decide +kernel)
private theorem p2220483077 : Nat.Prime 2220483077 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (79302967, 1)]) (.cons p2 (.cons p7 (.cons p79302967 .nil))) (by decide +kernel)
private theorem row11779 : Covered 11779 11780 :=
  one (certified_pair (j:=11779) (d:=195) p2220482687 p2220483077 (by decide +kernel))
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p1703113 : Nat.Prime 1703113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2447 .nil)))) (by decide +kernel)
private theorem p6812453 : Nat.Prime 6812453 :=
  certified_prime (a:=2) (f:=[(2, 2), (1703113, 1)]) (.cons p2 (.cons p1703113 .nil)) (by decide +kernel)
private theorem p2220859679 : Nat.Prime 2220859679 :=
  certified_prime (a:=11) (f:=[(2, 1), (163, 1), (6812453, 1)]) (.cons p2 (.cons p163 (.cons p6812453 .nil))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p49697 : Nat.Prime 49697 :=
  certified_prime (a:=3) (f:=[(2, 5), (1553, 1)]) (.cons p2 (.cons p1553 .nil)) (by decide +kernel)
private theorem p4174549 : Nat.Prime 4174549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (49697, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p49697 .nil)))) (by decide +kernel)
private theorem p2220860069 : Nat.Prime 2220860069 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (4174549, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p4174549 .nil)))) (by decide +kernel)
private theorem row11780 : Covered 11780 11781 :=
  one (certified_pair (j:=11780) (d:=195) p2220859679 p2220860069 (by decide +kernel))
private theorem p27541 : Nat.Prime 27541 :=
  certified_prime (a:=19) (f:=[(2, 2), (3, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2221236733 : Nat.Prime 2221236733 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (47, 1), (27541, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p47 (.cons p27541 .nil)))))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p11218369 : Nat.Prime 11218369 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (7, 1), (17, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p491 .nil))))) (by decide +kernel)
private theorem p2221237063 : Nat.Prime 2221237063 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (11218369, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p11218369 .nil)))) (by decide +kernel)
private theorem row11781 : Covered 11781 11782 :=
  one (certified_pair (j:=11781) (d:=165) p2221236733 p2221237063 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p277701737 : Nat.Prime 277701737 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (829, 1), (3221, 1)]) (.cons p2 (.cons p13 (.cons p829 (.cons p3221 .nil)))) (by decide +kernel)
private theorem p2221613897 : Nat.Prime 2221613897 :=
  certified_prime (a:=3) (f:=[(2, 3), (277701737, 1)]) (.cons p2 (.cons p277701737 .nil)) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7417 : Nat.Prime 7417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2221614011 : Nat.Prime 2221614011 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (389, 1), (7417, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p389 (.cons p7417 .nil)))))) (by decide +kernel)
private theorem row11782 : Covered 11782 11783 :=
  one (certified_pair (j:=11782) (d:=57) p2221613897 p2221614011 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p10192619 : Nat.Prime 10192619 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (179, 1), (401, 1)]) (.cons p2 (.cons p71 (.cons p179 (.cons p401 .nil)))) (by decide +kernel)
private theorem p2221990943 : Nat.Prime 2221990943 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (10192619, 1)]) (.cons p2 (.cons p109 (.cons p10192619 .nil))) (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p18041 : Nat.Prime 18041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p36083 : Nat.Prime 36083 :=
  certified_prime (a:=2) (f:=[(2, 1), (18041, 1)]) (.cons p2 (.cons p18041 .nil)) (by decide +kernel)
private theorem p2221991141 : Nat.Prime 2221991141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3079, 1), (36083, 1)]) (.cons p2 (.cons p5 (.cons p3079 (.cons p36083 .nil)))) (by decide +kernel)
private theorem row11783 : Covered 11783 11784 :=
  one (certified_pair (j:=11783) (d:=99) p2221990943 p2221991141 (by decide +kernel))
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p486721 : Nat.Prime 486721 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 2), (5, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2222368087 : Nat.Prime 2222368087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1), (486721, 1)]) (.cons p2 (.cons p3 (.cons p761 (.cons p486721 .nil)))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p2222368237 : Nat.Prime 2222368237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (1489, 1), (3769, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1489 (.cons p3769 .nil))))) (by decide +kernel)
private theorem row11784 : Covered 11784 11785 :=
  one (certified_pair (j:=11784) (d:=75) p2222368087 p2222368237 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p297397 : Nat.Prime 297397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p751 .nil)))) (by decide +kernel)
private theorem p2222745179 : Nat.Prime 2222745179 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (101, 1), (297397, 1)]) (.cons p2 (.cons p37 (.cons p101 (.cons p297397 .nil)))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2222745449 : Nat.Prime 2222745449 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 2), (11, 1), (229, 1), (2251, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p229 (.cons p2251 .nil))))) (by decide +kernel)
private theorem row11785 : Covered 11785 11786 :=
  one (certified_pair (j:=11785) (d:=135) p2222745179 p2222745449 (by decide +kernel))
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p23581 : Nat.Prime 23581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p2223122357 : Nat.Prime 2223122357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (37, 1), (23581, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p23581 .nil))))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4393523 : Nat.Prime 4393523 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (83, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p83 (.cons p199 .nil))))) (by decide +kernel)
private theorem p2223122639 : Nat.Prime 2223122639 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (23, 1), (4393523, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p4393523 .nil)))) (by decide +kernel)
private theorem row11786 : Covered 11786 11787 :=
  one (certified_pair (j:=11786) (d:=141) p2223122357 p2223122639 (by decide +kernel))
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p295993 : Nat.Prime 295993 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (4111, 1)]) (.cons p2 (.cons p3 (.cons p4111 .nil))) (by decide +kernel)
private theorem p2223499417 : Nat.Prime 2223499417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (313, 1), (295993, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p295993 .nil)))) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p19489 : Nat.Prime 19489 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2223500011 : Nat.Prime 2223500011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3803, 1), (19489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3803 (.cons p19489 .nil))))) (by decide +kernel)
private theorem row11787 : Covered 11787 11788 :=
  one (certified_pair (j:=11787) (d:=297) p2223499417 p2223500011 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p362431 : Nat.Prime 362431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (4027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4027 .nil)))) (by decide +kernel)
private theorem p2223876617 : Nat.Prime 2223876617 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (59, 1), (362431, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p362431 .nil)))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p9533 : Nat.Prime 9533 :=
  certified_prime (a:=2) (f:=[(2, 2), (2383, 1)]) (.cons p2 (.cons p2383 .nil)) (by decide +kernel)
private theorem p2223877307 : Nat.Prime 2223877307 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (877, 1), (9533, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p877 (.cons p9533 .nil))))) (by decide +kernel)
private theorem row11788 : Covered 11788 11789 :=
  one (certified_pair (j:=11788) (d:=345) p2223876617 p2223877307 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p14489 : Nat.Prime 14489 :=
  certified_prime (a:=3) (f:=[(2, 3), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p28979 : Nat.Prime 28979 :=
  certified_prime (a:=2) (f:=[(2, 1), (14489, 1)]) (.cons p2 (.cons p14489 .nil)) (by decide +kernel)
private theorem p38377 : Nat.Prime 38377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2224254167 : Nat.Prime 2224254167 :=
  certified_prime (a:=5) (f:=[(2, 1), (28979, 1), (38377, 1)]) (.cons p2 (.cons p28979 (.cons p38377 .nil))) (by decide +kernel)
private theorem p47381 : Nat.Prime 47381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p103 .nil)))) (by decide +kernel)
private theorem p3411433 : Nat.Prime 3411433 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (47381, 1)]) (.cons p2 (.cons p3 (.cons p47381 .nil))) (by decide +kernel)
private theorem p2224254317 : Nat.Prime 2224254317 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1), (3411433, 1)]) (.cons p2 (.cons p163 (.cons p3411433 .nil))) (by decide +kernel)
private theorem row11789 : Covered 11789 11790 :=
  one (certified_pair (j:=11789) (d:=75) p2224254167 p2224254317 (by decide +kernel))
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p2224631527 : Nat.Prime 2224631527 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (877, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p877 (.cons p1913 .nil)))))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p78553 : Nat.Prime 78553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p314213 : Nat.Prime 314213 :=
  certified_prime (a:=2) (f:=[(2, 2), (78553, 1)]) (.cons p2 (.cons p78553 .nil)) (by decide +kernel)
private theorem p628427 : Nat.Prime 628427 :=
  certified_prime (a:=2) (f:=[(2, 1), (314213, 1)]) (.cons p2 (.cons p314213 .nil)) (by decide +kernel)
private theorem p2224631581 : Nat.Prime 2224631581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (59, 1), (628427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p628427 .nil))))) (by decide +kernel)
private theorem row11790 : Covered 11790 11791 :=
  one (certified_pair (j:=11790) (d:=27) p2224631527 p2224631581 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p108643 : Nat.Prime 108643 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p953 .nil)))) (by decide +kernel)
private theorem p17382881 : Nat.Prime 17382881 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (108643, 1)]) (.cons p2 (.cons p5 (.cons p108643 .nil))) (by decide +kernel)
private theorem p2225008769 : Nat.Prime 2225008769 :=
  certified_prime (a:=3) (f:=[(2, 7), (17382881, 1)]) (.cons p2 (.cons p17382881 .nil)) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p15817 : Nat.Prime 15817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p659 .nil))) (by decide +kernel)
private theorem p1112504513 : Nat.Prime 1112504513 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (157, 1), (15817, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p15817 .nil)))) (by decide +kernel)
private theorem p2225009027 : Nat.Prime 2225009027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1112504513, 1)]) (.cons p2 (.cons p1112504513 .nil)) (by decide +kernel)
private theorem row11791 : Covered 11791 11792 :=
  one (certified_pair (j:=11791) (d:=129) p2225008769 p2225009027 (by decide +kernel))
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p670297 : Nat.Prime 670297 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2539 .nil)))) (by decide +kernel)
private theorem p111269303 : Nat.Prime 111269303 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (670297, 1)]) (.cons p2 (.cons p83 (.cons p670297 .nil))) (by decide +kernel)
private theorem p2225386061 : Nat.Prime 2225386061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (111269303, 1)]) (.cons p2 (.cons p5 (.cons p111269303 .nil))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p146407 : Nat.Prime 146407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (1877, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1877 .nil)))) (by decide +kernel)
private theorem p27817331 : Nat.Prime 27817331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (146407, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p146407 .nil)))) (by decide +kernel)
private theorem p556346621 : Nat.Prime 556346621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (27817331, 1)]) (.cons p2 (.cons p5 (.cons p27817331 .nil))) (by decide +kernel)
private theorem p1112693243 : Nat.Prime 1112693243 :=
  certified_prime (a:=2) (f:=[(2, 1), (556346621, 1)]) (.cons p2 (.cons p556346621 .nil)) (by decide +kernel)
private theorem p2225386487 : Nat.Prime 2225386487 :=
  certified_prime (a:=5) (f:=[(2, 1), (1112693243, 1)]) (.cons p2 (.cons p1112693243 .nil)) (by decide +kernel)
private theorem row11792 : Covered 11792 11793 :=
  one (certified_pair (j:=11792) (d:=213) p2225386061 p2225386487 (by decide +kernel))
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p8641 : Nat.Prime 8641 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p155539 : Nat.Prime 155539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (8641, 1)]) (.cons p2 (.cons p3 (.cons p8641 .nil))) (by decide +kernel)
private theorem p2225763091 : Nat.Prime 2225763091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (53, 1), (155539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p155539 .nil))))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p128449 : Nat.Prime 128449 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p2225764273 : Nat.Prime 2225764273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 2), (128449, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p128449 .nil)))) (by decide +kernel)
private theorem row11793 : Covered 11793 11794 :=
  one (certified_pair (j:=11793) (d:=591) p2225763091 p2225764273 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p92755877 : Nat.Prime 92755877 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (347, 1), (3931, 1)]) (.cons p2 (.cons p17 (.cons p347 (.cons p3931 .nil)))) (by decide +kernel)
private theorem p556535263 : Nat.Prime 556535263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (92755877, 1)]) (.cons p2 (.cons p3 (.cons p92755877 .nil))) (by decide +kernel)
private theorem p2226141053 : Nat.Prime 2226141053 :=
  certified_prime (a:=2) (f:=[(2, 2), (556535263, 1)]) (.cons p2 (.cons p556535263 .nil)) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p2226141191 : Nat.Prime 2226141191 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (1511, 1), (1619, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p1511 (.cons p1619 .nil)))))) (by decide +kernel)
private theorem row11794 : Covered 11794 11795 :=
  one (certified_pair (j:=11794) (d:=69) p2226141053 p2226141191 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2226518561 : Nat.Prime 2226518561 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (17, 1), (337, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p337 (.cons p347 .nil)))))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p13841 : Nat.Prime 13841 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p1113259313 : Nat.Prime 1113259313 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (457, 1), (13841, 1)]) (.cons p2 (.cons p11 (.cons p457 (.cons p13841 .nil)))) (by decide +kernel)
private theorem p2226518627 : Nat.Prime 2226518627 :=
  certified_prime (a:=2) (f:=[(2, 1), (1113259313, 1)]) (.cons p2 (.cons p1113259313 .nil)) (by decide +kernel)
private theorem row11795 : Covered 11795 11796 :=
  one (certified_pair (j:=11795) (d:=33) p2226518561 p2226518627 (by decide +kernel))
private theorem p519817 : Nat.Prime 519817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 2), (179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 .nil)))) (by decide +kernel)
private theorem p123716447 : Nat.Prime 123716447 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (519817, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p519817 .nil)))) (by decide +kernel)
private theorem p2226896047 : Nat.Prime 2226896047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (123716447, 1)]) (.cons p2 (.cons p3 (.cons p123716447 .nil))) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p178781 : Nat.Prime 178781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1277 .nil)))) (by decide +kernel)
private theorem p185574679 : Nat.Prime 185574679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1), (178781, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p178781 .nil)))) (by decide +kernel)
private theorem p2226896149 : Nat.Prime 2226896149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (185574679, 1)]) (.cons p2 (.cons p3 (.cons p185574679 .nil))) (by decide +kernel)
private theorem row11796 : Covered 11796 11797 :=
  one (certified_pair (j:=11796) (d:=51) p2226896047 p2226896149 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p2227273277 : Nat.Prime 2227273277 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (733, 1), (4391, 1)]) (.cons p2 (.cons p173 (.cons p733 (.cons p4391 .nil)))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p1333697 : Nat.Prime 1333697 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (13, 1), (229, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p229 .nil)))) (by decide +kernel)
private theorem p2227273991 : Nat.Prime 2227273991 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (167, 1), (1333697, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p1333697 .nil)))) (by decide +kernel)
private theorem row11797 : Covered 11797 11798 :=
  one (certified_pair (j:=11797) (d:=357) p2227273277 p2227273991 (by decide +kernel))
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p23593 : Nat.Prime 23593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p983 .nil))) (by decide +kernel)
private theorem p2227651061 : Nat.Prime 2227651061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (4721, 1), (23593, 1)]) (.cons p2 (.cons p5 (.cons p4721 (.cons p23593 .nil)))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p159117953 : Nat.Prime 159117953 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (257, 1), (691, 1)]) (.cons p2 (.cons p7 (.cons p257 (.cons p691 .nil)))) (by decide +kernel)
private theorem p2227651343 : Nat.Prime 2227651343 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (159117953, 1)]) (.cons p2 (.cons p7 (.cons p159117953 .nil))) (by decide +kernel)
private theorem row11798 : Covered 11798 11799 :=
  one (certified_pair (j:=11798) (d:=141) p2227651061 p2227651343 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p371338007 : Nat.Prime 371338007 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (73, 1), (179, 1), (1093, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p179 (.cons p1093 .nil))))) (by decide +kernel)
private theorem p2228028043 : Nat.Prime 2228028043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (371338007, 1)]) (.cons p2 (.cons p3 (.cons p371338007 .nil))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p4967 : Nat.Prime 4967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p13 (.cons p191 .nil))) (by decide +kernel)
private theorem p69539 : Nat.Prime 69539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4967, 1)]) (.cons p2 (.cons p7 (.cons p4967 .nil))) (by decide +kernel)
private theorem p2228029561 : Nat.Prime 2228029561 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (89, 1), (69539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p69539 .nil))))) (by decide +kernel)
private theorem row11799 : Covered 11799 11800 :=
  one (certified_pair (j:=11799) (d:=759) p2228028043 p2228029561 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p8539 : Nat.Prime 8539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p32621 : Nat.Prime 32621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p557101439 : Nat.Prime 557101439 :=
  certified_prime (a:=11) (f:=[(2, 1), (8539, 1), (32621, 1)]) (.cons p2 (.cons p8539 (.cons p32621 .nil))) (by decide +kernel)
private theorem p1114202879 : Nat.Prime 1114202879 :=
  certified_prime (a:=11) (f:=[(2, 1), (557101439, 1)]) (.cons p2 (.cons p557101439 .nil)) (by decide +kernel)
private theorem p2228405759 : Nat.Prime 2228405759 :=
  certified_prime (a:=13) (f:=[(2, 1), (1114202879, 1)]) (.cons p2 (.cons p1114202879 .nil)) (by decide +kernel)
private theorem p14009 : Nat.Prime 14009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p28019 : Nat.Prime 28019 :=
  certified_prime (a:=2) (f:=[(2, 1), (14009, 1)]) (.cons p2 (.cons p14009 .nil)) (by decide +kernel)
private theorem p2228407109 : Nat.Prime 2228407109 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (337, 1), (28019, 1)]) (.cons p2 (.cons p59 (.cons p337 (.cons p28019 .nil)))) (by decide +kernel)
private theorem row11800 : Covered 11800 11801 :=
  one (certified_pair (j:=11800) (d:=675) p2228405759 p2228407109 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p101641 : Nat.Prime 101641 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p2228783849 : Nat.Prime 2228783849 :=
  certified_prime (a:=3) (f:=[(2, 3), (2741, 1), (101641, 1)]) (.cons p2 (.cons p2741 (.cons p101641 .nil))) (by decide +kernel)
private theorem p286771 : Nat.Prime 286771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p79 .nil))))) (by decide +kernel)
private theorem p16632719 : Nat.Prime 16632719 :=
  certified_prime (a:=11) (f:=[(2, 1), (29, 1), (286771, 1)]) (.cons p2 (.cons p29 (.cons p286771 .nil))) (by decide +kernel)
private theorem p2228784347 : Nat.Prime 2228784347 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (16632719, 1)]) (.cons p2 (.cons p67 (.cons p16632719 .nil))) (by decide +kernel)
private theorem row11801 : Covered 11801 11802 :=
  one (certified_pair (j:=11801) (d:=249) p2228783849 p2228784347 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p16057 : Nat.Prime 16057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p2229161197 : Nat.Prime 2229161197 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (23, 1), (503, 1), (16057, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p503 (.cons p16057 .nil))))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p2229162391 : Nat.Prime 2229162391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (7, 2), (13, 2), (997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p997 .nil)))))) (by decide +kernel)
private theorem row11802 : Covered 11802 11803 :=
  one (certified_pair (j:=11802) (d:=597) p2229161197 p2229162391 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p32257 : Nat.Prime 32257 :=
  certified_prime (a:=15) (f:=[(2, 9), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2229539327 : Nat.Prime 2229539327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (4937, 1), (32257, 1)]) (.cons p2 (.cons p7 (.cons p4937 (.cons p32257 .nil)))) (by decide +kernel)
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p2229539717 : Nat.Prime 2229539717 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (3307, 1), (5437, 1)]) (.cons p2 (.cons p31 (.cons p3307 (.cons p5437 .nil)))) (by decide +kernel)
private theorem row11803 : Covered 11803 11804 :=
  one (certified_pair (j:=11803) (d:=195) p2229539327 p2229539717 (by decide +kernel))
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1114958441 : Nat.Prime 1114958441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (47, 1), (71, 1), (8353, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p71 (.cons p8353 .nil))))) (by decide +kernel)
private theorem p2229916883 : Nat.Prime 2229916883 :=
  certified_prime (a:=2) (f:=[(2, 1), (1114958441, 1)]) (.cons p2 (.cons p1114958441 .nil)) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p8167 : Nat.Prime 8167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p2229917681 : Nat.Prime 2229917681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (3413, 1), (8167, 1)]) (.cons p2 (.cons p5 (.cons p3413 (.cons p8167 .nil)))) (by decide +kernel)
private theorem row11804 : Covered 11804 11805 :=
  one (certified_pair (j:=11804) (d:=399) p2229916883 p2229917681 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1858579 : Nat.Prime 1858579 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (307, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p185857901 : Nat.Prime 185857901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (1858579, 1)]) (.cons p2 (.cons p5 (.cons p1858579 .nil))) (by decide +kernel)
private theorem p371715803 : Nat.Prime 371715803 :=
  certified_prime (a:=2) (f:=[(2, 1), (185857901, 1)]) (.cons p2 (.cons p185857901 .nil)) (by decide +kernel)
private theorem p2230294819 : Nat.Prime 2230294819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (371715803, 1)]) (.cons p2 (.cons p3 (.cons p371715803 .nil))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p7744081 : Nat.Prime 7744081 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (41, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p787 .nil))))) (by decide +kernel)
private theorem p2230295329 : Nat.Prime 2230295329 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (7744081, 1)]) (.cons p2 (.cons p3 (.cons p7744081 .nil))) (by decide +kernel)
private theorem row11805 : Covered 11805 11806 :=
  one (certified_pair (j:=11805) (d:=255) p2230294819 p2230295329 (by decide +kernel))
private theorem p205327 : Nat.Prime 205327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p61 .nil))))) (by decide +kernel)
private theorem p2230672529 : Nat.Prime 2230672529 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (97, 1), (205327, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p205327 .nil)))) (by decide +kernel)
private theorem p10828511 : Nat.Prime 10828511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 4), (11, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem p2230673267 : Nat.Prime 2230673267 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (10828511, 1)]) (.cons p2 (.cons p103 (.cons p10828511 .nil))) (by decide +kernel)
private theorem row11806 : Covered 11806 11807 :=
  one (certified_pair (j:=11806) (d:=369) p2230672529 p2230673267 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p288697 : Nat.Prime 288697 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (23, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p523 .nil)))) (by decide +kernel)
private theorem p6928729 : Nat.Prime 6928729 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (288697, 1)]) (.cons p2 (.cons p3 (.cons p288697 .nil))) (by decide +kernel)
private theorem p2231050739 : Nat.Prime 2231050739 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (6928729, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p6928729 .nil)))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p331213 : Nat.Prime 331213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (3943, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3943 .nil)))) (by decide +kernel)
private theorem p2231050769 : Nat.Prime 2231050769 :=
  certified_prime (a:=3) (f:=[(2, 4), (421, 1), (331213, 1)]) (.cons p2 (.cons p421 (.cons p331213 .nil))) (by decide +kernel)
private theorem row11807 : Covered 11807 11808 :=
  one (certified_pair (j:=11807) (d:=15) p2231050739 p2231050769 (by decide +kernel))
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p57839 : Nat.Prime 57839 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 2), (239, 1)]) (.cons p2 (.cons p11 (.cons p239 .nil))) (by decide +kernel)
private theorem p2231428621 : Nat.Prime 2231428621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (643, 1), (57839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p643 (.cons p57839 .nil))))) (by decide +kernel)
private theorem p8779 : Nat.Prime 8779 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p2231428663 : Nat.Prime 2231428663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (523, 1), (8779, 1)]) (.cons p2 (.cons p3 (.cons p523 (.cons p8779 .nil)))) (by decide +kernel)
private theorem row11808 : Covered 11808 11809 :=
  one (certified_pair (j:=11808) (d:=21) p2231428621 p2231428663 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p104701 : Nat.Prime 104701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 .nil)))) (by decide +kernel)
private theorem p2231806517 : Nat.Prime 2231806517 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 2), (104701, 1)]) (.cons p2 (.cons p73 (.cons p104701 .nil))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p755009 : Nat.Prime 755009 :=
  certified_prime (a:=3) (f:=[(2, 6), (47, 1), (251, 1)]) (.cons p2 (.cons p47 (.cons p251 .nil))) (by decide +kernel)
private theorem p1115903303 : Nat.Prime 1115903303 :=
  certified_prime (a:=5) (f:=[(2, 1), (739, 1), (755009, 1)]) (.cons p2 (.cons p739 (.cons p755009 .nil))) (by decide +kernel)
private theorem p2231806607 : Nat.Prime 2231806607 :=
  certified_prime (a:=5) (f:=[(2, 1), (1115903303, 1)]) (.cons p2 (.cons p1115903303 .nil)) (by decide +kernel)
private theorem row11809 : Covered 11809 11810 :=
  one (certified_pair (j:=11809) (d:=45) p2231806517 p2231806607 (by decide +kernel))
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p2232184457 : Nat.Prime 2232184457 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (131, 1), (349, 1), (359, 1)]) (.cons p2 (.cons p17 (.cons p131 (.cons p349 (.cons p359 .nil))))) (by decide +kernel)
private theorem p2232184571 : Nat.Prime 2232184571 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (53, 1), (83, 1), (659, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p53 (.cons p83 (.cons p659 .nil))))))) (by decide +kernel)
private theorem row11810 : Covered 11810 11811 :=
  one (certified_pair (j:=11810) (d:=57) p2232184457 p2232184571 (by decide +kernel))
private theorem p83579 : Nat.Prime 83579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (131, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p131 .nil)))) (by decide +kernel)
private theorem p2232562249 : Nat.Prime 2232562249 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (7, 1), (53, 1), (83579, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p83579 .nil))))) (by decide +kernel)
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p87121 : Nat.Prime 87121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2232562747 : Nat.Prime 2232562747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4271, 1), (87121, 1)]) (.cons p2 (.cons p3 (.cons p4271 (.cons p87121 .nil)))) (by decide +kernel)
private theorem row11811 : Covered 11811 11812 :=
  one (certified_pair (j:=11811) (d:=249) p2232562249 p2232562747 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p19531 : Nat.Prime 19531 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p2232940169 : Nat.Prime 2232940169 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (461, 1), (19531, 1)]) (.cons p2 (.cons p31 (.cons p461 (.cons p19531 .nil)))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p215161 : Nat.Prime 215161 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p163 .nil))))) (by decide +kernel)
private theorem p2232940859 : Nat.Prime 2232940859 :=
  certified_prime (a:=2) (f:=[(2, 1), (5189, 1), (215161, 1)]) (.cons p2 (.cons p5189 (.cons p215161 .nil))) (by decide +kernel)
private theorem row11812 : Covered 11812 11813 :=
  one (certified_pair (j:=11812) (d:=345) p2232940169 p2232940859 (by decide +kernel))
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p5477 : Nat.Prime 5477 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p131449 : Nat.Prime 131449 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5477, 1)]) (.cons p2 (.cons p3 (.cons p5477 .nil))) (by decide +kernel)
private theorem p2233318511 : Nat.Prime 2233318511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1699, 1), (131449, 1)]) (.cons p2 (.cons p5 (.cons p1699 (.cons p131449 .nil)))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p41263 : Nat.Prime 41263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2233318613 : Nat.Prime 2233318613 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (1933, 1), (41263, 1)]) (.cons p2 (.cons p7 (.cons p1933 (.cons p41263 .nil)))) (by decide +kernel)
private theorem row11813 : Covered 11813 11814 :=
  one (certified_pair (j:=11813) (d:=51) p2233318511 p2233318613 (by decide +kernel))
private theorem p18749 : Nat.Prime 18749 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (109, 1)]) (.cons p2 (.cons p43 (.cons p109 .nil))) (by decide +kernel)
private theorem p149993 : Nat.Prime 149993 :=
  certified_prime (a:=3) (f:=[(2, 3), (18749, 1)]) (.cons p2 (.cons p18749 .nil)) (by decide +kernel)
private theorem p2233695757 : Nat.Prime 2233695757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (73, 1), (149993, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p73 (.cons p149993 .nil))))) (by decide +kernel)
private theorem p430883 : Nat.Prime 430883 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p41364769 : Nat.Prime 41364769 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (430883, 1)]) (.cons p2 (.cons p3 (.cons p430883 .nil))) (by decide +kernel)
private theorem p2233697527 : Nat.Prime 2233697527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (41364769, 1)]) (.cons p2 (.cons p3 (.cons p41364769 .nil))) (by decide +kernel)
private theorem row11814 : Covered 11814 11815 :=
  one (certified_pair (j:=11814) (d:=885) p2233695757 p2233697527 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p6563 : Nat.Prime 6563 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p193 .nil))) (by decide +kernel)
private theorem p748183 : Nat.Prime 748183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (6563, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6563 .nil)))) (by decide +kernel)
private theorem p2234074439 : Nat.Prime 2234074439 :=
  certified_prime (a:=7) (f:=[(2, 1), (1493, 1), (748183, 1)]) (.cons p2 (.cons p1493 (.cons p748183 .nil))) (by decide +kernel)
private theorem p8336101 : Nat.Prime 8336101 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (37, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p751 .nil))))) (by decide +kernel)
private theorem p2234075069 : Nat.Prime 2234075069 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (8336101, 1)]) (.cons p2 (.cons p67 (.cons p8336101 .nil))) (by decide +kernel)
private theorem row11815 : Covered 11815 11816 :=
  one (certified_pair (j:=11815) (d:=315) p2234074439 p2234075069 (by decide +kernel))
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p2234452793 : Nat.Prime 2234452793 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 2), (13, 1), (37, 1), (4799, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p37 (.cons p4799 .nil))))) (by decide +kernel)
private theorem p18451 : Nat.Prime 18451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2234453003 : Nat.Prime 2234453003 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (401, 1), (18451, 1)]) (.cons p2 (.cons p151 (.cons p401 (.cons p18451 .nil)))) (by decide +kernel)
private theorem row11816 : Covered 11816 11817 :=
  one (certified_pair (j:=11816) (d:=105) p2234452793 p2234453003 (by decide +kernel))
private theorem p4243 : Nat.Prime 4243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p2234830531 : Nat.Prime 2234830531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (97, 1), (181, 1), (4243, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p181 (.cons p4243 .nil)))))) (by decide +kernel)
private theorem p2234831617 : Nat.Prime 2234831617 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 2), (23, 1), (181, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p181 (.cons p233 .nil))))) (by decide +kernel)
private theorem row11817 : Covered 11817 11818 :=
  one (certified_pair (j:=11817) (d:=543) p2234830531 p2234831617 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p2235209243 : Nat.Prime 2235209243 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1), (1163, 1), (1283, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p1163 (.cons p1283 .nil))))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p19289 : Nat.Prime 19289 :=
  certified_prime (a:=3) (f:=[(2, 3), (2411, 1)]) (.cons p2 (.cons p2411 .nil)) (by decide +kernel)
private theorem p2235209321 : Nat.Prime 2235209321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2897, 1), (19289, 1)]) (.cons p2 (.cons p5 (.cons p2897 (.cons p19289 .nil)))) (by decide +kernel)
private theorem row11818 : Covered 11818 11819 :=
  one (certified_pair (j:=11818) (d:=39) p2235209243 p2235209321 (by decide +kernel))
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p337091 : Nat.Prime 337091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (2593, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2593 .nil)))) (by decide +kernel)
private theorem p2235587513 : Nat.Prime 2235587513 :=
  certified_prime (a:=3) (f:=[(2, 3), (829, 1), (337091, 1)]) (.cons p2 (.cons p829 (.cons p337091 .nil))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p2235587531 : Nat.Prime 2235587531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 3), (101, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p101 (.cons p1663 .nil))))) (by decide +kernel)
private theorem row11819 : Covered 11819 11820 :=
  one (certified_pair (j:=11819) (d:=9) p2235587513 p2235587531 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p2235965491 : Nat.Prime 2235965491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (383, 1), (5897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p383 (.cons p5897 .nil)))))) (by decide +kernel)
private theorem p511897 : Nat.Prime 511897 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p277 .nil))))) (by decide +kernel)
private theorem p2235966097 : Nat.Prime 2235966097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (511897, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p511897 .nil))))) (by decide +kernel)
private theorem row11820 : Covered 11820 11821 :=
  one (certified_pair (j:=11820) (d:=303) p2235965491 p2235966097 (by decide +kernel))
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p2236344017 : Nat.Prime 2236344017 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (41, 1), (127, 1), (1579, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p127 (.cons p1579 .nil))))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p2236344179 : Nat.Prime 2236344179 :=
  certified_prime (a:=2) (f:=[(2, 1), (449, 1), (659, 1), (3779, 1)]) (.cons p2 (.cons p449 (.cons p659 (.cons p3779 .nil)))) (by decide +kernel)
private theorem row11821 : Covered 11821 11822 :=
  one (certified_pair (j:=11821) (d:=81) p2236344017 p2236344179 (by decide +kernel))
private theorem p24197 : Nat.Prime 24197 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (263, 1)]) (.cons p2 (.cons p23 (.cons p263 .nil))) (by decide +kernel)
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p46219 : Nat.Prime 46219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7703, 1)]) (.cons p2 (.cons p3 (.cons p7703 .nil))) (by decide +kernel)
private theorem p2236722287 : Nat.Prime 2236722287 :=
  certified_prime (a:=5) (f:=[(2, 1), (24197, 1), (46219, 1)]) (.cons p2 (.cons p24197 (.cons p46219 .nil))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p111836129 : Nat.Prime 111836129 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (419, 1), (439, 1)]) (.cons p2 (.cons p19 (.cons p419 (.cons p439 .nil)))) (by decide +kernel)
private theorem p2236722581 : Nat.Prime 2236722581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (111836129, 1)]) (.cons p2 (.cons p5 (.cons p111836129 .nil))) (by decide +kernel)
private theorem row11822 : Covered 11822 11823 :=
  one (certified_pair (j:=11822) (d:=147) p2236722287 p2236722581 (by decide +kernel))
private theorem p372850111 : Nat.Prime 372850111 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (37, 1), (71, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p37 (.cons p71 (.cons p83 .nil))))))) (by decide +kernel)
private theorem p2237100667 : Nat.Prime 2237100667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (372850111, 1)]) (.cons p2 (.cons p3 (.cons p372850111 .nil))) (by decide +kernel)
private theorem p104851 : Nat.Prime 104851 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p2237100937 : Nat.Prime 2237100937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (127, 1), (104851, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p104851 .nil))))) (by decide +kernel)
private theorem row11823 : Covered 11823 11824 :=
  one (certified_pair (j:=11823) (d:=135) p2237100667 p2237100937 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p43028443 : Nat.Prime 43028443 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (463, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p2237479037 : Nat.Prime 2237479037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43028443, 1)]) (.cons p2 (.cons p13 (.cons p43028443 .nil))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p420737 : Nat.Prime 420737 :=
  certified_prime (a:=3) (f:=[(2, 7), (19, 1), (173, 1)]) (.cons p2 (.cons p19 (.cons p173 .nil))) (by decide +kernel)
private theorem p2237479367 : Nat.Prime 2237479367 :=
  certified_prime (a:=5) (f:=[(2, 1), (2659, 1), (420737, 1)]) (.cons p2 (.cons p2659 (.cons p420737 .nil))) (by decide +kernel)
private theorem row11824 : Covered 11824 11825 :=
  one (certified_pair (j:=11824) (d:=165) p2237479037 p2237479367 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p2237857469 : Nat.Prime 2237857469 :=
  certified_prime (a:=10) (f:=[(2, 2), (7, 1), (11, 1), (19, 1), (61, 1), (6269, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p61 (.cons p6269 .nil)))))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p5983577 : Nat.Prime 5983577 :=
  certified_prime (a:=3) (f:=[(2, 3), (113, 1), (6619, 1)]) (.cons p2 (.cons p113 (.cons p6619 .nil))) (by decide +kernel)
private theorem p2237857799 : Nat.Prime 2237857799 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (17, 1), (5983577, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p5983577 .nil)))) (by decide +kernel)
private theorem row11825 : Covered 11825 11826 :=
  one (certified_pair (j:=11825) (d:=165) p2237857469 p2237857799 (by decide +kernel))
private theorem p91163 : Nat.Prime 91163 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2399, 1)]) (.cons p2 (.cons p19 (.cons p2399 .nil))) (by decide +kernel)
private theorem p1093957 : Nat.Prime 1093957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (91163, 1)]) (.cons p2 (.cons p3 (.cons p91163 .nil))) (by decide +kernel)
private theorem p2238236023 : Nat.Prime 2238236023 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (1093957, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p1093957 .nil))))) (by decide +kernel)
private theorem p481963 : Nat.Prime 481963 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p167 .nil))))) (by decide +kernel)
private theorem p2238236173 : Nat.Prime 2238236173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (43, 1), (481963, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p481963 .nil)))) (by decide +kernel)
private theorem row11826 : Covered 11826 11827 :=
  one (certified_pair (j:=11826) (d:=75) p2238236023 p2238236173 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p26647 : Nat.Prime 26647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4441, 1)]) (.cons p2 (.cons p3 (.cons p4441 .nil))) (by decide +kernel)
private theorem p2238614471 : Nat.Prime 2238614471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (271, 1), (26647, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p271 (.cons p26647 .nil))))) (by decide +kernel)
private theorem p108439 : Nat.Prime 108439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2238614717 : Nat.Prime 2238614717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (397, 1), (108439, 1)]) (.cons p2 (.cons p13 (.cons p397 (.cons p108439 .nil)))) (by decide +kernel)
private theorem row11827 : Covered 11827 11828 :=
  one (certified_pair (j:=11827) (d:=123) p2238614471 p2238614717 (by decide +kernel))
private theorem p12853 : Nat.Prime 12853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p111949631 : Nat.Prime 111949631 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (67, 1), (12853, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p67 (.cons p12853 .nil))))) (by decide +kernel)
private theorem p2238992621 : Nat.Prime 2238992621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (111949631, 1)]) (.cons p2 (.cons p5 (.cons p111949631 .nil))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p16477 : Nat.Prime 16477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p1373 .nil))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p67943 : Nat.Prime 67943 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p211 .nil)))) (by decide +kernel)
private theorem p2238993623 : Nat.Prime 2238993623 :=
  certified_prime (a:=5) (f:=[(2, 1), (16477, 1), (67943, 1)]) (.cons p2 (.cons p16477 (.cons p67943 .nil))) (by decide +kernel)
private theorem row11828 : Covered 11828 11829 :=
  one (certified_pair (j:=11828) (d:=501) p2238992621 p2238993623 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p25763 : Nat.Prime 25763 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1171, 1)]) (.cons p2 (.cons p11 (.cons p1171 .nil))) (by decide +kernel)
private theorem p2239371487 : Nat.Prime 2239371487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (439, 1), (25763, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p439 (.cons p25763 .nil))))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p274837 : Nat.Prime 274837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p619 .nil)))) (by decide +kernel)
private theorem p2239371877 : Nat.Prime 2239371877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (97, 1), (274837, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p274837 .nil))))) (by decide +kernel)
private theorem row11829 : Covered 11829 11830 :=
  one (certified_pair (j:=11829) (d:=195) p2239371487 p2239371877 (by decide +kernel))
private theorem p605993 : Nat.Prime 605993 :=
  certified_prime (a:=3) (f:=[(2, 3), (211, 1), (359, 1)]) (.cons p2 (.cons p211 (.cons p359 .nil))) (by decide +kernel)
private theorem p39995539 : Nat.Prime 39995539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (605993, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p605993 .nil)))) (by decide +kernel)
private theorem p159982157 : Nat.Prime 159982157 :=
  certified_prime (a:=2) (f:=[(2, 2), (39995539, 1)]) (.cons p2 (.cons p39995539 .nil)) (by decide +kernel)
private theorem p2239750199 : Nat.Prime 2239750199 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (159982157, 1)]) (.cons p2 (.cons p7 (.cons p159982157 .nil))) (by decide +kernel)
private theorem p7477 : Nat.Prime 7477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p50903417 : Nat.Prime 50903417 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (37, 1), (7477, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p7477 .nil)))) (by decide +kernel)
private theorem p2239750349 : Nat.Prime 2239750349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (50903417, 1)]) (.cons p2 (.cons p11 (.cons p50903417 .nil))) (by decide +kernel)
private theorem row11830 : Covered 11830 11831 :=
  one (certified_pair (j:=11830) (d:=75) p2239750199 p2239750349 (by decide +kernel))
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p12919 : Nat.Prime 12919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p2153 .nil))) (by decide +kernel)
private theorem p2240128763 : Nat.Prime 2240128763 :=
  certified_prime (a:=2) (f:=[(2, 1), (181, 1), (479, 1), (12919, 1)]) (.cons p2 (.cons p181 (.cons p479 (.cons p12919 .nil)))) (by decide +kernel)
private theorem p20161 : Nat.Prime 20161 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2240129033 : Nat.Prime 2240129033 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (19, 1), (43, 1), (20161, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p43 (.cons p20161 .nil))))) (by decide +kernel)
private theorem row11831 : Covered 11831 11832 :=
  one (certified_pair (j:=11831) (d:=135) p2240128763 p2240129033 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p36899 : Nat.Prime 36899 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (971, 1)]) (.cons p2 (.cons p19 (.cons p971 .nil))) (by decide +kernel)
private theorem p2240507281 : Nat.Prime 2240507281 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (23, 1), (36899, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p36899 .nil)))))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p2240507827 : Nat.Prime 2240507827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (31, 1), (251, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p251 (.cons p941 .nil)))))) (by decide +kernel)
private theorem row11832 : Covered 11832 11833 :=
  one (certified_pair (j:=11832) (d:=273) p2240507281 p2240507827 (by decide +kernel))
private theorem p10313 : Nat.Prime 10313 :=
  certified_prime (a:=3) (f:=[(2, 3), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p61879 : Nat.Prime 61879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10313, 1)]) (.cons p2 (.cons p3 (.cons p10313 .nil))) (by decide +kernel)
private theorem p2240886107 : Nat.Prime 2240886107 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (953, 1), (61879, 1)]) (.cons p2 (.cons p19 (.cons p953 (.cons p61879 .nil)))) (by decide +kernel)
private theorem p9658993 : Nat.Prime 9658993 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (17, 1), (19, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p2240886377 : Nat.Prime 2240886377 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (9658993, 1)]) (.cons p2 (.cons p29 (.cons p9658993 .nil))) (by decide +kernel)
private theorem row11833 : Covered 11833 11834 :=
  one (certified_pair (j:=11833) (d:=135) p2240886107 p2240886377 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2241264827 : Nat.Prime 2241264827 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (113, 1), (569, 1), (601, 1)]) (.cons p2 (.cons p29 (.cons p113 (.cons p569 (.cons p601 .nil))))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p96907 : Nat.Prime 96907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p521 .nil)))) (by decide +kernel)
private theorem p2241265097 : Nat.Prime 2241265097 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (59, 1), (96907, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p96907 .nil)))) (by decide +kernel)
private theorem row11834 : Covered 11834 11835 :=
  one (certified_pair (j:=11834) (d:=135) p2241264827 p2241265097 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p2241643381 : Nat.Prime 2241643381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (293, 1), (2713, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p293 (.cons p2713 .nil)))))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p35993 : Nat.Prime 35993 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (409, 1)]) (.cons p2 (.cons p11 (.cons p409 .nil))) (by decide +kernel)
private theorem p373607341 : Nat.Prime 373607341 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (173, 1), (35993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 (.cons p35993 .nil))))) (by decide +kernel)
private theorem p2241644047 : Nat.Prime 2241644047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373607341, 1)]) (.cons p2 (.cons p3 (.cons p373607341 .nil))) (by decide +kernel)
private theorem row11835 : Covered 11835 11836 :=
  one (certified_pair (j:=11835) (d:=333) p2241643381 p2241644047 (by decide +kernel))
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p30297599 : Nat.Prime 30297599 :=
  certified_prime (a:=13) (f:=[(2, 1), (37, 1), (383, 1), (1069, 1)]) (.cons p2 (.cons p37 (.cons p383 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p2242022327 : Nat.Prime 2242022327 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (30297599, 1)]) (.cons p2 (.cons p37 (.cons p30297599 .nil))) (by decide +kernel)
private theorem p16427 : Nat.Prime 16427 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (191, 1)]) (.cons p2 (.cons p43 (.cons p191 .nil))) (by decide +kernel)
private theorem p2242022669 : Nat.Prime 2242022669 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (229, 1), (16427, 1)]) (.cons p2 (.cons p149 (.cons p229 (.cons p16427 .nil)))) (by decide +kernel)
private theorem row11836 : Covered 11836 11837 :=
  one (certified_pair (j:=11836) (d:=171) p2242022327 p2242022669 (by decide +kernel))
private theorem p214133 : Nat.Prime 214133 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2242400777 : Nat.Prime 2242400777 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (17, 1), (214133, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p214133 .nil))))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p13967 : Nat.Prime 13967 :=
  certified_prime (a:=5) (f:=[(2, 1), (6983, 1)]) (.cons p2 (.cons p6983 .nil)) (by decide +kernel)
private theorem p2242401851 : Nat.Prime 2242401851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 2), (19, 1), (13967, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p13967 .nil))))) (by decide +kernel)
private theorem row11837 : Covered 11837 11838 :=
  one (certified_pair (j:=11837) (d:=537) p2242400777 p2242401851 (by decide +kernel))
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p176153 : Nat.Prime 176153 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (227, 1)]) (.cons p2 (.cons p97 (.cons p227 .nil))) (by decide +kernel)
private theorem p2242779997 : Nat.Prime 2242779997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1061, 1), (176153, 1)]) (.cons p2 (.cons p3 (.cons p1061 (.cons p176153 .nil)))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p321961 : Nat.Prime 321961 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2683 .nil)))) (by decide +kernel)
private theorem p2242780327 : Nat.Prime 2242780327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (43, 1), (321961, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p321961 .nil)))) (by decide +kernel)
private theorem row11838 : Covered 11838 11839 :=
  one (certified_pair (j:=11838) (d:=165) p2242779997 p2242780327 (by decide +kernel))
private theorem p25819 : Nat.Prime 25819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p331 .nil)))) (by decide +kernel)
private theorem p619657 : Nat.Prime 619657 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (25819, 1)]) (.cons p2 (.cons p3 (.cons p25819 .nil))) (by decide +kernel)
private theorem p6196571 : Nat.Prime 6196571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (619657, 1)]) (.cons p2 (.cons p5 (.cons p619657 .nil))) (by decide +kernel)
private theorem p2243158703 : Nat.Prime 2243158703 :=
  certified_prime (a:=5) (f:=[(2, 1), (181, 1), (6196571, 1)]) (.cons p2 (.cons p181 (.cons p6196571 .nil))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2243159381 : Nat.Prime 2243159381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (19, 1), (31, 1), (2473, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p31 (.cons p2473 .nil))))))) (by decide +kernel)
private theorem row11839 : Covered 11839 11840 :=
  one (certified_pair (j:=11839) (d:=339) p2243158703 p2243159381 (by decide +kernel))
private theorem p5923 : Nat.Prime 5923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p7380059 : Nat.Prime 7380059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (89, 1), (5923, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p5923 .nil)))) (by decide +kernel)
private theorem p1121768969 : Nat.Prime 1121768969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (7380059, 1)]) (.cons p2 (.cons p19 (.cons p7380059 .nil))) (by decide +kernel)
private theorem p2243537939 : Nat.Prime 2243537939 :=
  certified_prime (a:=2) (f:=[(2, 1), (1121768969, 1)]) (.cons p2 (.cons p1121768969 .nil)) (by decide +kernel)
private theorem p70783 : Nat.Prime 70783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p251 .nil)))) (by decide +kernel)
private theorem p2243537969 : Nat.Prime 2243537969 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (283, 1), (70783, 1)]) (.cons p2 (.cons p7 (.cons p283 (.cons p70783 .nil)))) (by decide +kernel)
private theorem row11840 : Covered 11840 11841 :=
  one (certified_pair (j:=11840) (d:=15) p2243537939 p2243537969 (by decide +kernel))
private theorem p6547 : Nat.Prime 6547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p26189 : Nat.Prime 26189 :=
  certified_prime (a:=2) (f:=[(2, 2), (6547, 1)]) (.cons p2 (.cons p6547 .nil)) (by decide +kernel)
private theorem p52379 : Nat.Prime 52379 :=
  certified_prime (a:=2) (f:=[(2, 1), (26189, 1)]) (.cons p2 (.cons p26189 .nil)) (by decide +kernel)
private theorem p7333061 : Nat.Prime 7333061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (52379, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p52379 .nil)))) (by decide +kernel)
private theorem p2243916667 : Nat.Prime 2243916667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (7333061, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p7333061 .nil)))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p1050523 : Nat.Prime 1050523 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2), (1447, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1447 .nil)))) (by decide +kernel)
private theorem p2243917129 : Nat.Prime 2243917129 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (89, 1), (1050523, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1050523 .nil)))) (by decide +kernel)
private theorem row11841 : Covered 11841 11842 :=
  one (certified_pair (j:=11841) (d:=231) p2243916667 p2243917129 (by decide +kernel))
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p60887 : Nat.Prime 60887 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (4349, 1)]) (.cons p2 (.cons p7 (.cons p4349 .nil))) (by decide +kernel)
private theorem p2244294821 : Nat.Prime 2244294821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (97, 1), (60887, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p97 (.cons p60887 .nil))))) (by decide +kernel)
private theorem p67939 : Nat.Prime 67939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2244296927 : Nat.Prime 2244296927 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (199, 1), (67939, 1)]) (.cons p2 (.cons p83 (.cons p199 (.cons p67939 .nil)))) (by decide +kernel)
private theorem row11842 : Covered 11842 11843 :=
  one (certified_pair (j:=11842) (d:=1053) p2244294821 p2244296927 (by decide +kernel))
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2244674657 : Nat.Prime 2244674657 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (53, 1), (71, 1), (2663, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p71 (.cons p2663 .nil))))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p11112253 : Nat.Prime 11112253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (701, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p701 (.cons p1321 .nil)))) (by decide +kernel)
private theorem p2244675107 : Nat.Prime 2244675107 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (11112253, 1)]) (.cons p2 (.cons p101 (.cons p11112253 .nil))) (by decide +kernel)
private theorem row11843 : Covered 11843 11844 :=
  one (certified_pair (j:=11843) (d:=225) p2244674657 p2244675107 (by decide +kernel))
private theorem p598681 : Nat.Prime 598681 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p2245053751 : Nat.Prime 2245053751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 4), (598681, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p598681 .nil)))) (by decide +kernel)
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p40751 : Nat.Prime 40751 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 3), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p2245054093 : Nat.Prime 2245054093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4591, 1), (40751, 1)]) (.cons p2 (.cons p3 (.cons p4591 (.cons p40751 .nil)))) (by decide +kernel)
private theorem row11844 : Covered 11844 11845 :=
  one (certified_pair (j:=11844) (d:=171) p2245053751 p2245054093 (by decide +kernel))
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p114797 : Nat.Prime 114797 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (2609, 1)]) (.cons p2 (.cons p11 (.cons p2609 .nil))) (by decide +kernel)
private theorem p688783 : Nat.Prime 688783 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (114797, 1)]) (.cons p2 (.cons p3 (.cons p114797 .nil))) (by decide +kernel)
private theorem p6887831 : Nat.Prime 6887831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (688783, 1)]) (.cons p2 (.cons p5 (.cons p688783 .nil))) (by decide +kernel)
private theorem p2245432907 : Nat.Prime 2245432907 :=
  certified_prime (a:=2) (f:=[(2, 1), (163, 1), (6887831, 1)]) (.cons p2 (.cons p163 (.cons p6887831 .nil))) (by decide +kernel)
private theorem p9521 : Nat.Prime 9521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5103257 : Nat.Prime 5103257 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (9521, 1)]) (.cons p2 (.cons p67 (.cons p9521 .nil))) (by decide +kernel)
private theorem p2245433081 : Nat.Prime 2245433081 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (5103257, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5103257 .nil)))) (by decide +kernel)
private theorem row11845 : Covered 11845 11846 :=
  one (certified_pair (j:=11845) (d:=87) p2245432907 p2245433081 (by decide +kernel))
private theorem p229727 : Nat.Prime 229727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (61, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p269 .nil)))) (by decide +kernel)
private theorem p5972903 : Nat.Prime 5972903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (229727, 1)]) (.cons p2 (.cons p13 (.cons p229727 .nil))) (by decide +kernel)
private theorem p11945807 : Nat.Prime 11945807 :=
  certified_prime (a:=5) (f:=[(2, 1), (5972903, 1)]) (.cons p2 (.cons p5972903 .nil)) (by decide +kernel)
private theorem p2245811717 : Nat.Prime 2245811717 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (11945807, 1)]) (.cons p2 (.cons p47 (.cons p11945807 .nil))) (by decide +kernel)
private theorem p202289 : Nat.Prime 202289 :=
  certified_prime (a:=3) (f:=[(2, 4), (47, 1), (269, 1)]) (.cons p2 (.cons p47 (.cons p269 .nil))) (by decide +kernel)
private theorem p2245812479 : Nat.Prime 2245812479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (61, 1), (202289, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p61 (.cons p202289 .nil))))) (by decide +kernel)
private theorem row11846 : Covered 11846 11847 :=
  one (certified_pair (j:=11846) (d:=381) p2245811717 p2245812479 (by decide +kernel))
private theorem p258539 : Nat.Prime 258539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1), (313, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p313 .nil)))) (by decide +kernel)
private theorem p517079 : Nat.Prime 517079 :=
  certified_prime (a:=17) (f:=[(2, 1), (258539, 1)]) (.cons p2 (.cons p258539 .nil)) (by decide +kernel)
private theorem p2246191177 : Nat.Prime 2246191177 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (181, 1), (517079, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p517079 .nil)))) (by decide +kernel)
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p2246191291 : Nat.Prime 2246191291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (313, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p313 (.cons p3797 .nil)))))) (by decide +kernel)
private theorem row11847 : Covered 11847 11848 :=
  one (certified_pair (j:=11847) (d:=57) p2246191177 p2246191291 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p358877 : Nat.Prime 358877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (1831, 1)]) (.cons p2 (.cons p7 (.cons p1831 .nil))) (by decide +kernel)
private theorem p2246570021 : Nat.Prime 2246570021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (313, 1), (358877, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p358877 .nil)))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p545549 : Nat.Prime 545549 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (4703, 1)]) (.cons p2 (.cons p29 (.cons p4703 .nil))) (by decide +kernel)
private theorem p2246570783 : Nat.Prime 2246570783 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (71, 1), (545549, 1)]) (.cons p2 (.cons p29 (.cons p71 (.cons p545549 .nil)))) (by decide +kernel)
private theorem row11848 : Covered 11848 11849 :=
  one (certified_pair (j:=11848) (d:=381) p2246570021 p2246570783 (by decide +kernel))
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2246949581 : Nat.Prime 2246949581 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (23, 1), (29, 1), (389, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p29 (.cons p389 (.cons p433 .nil)))))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p13327 : Nat.Prime 13327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p2221 .nil))) (by decide +kernel)
private theorem p133271 : Nat.Prime 133271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (13327, 1)]) (.cons p2 (.cons p5 (.cons p13327 .nil))) (by decide +kernel)
private theorem p3998131 : Nat.Prime 3998131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (133271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p133271 .nil)))) (by decide +kernel)
private theorem p2246949623 : Nat.Prime 2246949623 :=
  certified_prime (a:=5) (f:=[(2, 1), (281, 1), (3998131, 1)]) (.cons p2 (.cons p281 (.cons p3998131 .nil))) (by decide +kernel)
private theorem row11849 : Covered 11849 11850 :=
  one (certified_pair (j:=11849) (d:=21) p2246949581 p2246949623 (by decide +kernel))
private theorem p53401 : Nat.Prime 53401 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2242843 : Nat.Prime 2242843 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (53401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53401 .nil)))) (by decide +kernel)
private theorem p2247328687 : Nat.Prime 2247328687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (167, 1), (2242843, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p2242843 .nil)))) (by decide +kernel)
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2247328981 : Nat.Prime 2247328981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (97, 1), (9901, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p97 (.cons p9901 .nil)))))) (by decide +kernel)
private theorem row11850 : Covered 11850 11851 :=
  one (certified_pair (j:=11850) (d:=147) p2247328687 p2247328981 (by decide +kernel))
private theorem p53047 : Nat.Prime 53047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p421 .nil)))) (by decide +kernel)
private theorem p102168523 : Nat.Prime 102168523 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (107, 1), (53047, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p53047 .nil)))) (by decide +kernel)
private theorem p2247707507 : Nat.Prime 2247707507 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (102168523, 1)]) (.cons p2 (.cons p11 (.cons p102168523 .nil))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2247708689 : Nat.Prime 2247708689 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1), (271, 1), (3433, 1)]) (.cons p2 (.cons p151 (.cons p271 (.cons p3433 .nil)))) (by decide +kernel)
private theorem row11851 : Covered 11851 11852 :=
  one (certified_pair (j:=11851) (d:=591) p2247707507 p2247708689 (by decide +kernel))
private theorem p39089 : Nat.Prime 39089 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p349 .nil))) (by decide +kernel)
private theorem p6176063 : Nat.Prime 6176063 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (39089, 1)]) (.cons p2 (.cons p79 (.cons p39089 .nil))) (by decide +kernel)
private theorem p160577639 : Nat.Prime 160577639 :=
  certified_prime (a:=47) (f:=[(2, 1), (13, 1), (6176063, 1)]) (.cons p2 (.cons p13 (.cons p6176063 .nil))) (by decide +kernel)
private theorem p2248086947 : Nat.Prime 2248086947 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (160577639, 1)]) (.cons p2 (.cons p7 (.cons p160577639 .nil))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p14050549 : Nat.Prime 14050549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (277, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p2248087841 : Nat.Prime 2248087841 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (14050549, 1)]) (.cons p2 (.cons p5 (.cons p14050549 .nil))) (by decide +kernel)
private theorem row11852 : Covered 11852 11853 :=
  one (certified_pair (j:=11852) (d:=447) p2248086947 p2248087841 (by decide +kernel))
private theorem p281551 : Nat.Prime 281551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (1877, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1877 .nil)))) (by decide +kernel)
private theorem p2248466287 : Nat.Prime 2248466287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 3), (281551, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p281551 .nil)))) (by decide +kernel)
private theorem p4804417 : Nat.Prime 4804417 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (19, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p439 .nil)))) (by decide +kernel)
private theorem p2248467157 : Nat.Prime 2248467157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (4804417, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4804417 .nil)))) (by decide +kernel)
private theorem row11853 : Covered 11853 11854 :=
  one (certified_pair (j:=11853) (d:=435) p2248466287 p2248467157 (by decide +kernel))
private theorem p13229 : Nat.Prime 13229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3307, 1)]) (.cons p2 (.cons p3307 .nil)) (by decide +kernel)
private theorem p26459 : Nat.Prime 26459 :=
  certified_prime (a:=2) (f:=[(2, 1), (13229, 1)]) (.cons p2 (.cons p13229 .nil)) (by decide +kernel)
private theorem p52919 : Nat.Prime 52919 :=
  certified_prime (a:=11) (f:=[(2, 1), (26459, 1)]) (.cons p2 (.cons p26459 .nil)) (by decide +kernel)
private theorem p1124422913 : Nat.Prime 1124422913 :=
  certified_prime (a:=3) (f:=[(2, 8), (83, 1), (52919, 1)]) (.cons p2 (.cons p83 (.cons p52919 .nil))) (by decide +kernel)
private theorem p2248845827 : Nat.Prime 2248845827 :=
  certified_prime (a:=2) (f:=[(2, 1), (1124422913, 1)]) (.cons p2 (.cons p1124422913 .nil)) (by decide +kernel)
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p2248846337 : Nat.Prime 2248846337 :=
  certified_prime (a:=3) (f:=[(2, 10), (11, 1), (43, 1), (4643, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p4643 .nil)))) (by decide +kernel)
private theorem row11854 : Covered 11854 11855 :=
  one (certified_pair (j:=11854) (d:=255) p2248845827 p2248846337 (by decide +kernel))
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p9463 : Nat.Prime 9463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p37853 : Nat.Prime 37853 :=
  certified_prime (a:=2) (f:=[(2, 2), (9463, 1)]) (.cons p2 (.cons p9463 .nil)) (by decide +kernel)
private theorem p2249225261 : Nat.Prime 2249225261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2971, 1), (37853, 1)]) (.cons p2 (.cons p5 (.cons p2971 (.cons p37853 .nil)))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p540679 : Nat.Prime 540679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (97, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p929 .nil)))) (by decide +kernel)
private theorem p2162717 : Nat.Prime 2162717 :=
  certified_prime (a:=2) (f:=[(2, 2), (540679, 1)]) (.cons p2 (.cons p540679 .nil)) (by decide +kernel)
private theorem p562306421 : Nat.Prime 562306421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (2162717, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2162717 .nil)))) (by decide +kernel)
private theorem p1124612843 : Nat.Prime 1124612843 :=
  certified_prime (a:=2) (f:=[(2, 1), (562306421, 1)]) (.cons p2 (.cons p562306421 .nil)) (by decide +kernel)
private theorem p2249225687 : Nat.Prime 2249225687 :=
  certified_prime (a:=5) (f:=[(2, 1), (1124612843, 1)]) (.cons p2 (.cons p1124612843 .nil)) (by decide +kernel)
private theorem row11855 : Covered 11855 11856 :=
  one (certified_pair (j:=11855) (d:=213) p2249225261 p2249225687 (by decide +kernel))
private theorem p158803 : Nat.Prime 158803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p199 .nil))))) (by decide +kernel)
private theorem p2249603299 : Nat.Prime 2249603299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (787, 1), (158803, 1)]) (.cons p2 (.cons p3 (.cons p787 (.cons p158803 .nil)))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p498583 : Nat.Prime 498583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (1319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1319 .nil)))) (by decide +kernel)
private theorem p2249606497 : Nat.Prime 2249606497 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (47, 1), (498583, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p498583 .nil)))) (by decide +kernel)
private theorem row11856 : Covered 11856 11857 :=
  one (certified_pair (j:=11856) (d:=1599) p2249603299 p2249606497 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p6987529 : Nat.Prime 6987529 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (107, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p907 .nil)))) (by decide +kernel)
private theorem p2249984339 : Nat.Prime 2249984339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (6987529, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p6987529 .nil)))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2249984369 : Nat.Prime 2249984369 :=
  certified_prime (a:=3) (f:=[(2, 4), (223, 1), (673, 1), (937, 1)]) (.cons p2 (.cons p223 (.cons p673 (.cons p937 .nil)))) (by decide +kernel)
private theorem row11857 : Covered 11857 11858 :=
  one (certified_pair (j:=11857) (d:=15) p2249984339 p2249984369 (by decide +kernel))
private theorem p10891 : Nat.Prime 10891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p14759 : Nat.Prime 14759 :=
  certified_prime (a:=17) (f:=[(2, 1), (47, 1), (157, 1)]) (.cons p2 (.cons p47 (.cons p157 .nil))) (by decide +kernel)
private theorem p2250363767 : Nat.Prime 2250363767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (10891, 1), (14759, 1)]) (.cons p2 (.cons p7 (.cons p10891 (.cons p14759 .nil)))) (by decide +kernel)
private theorem p341171 : Nat.Prime 341171 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (109, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p313 .nil)))) (by decide +kernel)
private theorem p2250363917 : Nat.Prime 2250363917 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (97, 1), (341171, 1)]) (.cons p2 (.cons p17 (.cons p97 (.cons p341171 .nil)))) (by decide +kernel)
private theorem row11858 : Covered 11858 11859 :=
  one (certified_pair (j:=11858) (d:=75) p2250363767 p2250363917 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p2250743353 : Nat.Prime 2250743353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 2), (61, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p61 (.cons p827 .nil)))))) (by decide +kernel)
private theorem p6277 : Nat.Prime 6277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p37663 : Nat.Prime 37663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6277, 1)]) (.cons p2 (.cons p3 (.cons p6277 .nil))) (by decide +kernel)
private theorem p903913 : Nat.Prime 903913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37663, 1)]) (.cons p2 (.cons p3 (.cons p37663 .nil))) (by decide +kernel)
private theorem p2250743371 : Nat.Prime 2250743371 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (83, 1), (903913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p903913 .nil))))) (by decide +kernel)
private theorem row11859 : Covered 11859 11860 :=
  one (certified_pair (j:=11859) (d:=9) p2250743353 p2250743371 (by decide +kernel))
private theorem p794327 : Nat.Prime 794327 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (137, 1), (223, 1)]) (.cons p2 (.cons p13 (.cons p137 (.cons p223 .nil)))) (by decide +kernel)
private theorem p2251122719 : Nat.Prime 2251122719 :=
  certified_prime (a:=31) (f:=[(2, 1), (13, 1), (109, 1), (794327, 1)]) (.cons p2 (.cons p13 (.cons p109 (.cons p794327 .nil)))) (by decide +kernel)
private theorem p43290829 : Nat.Prime 43290829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (173, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 (.cons p331 .nil))))) (by decide +kernel)
private theorem p2251123109 : Nat.Prime 2251123109 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43290829, 1)]) (.cons p2 (.cons p13 (.cons p43290829 .nil))) (by decide +kernel)
private theorem row11860 : Covered 11860 11861 :=
  one (certified_pair (j:=11860) (d:=195) p2251122719 p2251123109 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p55829 : Nat.Prime 55829 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (821, 1)]) (.cons p2 (.cons p17 (.cons p821 .nil))) (by decide +kernel)
private theorem p111659 : Nat.Prime 111659 :=
  certified_prime (a:=2) (f:=[(2, 1), (55829, 1)]) (.cons p2 (.cons p55829 .nil)) (by decide +kernel)
private theorem p223319 : Nat.Prime 223319 :=
  certified_prime (a:=13) (f:=[(2, 1), (111659, 1)]) (.cons p2 (.cons p111659 .nil)) (by decide +kernel)
private theorem p2251502159 : Nat.Prime 2251502159 :=
  certified_prime (a:=7) (f:=[(2, 1), (71, 2), (223319, 1)]) (.cons p2 (.cons p71 (.cons p223319 .nil))) (by decide +kernel)
private theorem p1382987 : Nat.Prime 1382987 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (37, 1), (1699, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1699 .nil)))) (by decide +kernel)
private theorem p2251502837 : Nat.Prime 2251502837 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (1382987, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1382987 .nil)))) (by decide +kernel)
private theorem row11861 : Covered 11861 11862 :=
  one (certified_pair (j:=11861) (d:=339) p2251502159 p2251502837 (by decide +kernel))
private theorem p568657 : Nat.Prime 568657 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (11, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p359 .nil)))) (by decide +kernel)
private theorem p37531363 : Nat.Prime 37531363 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (568657, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p568657 .nil)))) (by decide +kernel)
private theorem p2251881781 : Nat.Prime 2251881781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37531363, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37531363 .nil)))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p13417 : Nat.Prime 13417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2251882447 : Nat.Prime 2251882447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (2543, 1), (13417, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2543 (.cons p13417 .nil))))) (by decide +kernel)
private theorem row11862 : Covered 11862 11863 :=
  one (certified_pair (j:=11862) (d:=333) p2251881781 p2251882447 (by decide +kernel))
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p2252261621 : Nat.Prime 2252261621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (47, 1), (101, 1), (3389, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p101 (.cons p3389 .nil)))))) (by decide +kernel)
private theorem p83777 : Nat.Prime 83777 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2178203 : Nat.Prime 2178203 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (83777, 1)]) (.cons p2 (.cons p13 (.cons p83777 .nil))) (by decide +kernel)
private theorem p2252261903 : Nat.Prime 2252261903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (47, 1), (2178203, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p2178203 .nil)))) (by decide +kernel)
private theorem row11863 : Covered 11863 11864 :=
  one (certified_pair (j:=11863) (d:=141) p2252261621 p2252261903 (by decide +kernel))
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p15391 : Nat.Prime 15391 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 4), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p153911 : Nat.Prime 153911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (15391, 1)]) (.cons p2 (.cons p5 (.cons p15391 .nil))) (by decide +kernel)
private theorem p2252641397 : Nat.Prime 2252641397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3659, 1), (153911, 1)]) (.cons p2 (.cons p3659 (.cons p153911 .nil))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p70237 : Nat.Prime 70237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1951, 1)]) (.cons p2 (.cons p3 (.cons p1951 .nil))) (by decide +kernel)
private theorem p5338013 : Nat.Prime 5338013 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (70237, 1)]) (.cons p2 (.cons p19 (.cons p70237 .nil))) (by decide +kernel)
private theorem p2252641487 : Nat.Prime 2252641487 :=
  certified_prime (a:=5) (f:=[(2, 1), (211, 1), (5338013, 1)]) (.cons p2 (.cons p211 (.cons p5338013 .nil))) (by decide +kernel)
private theorem row11864 : Covered 11864 11865 :=
  one (certified_pair (j:=11864) (d:=45) p2252641397 p2252641487 (by decide +kernel))
private theorem p93875869 : Nat.Prime 93875869 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (659, 1), (1319, 1)]) (.cons p2 (.cons p3 (.cons p659 (.cons p1319 .nil)))) (by decide +kernel)
private theorem p2253020857 : Nat.Prime 2253020857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (93875869, 1)]) (.cons p2 (.cons p3 (.cons p93875869 .nil))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2503357 : Nat.Prime 2503357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (227, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p919 .nil)))) (by decide +kernel)
private theorem p15020143 : Nat.Prime 15020143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2503357, 1)]) (.cons p2 (.cons p3 (.cons p2503357 .nil))) (by decide +kernel)
private theorem p2253021451 : Nat.Prime 2253021451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (15020143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15020143 .nil)))) (by decide +kernel)
private theorem row11865 : Covered 11865 11866 :=
  one (certified_pair (j:=11865) (d:=297) p2253020857 p2253021451 (by decide +kernel))
private theorem p51213653 : Nat.Prime 51213653 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (59, 1), (1069, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p59 (.cons p1069 .nil))))) (by decide +kernel)
private theorem p2253400733 : Nat.Prime 2253400733 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (51213653, 1)]) (.cons p2 (.cons p11 (.cons p51213653 .nil))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8287 : Nat.Prime 8287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p102427321 : Nat.Prime 102427321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (103, 1), (8287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p8287 .nil))))) (by decide +kernel)
private theorem p2253401063 : Nat.Prime 2253401063 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (102427321, 1)]) (.cons p2 (.cons p11 (.cons p102427321 .nil))) (by decide +kernel)
private theorem row11866 : Covered 11866 11867 :=
  one (certified_pair (j:=11866) (d:=165) p2253400733 p2253401063 (by decide +kernel))
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7879 : Nat.Prime 7879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p31517 : Nat.Prime 31517 :=
  certified_prime (a:=2) (f:=[(2, 2), (7879, 1)]) (.cons p2 (.cons p7879 .nil)) (by decide +kernel)
private theorem p2253780671 : Nat.Prime 2253780671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7151, 1), (31517, 1)]) (.cons p2 (.cons p5 (.cons p7151 (.cons p31517 .nil)))) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p2253780677 : Nat.Prime 2253780677 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (3391, 2)]) (.cons p2 (.cons p7 (.cons p3391 .nil))) (by decide +kernel)
private theorem row11867 : Covered 11867 11868 :=
  one (certified_pair (j:=11867) (d:=3) p2253780671 p2253780677 (by decide +kernel))
private theorem p1591921 : Nat.Prime 1591921 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (5, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p67 .nil))))) (by decide +kernel)
private theorem p2254160137 : Nat.Prime 2254160137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (59, 1), (1591921, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1591921 .nil)))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p4638191 : Nat.Prime 4638191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (293, 1), (1583, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p2254160827 : Nat.Prime 2254160827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (4638191, 1)]) (.cons p2 (.cons p3 (.cons p4638191 .nil))) (by decide +kernel)
private theorem row11868 : Covered 11868 11869 :=
  one (certified_pair (j:=11868) (d:=345) p2254160137 p2254160827 (by decide +kernel))
private theorem p12289 : Nat.Prime 12289 :=
  certified_prime (a:=11) (f:=[(2, 12), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p49157 : Nat.Prime 49157 :=
  certified_prime (a:=2) (f:=[(2, 2), (12289, 1)]) (.cons p2 (.cons p12289 .nil)) (by decide +kernel)
private theorem p884827 : Nat.Prime 884827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (49157, 1)]) (.cons p2 (.cons p3 (.cons p49157 .nil))) (by decide +kernel)
private theorem p2254539197 : Nat.Prime 2254539197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (884827, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p884827 .nil)))) (by decide +kernel)
private theorem p9181 : Nat.Prime 9181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2254541447 : Nat.Prime 2254541447 :=
  certified_prime (a:=5) (f:=[(2, 1), (199, 1), (617, 1), (9181, 1)]) (.cons p2 (.cons p199 (.cons p617 (.cons p9181 .nil)))) (by decide +kernel)
private theorem row11869 : Covered 11869 11870 :=
  one (certified_pair (j:=11869) (d:=1125) p2254539197 p2254541447 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12253 : Nat.Prime 12253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p2254919591 : Nat.Prime 2254919591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (239, 1), (12253, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p239 (.cons p12253 .nil)))))) (by decide +kernel)
private theorem p65239 : Nat.Prime 65239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p131 .nil)))) (by decide +kernel)
private theorem p2254920797 : Nat.Prime 2254920797 :=
  certified_prime (a:=2) (f:=[(2, 2), (8641, 1), (65239, 1)]) (.cons p2 (.cons p8641 (.cons p65239 .nil))) (by decide +kernel)
private theorem row11870 : Covered 11870 11871 :=
  one (certified_pair (j:=11870) (d:=603) p2254919591 p2254920797 (by decide +kernel))
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p187941661 : Nat.Prime 187941661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1399, 1), (2239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1399 (.cons p2239 .nil))))) (by decide +kernel)
private theorem p2255299933 : Nat.Prime 2255299933 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (187941661, 1)]) (.cons p2 (.cons p3 (.cons p187941661 .nil))) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p9091 : Nat.Prime 9091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p54547 : Nat.Prime 54547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9091, 1)]) (.cons p2 (.cons p3 (.cons p9091 .nil))) (by decide +kernel)
private theorem p2255300263 : Nat.Prime 2255300263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2297, 1), (54547, 1)]) (.cons p2 (.cons p3 (.cons p2297 (.cons p54547 .nil)))) (by decide +kernel)
private theorem row11871 : Covered 11871 11872 :=
  one (certified_pair (j:=11871) (d:=165) p2255299933 p2255300263 (by decide +kernel))
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p8423 : Nat.Prime 8423 :=
  certified_prime (a:=5) (f:=[(2, 1), (4211, 1)]) (.cons p2 (.cons p4211 .nil)) (by decide +kernel)
private theorem p2255679401 : Nat.Prime 2255679401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (13, 1), (103, 1), (8423, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p103 (.cons p8423 .nil))))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p66343549 : Nat.Prime 66343549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1303, 1), (4243, 1)]) (.cons p2 (.cons p3 (.cons p1303 (.cons p4243 .nil)))) (by decide +kernel)
private theorem p2255680667 : Nat.Prime 2255680667 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (66343549, 1)]) (.cons p2 (.cons p17 (.cons p66343549 .nil))) (by decide +kernel)
private theorem row11872 : Covered 11872 11873 :=
  one (certified_pair (j:=11872) (d:=633) p2255679401 p2255680667 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p1779227 : Nat.Prime 1779227 :=
  certified_prime (a:=2) (f:=[(2, 1), (227, 1), (3919, 1)]) (.cons p2 (.cons p227 (.cons p3919 .nil))) (by decide +kernel)
private theorem p2256059837 : Nat.Prime 2256059837 :=
  certified_prime (a:=2) (f:=[(2, 2), (317, 1), (1779227, 1)]) (.cons p2 (.cons p317 (.cons p1779227 .nil))) (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p736793 : Nat.Prime 736793 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (59, 1), (223, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p223 .nil)))) (by decide +kernel)
private theorem p2256060167 : Nat.Prime 2256060167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1531, 1), (736793, 1)]) (.cons p2 (.cons p1531 (.cons p736793 .nil))) (by decide +kernel)
private theorem row11873 : Covered 11873 11874 :=
  one (certified_pair (j:=11873) (d:=165) p2256059837 p2256060167 (by decide +kernel))
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p940183 : Nat.Prime 940183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (2207, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p2207 .nil)))) (by decide +kernel)
private theorem p37607321 : Nat.Prime 37607321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (940183, 1)]) (.cons p2 (.cons p5 (.cons p940183 .nil))) (by decide +kernel)
private theorem p2256439261 : Nat.Prime 2256439261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37607321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37607321 .nil)))) (by decide +kernel)
private theorem p33181 : Nat.Prime 33181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 .nil))))) (by decide +kernel)
private theorem p125357819 : Nat.Prime 125357819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1), (33181, 1)]) (.cons p2 (.cons p1889 (.cons p33181 .nil))) (by decide +kernel)
private theorem p2256440743 : Nat.Prime 2256440743 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (125357819, 1)]) (.cons p2 (.cons p3 (.cons p125357819 .nil))) (by decide +kernel)
private theorem row11874 : Covered 11874 11875 :=
  one (certified_pair (j:=11874) (d:=741) p2256439261 p2256440743 (by decide +kernel))
private theorem p126023 : Nat.Prime 126023 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (37, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p131 .nil)))) (by decide +kernel)
private theorem p30497567 : Nat.Prime 30497567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (126023, 1)]) (.cons p2 (.cons p11 (.cons p126023 .nil))) (by decide +kernel)
private theorem p2256819959 : Nat.Prime 2256819959 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (30497567, 1)]) (.cons p2 (.cons p37 (.cons p30497567 .nil))) (by decide +kernel)
private theorem p28537 : Nat.Prime 28537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2256820109 : Nat.Prime 2256820109 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1163, 1), (28537, 1)]) (.cons p2 (.cons p17 (.cons p1163 (.cons p28537 .nil)))) (by decide +kernel)
private theorem row11875 : Covered 11875 11876 :=
  one (certified_pair (j:=11875) (d:=75) p2256819959 p2256820109 (by decide +kernel))
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2257199909 : Nat.Prime 2257199909 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (2399, 1), (3313, 1)]) (.cons p2 (.cons p71 (.cons p2399 (.cons p3313 .nil)))) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p2257200287 : Nat.Prime 2257200287 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (47, 1), (653, 1), (3343, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p653 (.cons p3343 .nil))))) (by decide +kernel)
private theorem row11876 : Covered 11876 11877 :=
  one (certified_pair (j:=11876) (d:=189) p2257199909 p2257200287 (by decide +kernel))
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p2257580131 : Nat.Prime 2257580131 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1), (59, 1), (2393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 (.cons p59 (.cons p2393 .nil))))))) (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p171653 : Nat.Prime 171653 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (3301, 1)]) (.cons p2 (.cons p13 (.cons p3301 .nil))) (by decide +kernel)
private theorem p2257580257 : Nat.Prime 2257580257 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (137, 1), (171653, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p171653 .nil)))) (by decide +kernel)
private theorem row11877 : Covered 11877 11878 :=
  one (certified_pair (j:=11877) (d:=63) p2257580131 p2257580257 (by decide +kernel))
private theorem p3814121 : Nat.Prime 3814121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (71, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p71 (.cons p79 .nil))))) (by decide +kernel)
private theorem p30512969 : Nat.Prime 30512969 :=
  certified_prime (a:=3) (f:=[(2, 3), (3814121, 1)]) (.cons p2 (.cons p3814121 .nil)) (by decide +kernel)
private theorem p2257959707 : Nat.Prime 2257959707 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (30512969, 1)]) (.cons p2 (.cons p37 (.cons p30512969 .nil))) (by decide +kernel)
private theorem p46399 : Nat.Prime 46399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p2257960937 : Nat.Prime 2257960937 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (11, 1), (79, 1), (46399, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p79 (.cons p46399 .nil))))) (by decide +kernel)
private theorem row11878 : Covered 11878 11879 :=
  one (certified_pair (j:=11878) (d:=615) p2257959707 p2257960937 (by decide +kernel))
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p27487 : Nat.Prime 27487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (509, 1)]) (.cons p2 (.cons p3 (.cons p509 .nil))) (by decide +kernel)
private theorem p274871 : Nat.Prime 274871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (27487, 1)]) (.cons p2 (.cons p5 (.cons p27487 .nil))) (by decide +kernel)
private theorem p2258340137 : Nat.Prime 2258340137 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (79, 1), (274871, 1)]) (.cons p2 (.cons p13 (.cons p79 (.cons p274871 .nil)))) (by decide +kernel)
private theorem p41801 : Nat.Prime 41801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (11, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2258340827 : Nat.Prime 2258340827 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (227, 1), (41801, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p227 (.cons p41801 .nil))))) (by decide +kernel)
private theorem row11879 : Covered 11879 11880 :=
  one (certified_pair (j:=11879) (d:=345) p2258340137 p2258340827 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p2258720287 : Nat.Prime 2258720287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (383, 1), (661, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p383 (.cons p661 (.cons p1487 .nil))))) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p10457 : Nat.Prime 10457 :=
  certified_prime (a:=3) (f:=[(2, 3), (1307, 1)]) (.cons p2 (.cons p1307 .nil)) (by decide +kernel)
private theorem p250969 : Nat.Prime 250969 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (10457, 1)]) (.cons p2 (.cons p3 (.cons p10457 .nil))) (by decide +kernel)
private theorem p37645351 : Nat.Prime 37645351 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (250969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p250969 .nil)))) (by decide +kernel)
private theorem p2258721061 : Nat.Prime 2258721061 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (37645351, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37645351 .nil)))) (by decide +kernel)
private theorem row11880 : Covered 11880 11881 :=
  one (certified_pair (j:=11880) (d:=387) p2258720287 p2258721061 (by decide +kernel))
private theorem p109793 : Nat.Prime 109793 :=
  certified_prime (a:=3) (f:=[(2, 5), (47, 1), (73, 1)]) (.cons p2 (.cons p47 (.cons p73 .nil))) (by decide +kernel)
private theorem p2259100769 : Nat.Prime 2259100769 :=
  certified_prime (a:=3) (f:=[(2, 5), (643, 1), (109793, 1)]) (.cons p2 (.cons p643 (.cons p109793 .nil))) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p2259101027 : Nat.Prime 2259101027 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (19, 1), (131, 1), (4987, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p131 (.cons p4987 .nil)))))) (by decide +kernel)
private theorem row11881 : Covered 11881 11882 :=
  one (certified_pair (j:=11881) (d:=129) p2259100769 p2259101027 (by decide +kernel))
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p2259480917 : Nat.Prime 2259480917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 2), (251, 1), (2657, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p251 (.cons p2657 .nil))))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p13291067 : Nat.Prime 13291067 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (293, 1), (613, 1)]) (.cons p2 (.cons p37 (.cons p293 (.cons p613 .nil)))) (by decide +kernel)
private theorem p2259481391 : Nat.Prime 2259481391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (13291067, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p13291067 .nil)))) (by decide +kernel)
private theorem row11882 : Covered 11882 11883 :=
  one (certified_pair (j:=11882) (d:=237) p2259480917 p2259481391 (by decide +kernel))
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7846739 : Nat.Prime 7846739 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (107, 1), (991, 1)]) (.cons p2 (.cons p37 (.cons p107 (.cons p991 .nil)))) (by decide +kernel)
private theorem p2259860833 : Nat.Prime 2259860833 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7846739, 1)]) (.cons p2 (.cons p3 (.cons p7846739 .nil))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p15065747 : Nat.Prime 15065747 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (449, 1), (883, 1)]) (.cons p2 (.cons p19 (.cons p449 (.cons p883 .nil)))) (by decide +kernel)
private theorem p2259862051 : Nat.Prime 2259862051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (15065747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15065747 .nil)))) (by decide +kernel)
private theorem row11883 : Covered 11883 11884 :=
  one (certified_pair (j:=11883) (d:=609) p2259860833 p2259862051 (by decide +kernel))
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p21767 : Nat.Prime 21767 :=
  certified_prime (a:=5) (f:=[(2, 1), (10883, 1)]) (.cons p2 (.cons p10883 .nil)) (by decide +kernel)
private theorem p2260241747 : Nat.Prime 2260241747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (7417, 1), (21767, 1)]) (.cons p2 (.cons p7 (.cons p7417 (.cons p21767 .nil)))) (by decide +kernel)
private theorem p10866547 : Nat.Prime 10866547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (457, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p1321 .nil)))) (by decide +kernel)
private theorem p2260241777 : Nat.Prime 2260241777 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (10866547, 1)]) (.cons p2 (.cons p13 (.cons p10866547 .nil))) (by decide +kernel)
private theorem row11884 : Covered 11884 11885 :=
  one (certified_pair (j:=11884) (d:=15) p2260241747 p2260241777 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p17207 : Nat.Prime 17207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1229, 1)]) (.cons p2 (.cons p7 (.cons p1229 .nil))) (by decide +kernel)
private theorem p2260621247 : Nat.Prime 2260621247 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (31, 1), (163, 1), (17207, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p163 (.cons p17207 .nil))))) (by decide +kernel)
private theorem p1467937 : Nat.Prime 1467937 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 3), (1699, 1)]) (.cons p2 (.cons p3 (.cons p1699 .nil))) (by decide +kernel)
private theorem p2260622981 : Nat.Prime 2260622981 :=
  certified_prime (a:=12) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (1467937, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1467937 .nil))))) (by decide +kernel)
private theorem row11885 : Covered 11885 11886 :=
  one (certified_pair (j:=11885) (d:=867) p2260621247 p2260622981 (by decide +kernel))
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p8623 : Nat.Prime 8623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p2261002339 : Nat.Prime 2261002339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (2081, 1), (8623, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2081 (.cons p8623 .nil))))) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2261002657 : Nat.Prime 2261002657 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (751, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p751 (.cons p2851 .nil))))) (by decide +kernel)
private theorem row11886 : Covered 11886 11887 :=
  one (certified_pair (j:=11886) (d:=159) p2261002339 p2261002657 (by decide +kernel))
private theorem p70321 : Nat.Prime 70321 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 .nil)))) (by decide +kernel)
private theorem p2261382719 : Nat.Prime 2261382719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2297, 1), (70321, 1)]) (.cons p2 (.cons p7 (.cons p2297 (.cons p70321 .nil)))) (by decide +kernel)
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p289031 : Nat.Prime 289031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (4129, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4129 .nil)))) (by decide +kernel)
private theorem p578063 : Nat.Prime 578063 :=
  certified_prime (a:=5) (f:=[(2, 1), (289031, 1)]) (.cons p2 (.cons p289031 .nil)) (by decide +kernel)
private theorem p3468379 : Nat.Prime 3468379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (578063, 1)]) (.cons p2 (.cons p3 (.cons p578063 .nil))) (by decide +kernel)
private theorem p2261383109 : Nat.Prime 2261383109 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1), (3468379, 1)]) (.cons p2 (.cons p163 (.cons p3468379 .nil))) (by decide +kernel)
private theorem row11887 : Covered 11887 11888 :=
  one (certified_pair (j:=11887) (d:=195) p2261382719 p2261383109 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p73291 : Nat.Prime 73291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p349 .nil))))) (by decide +kernel)
private theorem p732911 : Nat.Prime 732911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (73291, 1)]) (.cons p2 (.cons p5 (.cons p73291 .nil))) (by decide +kernel)
private theorem p2261763347 : Nat.Prime 2261763347 :=
  certified_prime (a:=2) (f:=[(2, 1), (1543, 1), (732911, 1)]) (.cons p2 (.cons p1543 (.cons p732911 .nil))) (by decide +kernel)
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p326467 : Nat.Prime 326467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (2591, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2591 .nil)))) (by decide +kernel)
private theorem p2261763377 : Nat.Prime 2261763377 :=
  certified_prime (a:=3) (f:=[(2, 4), (433, 1), (326467, 1)]) (.cons p2 (.cons p433 (.cons p326467 .nil))) (by decide +kernel)
private theorem row11888 : Covered 11888 11889 :=
  one (certified_pair (j:=11888) (d:=15) p2261763347 p2261763377 (by decide +kernel))
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p2262143773 : Nat.Prime 2262143773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (2383, 1), (3767, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2383 (.cons p3767 .nil))))) (by decide +kernel)
private theorem p5800369 : Nat.Prime 5800369 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (61, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p283 .nil))))) (by decide +kernel)
private theorem p2262143911 : Nat.Prime 2262143911 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (5800369, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p5800369 .nil))))) (by decide +kernel)
private theorem row11889 : Covered 11889 11890 :=
  one (certified_pair (j:=11889) (d:=69) p2262143773 p2262143911 (by decide +kernel))
private theorem p59540111 : Nat.Prime 59540111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (89, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p89 (.cons p503 .nil)))))) (by decide +kernel)
private theorem p2262524219 : Nat.Prime 2262524219 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59540111, 1)]) (.cons p2 (.cons p19 (.cons p59540111 .nil))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p128669 : Nat.Prime 128669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1693, 1)]) (.cons p2 (.cons p19 (.cons p1693 .nil))) (by decide +kernel)
private theorem p257339 : Nat.Prime 257339 :=
  certified_prime (a:=2) (f:=[(2, 1), (128669, 1)]) (.cons p2 (.cons p128669 .nil)) (by decide +kernel)
private theorem p2262524489 : Nat.Prime 2262524489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (157, 1), (257339, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p257339 .nil)))) (by decide +kernel)
private theorem row11890 : Covered 11890 11891 :=
  one (certified_pair (j:=11890) (d:=135) p2262524219 p2262524489 (by decide +kernel))
private theorem p39133 : Nat.Prime 39133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (1087, 1)]) (.cons p2 (.cons p3 (.cons p1087 .nil))) (by decide +kernel)
private theorem p2262904859 : Nat.Prime 2262904859 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (997, 1), (39133, 1)]) (.cons p2 (.cons p29 (.cons p997 (.cons p39133 .nil)))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p365929 : Nat.Prime 365929 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (79, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p193 .nil)))) (by decide +kernel)
private theorem p2262904937 : Nat.Prime 2262904937 :=
  certified_prime (a:=3) (f:=[(2, 3), (773, 1), (365929, 1)]) (.cons p2 (.cons p773 (.cons p365929 .nil))) (by decide +kernel)
private theorem row11891 : Covered 11891 11892 :=
  one (certified_pair (j:=11891) (d:=39) p2262904859 p2262904937 (by decide +kernel))
private theorem p71741 : Nat.Prime 71741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p211 .nil)))) (by decide +kernel)
private theorem p2263285069 : Nat.Prime 2263285069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (239, 1), (71741, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p239 (.cons p71741 .nil))))) (by decide +kernel)
private theorem p390491 : Nat.Prime 390491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (2297, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2297 .nil)))) (by decide +kernel)
private theorem p53887759 : Nat.Prime 53887759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (390491, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p390491 .nil)))) (by decide +kernel)
private theorem p2263285879 : Nat.Prime 2263285879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (53887759, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53887759 .nil)))) (by decide +kernel)
private theorem row11892 : Covered 11892 11893 :=
  one (certified_pair (j:=11892) (d:=405) p2263285069 p2263285879 (by decide +kernel))
private theorem p99023 : Nat.Prime 99023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (643, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p643 .nil)))) (by decide +kernel)
private theorem p226366579 : Nat.Prime 226366579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (127, 1), (99023, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p99023 .nil)))) (by decide +kernel)
private theorem p2263665791 : Nat.Prime 2263665791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (226366579, 1)]) (.cons p2 (.cons p5 (.cons p226366579 .nil))) (by decide +kernel)
private theorem p2263666373 : Nat.Prime 2263666373 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (43, 1), (739, 1), (1619, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p739 (.cons p1619 .nil))))) (by decide +kernel)
private theorem row11893 : Covered 11893 11894 :=
  one (certified_pair (j:=11893) (d:=291) p2263665791 p2263666373 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p38821 : Nat.Prime 38821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p647 .nil)))) (by decide +kernel)
private theorem p388211 : Nat.Prime 388211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (38821, 1)]) (.cons p2 (.cons p5 (.cons p38821 .nil))) (by decide +kernel)
private theorem p566011639 : Nat.Prime 566011639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (388211, 1)]) (.cons p2 (.cons p3 (.cons p388211 .nil))) (by decide +kernel)
private theorem p2264046557 : Nat.Prime 2264046557 :=
  certified_prime (a:=2) (f:=[(2, 2), (566011639, 1)]) (.cons p2 (.cons p566011639 .nil)) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p13627 : Nat.Prime 13627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p872129 : Nat.Prime 872129 :=
  certified_prime (a:=3) (f:=[(2, 6), (13627, 1)]) (.cons p2 (.cons p13627 .nil)) (by decide +kernel)
private theorem p1132023443 : Nat.Prime 1132023443 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (59, 1), (872129, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p872129 .nil)))) (by decide +kernel)
private theorem p2264046887 : Nat.Prime 2264046887 :=
  certified_prime (a:=5) (f:=[(2, 1), (1132023443, 1)]) (.cons p2 (.cons p1132023443 .nil)) (by decide +kernel)
private theorem row11894 : Covered 11894 11895 :=
  one (certified_pair (j:=11894) (d:=165) p2264046557 p2264046887 (by decide +kernel))
private theorem p64613 : Nat.Prime 64613 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (557, 1)]) (.cons p2 (.cons p29 (.cons p557 .nil))) (by decide +kernel)
private theorem p2264427199 : Nat.Prime 2264427199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (11, 1), (59, 1), (64613, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p64613 .nil))))) (by decide +kernel)
private theorem p143609 : Nat.Prime 143609 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (619, 1)]) (.cons p2 (.cons p29 (.cons p619 .nil))) (by decide +kernel)
private theorem p2584963 : Nat.Prime 2584963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (143609, 1)]) (.cons p2 (.cons p3 (.cons p143609 .nil))) (by decide +kernel)
private theorem p2264427589 : Nat.Prime 2264427589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (2584963, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p2584963 .nil)))) (by decide +kernel)
private theorem row11895 : Covered 11895 11896 :=
  one (certified_pair (j:=11895) (d:=195) p2264427199 p2264427589 (by decide +kernel))
private theorem p283100981 : Nat.Prime 283100981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (101, 1), (269, 1), (521, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p269 (.cons p521 .nil))))) (by decide +kernel)
private theorem p2264807849 : Nat.Prime 2264807849 :=
  certified_prime (a:=3) (f:=[(2, 3), (283100981, 1)]) (.cons p2 (.cons p283100981 .nil)) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p224951 : Nat.Prime 224951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (11, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p409 .nil)))) (by decide +kernel)
private theorem p1349707 : Nat.Prime 1349707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (224951, 1)]) (.cons p2 (.cons p3 (.cons p224951 .nil))) (by decide +kernel)
private theorem p2264808347 : Nat.Prime 2264808347 :=
  certified_prime (a:=2) (f:=[(2, 1), (839, 1), (1349707, 1)]) (.cons p2 (.cons p839 (.cons p1349707 .nil))) (by decide +kernel)
private theorem row11896 : Covered 11896 11897 :=
  one (certified_pair (j:=11896) (d:=249) p2264807849 p2264808347 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p15161 : Nat.Prime 15161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p379 .nil))) (by decide +kernel)
private theorem p30323 : Nat.Prime 30323 :=
  certified_prime (a:=2) (f:=[(2, 1), (15161, 1)]) (.cons p2 (.cons p15161 .nil)) (by decide +kernel)
private theorem p2265188747 : Nat.Prime 2265188747 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (911, 1), (30323, 1)]) (.cons p2 (.cons p41 (.cons p911 (.cons p30323 .nil)))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9438287 : Nat.Prime 9438287 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (61, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p61 (.cons p541 .nil))))) (by decide +kernel)
private theorem p56629723 : Nat.Prime 56629723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9438287, 1)]) (.cons p2 (.cons p3 (.cons p9438287 .nil))) (by decide +kernel)
private theorem p2265188921 : Nat.Prime 2265188921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (56629723, 1)]) (.cons p2 (.cons p5 (.cons p56629723 .nil))) (by decide +kernel)
private theorem row11897 : Covered 11897 11898 :=
  one (certified_pair (j:=11897) (d:=87) p2265188747 p2265188921 (by decide +kernel))
private theorem p114077 : Nat.Prime 114077 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 2), (79, 1)]) (.cons p2 (.cons p19 (.cons p79 .nil))) (by decide +kernel)
private theorem p2265569221 : Nat.Prime 2265569221 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (331, 1), (114077, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 (.cons p114077 .nil))))) (by decide +kernel)
private theorem p225161 : Nat.Prime 225161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p433 .nil)))) (by decide +kernel)
private theorem p2265569983 : Nat.Prime 2265569983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (43, 1), (225161, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p225161 .nil))))) (by decide +kernel)
private theorem row11898 : Covered 11898 11899 :=
  one (certified_pair (j:=11898) (d:=381) p2265569221 p2265569983 (by decide +kernel))
private theorem p208459 : Nat.Prime 208459 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (37, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p313 .nil)))) (by decide +kernel)
private theorem p2265949331 : Nat.Prime 2265949331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1087, 1), (208459, 1)]) (.cons p2 (.cons p5 (.cons p1087 (.cons p208459 .nil)))) (by decide +kernel)
private theorem p950483 : Nat.Prime 950483 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (139, 1), (263, 1)]) (.cons p2 (.cons p13 (.cons p139 (.cons p263 .nil)))) (by decide +kernel)
private theorem p2265951473 : Nat.Prime 2265951473 :=
  certified_prime (a:=3) (f:=[(2, 4), (149, 1), (950483, 1)]) (.cons p2 (.cons p149 (.cons p950483 .nil))) (by decide +kernel)
private theorem row11899 : Covered 11899 11900 :=
  one (certified_pair (j:=11899) (d:=1071) p2265949331 p2265951473 (by decide +kernel))
private theorem p35411419 : Nat.Prime 35411419 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 5), (7, 2), (1487, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1487 .nil)))) (by decide +kernel)
private theorem p2266330817 : Nat.Prime 2266330817 :=
  certified_prime (a:=3) (f:=[(2, 6), (35411419, 1)]) (.cons p2 (.cons p35411419 .nil)) (by decide +kernel)
private theorem p4120603 : Nat.Prime 4120603 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (359, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p1913 .nil)))) (by decide +kernel)
private theorem p2266331651 : Nat.Prime 2266331651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (4120603, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4120603 .nil)))) (by decide +kernel)
private theorem row11900 : Covered 11900 11901 :=
  one (certified_pair (j:=11900) (d:=417) p2266330817 p2266331651 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p159403 : Nat.Prime 159403 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p857 .nil)))) (by decide +kernel)
private theorem p1594031 : Nat.Prime 1594031 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (159403, 1)]) (.cons p2 (.cons p5 (.cons p159403 .nil))) (by decide +kernel)
private theorem p2266712083 : Nat.Prime 2266712083 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (79, 1), (1594031, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1594031 .nil)))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p2266712113 : Nat.Prime 2266712113 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (1483, 1), (4549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1483 (.cons p4549 .nil))))) (by decide +kernel)
private theorem row11901 : Covered 11901 11902 :=
  one (certified_pair (j:=11901) (d:=15) p2266712083 p2266712113 (by decide +kernel))
private theorem p9721 : Nat.Prime 9721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1133546369 : Nat.Prime 1133546369 :=
  certified_prime (a:=3) (f:=[(2, 7), (911, 1), (9721, 1)]) (.cons p2 (.cons p911 (.cons p9721 .nil))) (by decide +kernel)
private theorem p2267092739 : Nat.Prime 2267092739 :=
  certified_prime (a:=2) (f:=[(2, 1), (1133546369, 1)]) (.cons p2 (.cons p1133546369 .nil)) (by decide +kernel)
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p210853 : Nat.Prime 210853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (5857, 1)]) (.cons p2 (.cons p3 (.cons p5857 .nil))) (by decide +kernel)
private theorem p1265119 : Nat.Prime 1265119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (210853, 1)]) (.cons p2 (.cons p3 (.cons p210853 .nil))) (by decide +kernel)
private theorem p2267093249 : Nat.Prime 2267093249 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 1), (1265119, 1)]) (.cons p2 (.cons p7 (.cons p1265119 .nil))) (by decide +kernel)
private theorem row11902 : Covered 11902 11903 :=
  one (certified_pair (j:=11902) (d:=255) p2267092739 p2267093249 (by decide +kernel))
private theorem p53951 : Nat.Prime 53951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (13, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p107903 : Nat.Prime 107903 :=
  certified_prime (a:=5) (f:=[(2, 1), (53951, 1)]) (.cons p2 (.cons p53951 .nil)) (by decide +kernel)
private theorem p2267473643 : Nat.Prime 2267473643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (79, 1), (107903, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p79 (.cons p107903 .nil))))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p103067 : Nat.Prime 103067 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (1777, 1)]) (.cons p2 (.cons p29 (.cons p1777 .nil))) (by decide +kernel)
private theorem p11337371 : Nat.Prime 11337371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (103067, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p103067 .nil)))) (by decide +kernel)
private theorem p2267474201 : Nat.Prime 2267474201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (11337371, 1)]) (.cons p2 (.cons p5 (.cons p11337371 .nil))) (by decide +kernel)
private theorem row11903 : Covered 11903 11904 :=
  one (certified_pair (j:=11903) (d:=279) p2267473643 p2267474201 (by decide +kernel))
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p13999 : Nat.Prime 13999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p2333 .nil))) (by decide +kernel)
private theorem p139991 : Nat.Prime 139991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13999, 1)]) (.cons p2 (.cons p5 (.cons p13999 .nil))) (by decide +kernel)
private theorem p62995951 : Nat.Prime 62995951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (139991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139991 .nil)))) (by decide +kernel)
private theorem p377975707 : Nat.Prime 377975707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (62995951, 1)]) (.cons p2 (.cons p3 (.cons p62995951 .nil))) (by decide +kernel)
private theorem p2267854243 : Nat.Prime 2267854243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (377975707, 1)]) (.cons p2 (.cons p3 (.cons p377975707 .nil))) (by decide +kernel)
private theorem p674957 : Nat.Prime 674957 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (83, 1), (107, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p107 .nil)))) (by decide +kernel)
private theorem p2267855521 : Nat.Prime 2267855521 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (674957, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p674957 .nil))))) (by decide +kernel)
private theorem row11904 : Covered 11904 11905 :=
  one (certified_pair (j:=11904) (d:=639) p2267854243 p2267855521 (by decide +kernel))
private theorem p14939 : Nat.Prime 14939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p29879 : Nat.Prime 29879 :=
  certified_prime (a:=11) (f:=[(2, 1), (14939, 1)]) (.cons p2 (.cons p14939 .nil)) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p37957 : Nat.Prime 37957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p3163 .nil))) (by decide +kernel)
private theorem p2268234407 : Nat.Prime 2268234407 :=
  certified_prime (a:=5) (f:=[(2, 1), (29879, 1), (37957, 1)]) (.cons p2 (.cons p29879 (.cons p37957 .nil))) (by decide +kernel)
private theorem p67187 : Nat.Prime 67187 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4799, 1)]) (.cons p2 (.cons p7 (.cons p4799 .nil))) (by decide +kernel)
private theorem p537497 : Nat.Prime 537497 :=
  certified_prime (a:=3) (f:=[(2, 3), (67187, 1)]) (.cons p2 (.cons p67187 .nil)) (by decide +kernel)
private theorem p2268237341 : Nat.Prime 2268237341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (211, 1), (537497, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p537497 .nil)))) (by decide +kernel)
private theorem row11905 : Covered 11905 11906 :=
  one (certified_pair (j:=11905) (d:=1467) p2268234407 p2268237341 (by decide +kernel))
private theorem p2268616817 : Nat.Prime 2268616817 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (37, 1), (173, 1), (1303, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p173 (.cons p1303 .nil))))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p17047 : Nat.Prime 17047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p1022821 : Nat.Prime 1022821 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17047, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17047 .nil)))) (by decide +kernel)
private theorem p2268616979 : Nat.Prime 2268616979 :=
  certified_prime (a:=2) (f:=[(2, 1), (1109, 1), (1022821, 1)]) (.cons p2 (.cons p1109 (.cons p1022821 .nil))) (by decide +kernel)
private theorem row11906 : Covered 11906 11907 :=
  one (certified_pair (j:=11906) (d:=81) p2268616817 p2268616979 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7351 : Nat.Prime 7351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p264637 : Nat.Prime 264637 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7351, 1)]) (.cons p2 (.cons p3 (.cons p7351 .nil))) (by decide +kernel)
private theorem p2268997639 : Nat.Prime 2268997639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (1429, 1), (264637, 1)]) (.cons p2 (.cons p3 (.cons p1429 (.cons p264637 .nil)))) (by decide +kernel)
private theorem p53173 : Nat.Prime 53173 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 2), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p189083189 : Nat.Prime 189083189 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (127, 1), (53173, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p53173 .nil)))) (by decide +kernel)
private theorem p2268998269 : Nat.Prime 2268998269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (189083189, 1)]) (.cons p2 (.cons p3 (.cons p189083189 .nil))) (by decide +kernel)
private theorem row11907 : Covered 11907 11908 :=
  one (certified_pair (j:=11907) (d:=315) p2268997639 p2268998269 (by decide +kernel))
private theorem p812233 : Nat.Prime 812233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (29, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p389 .nil)))) (by decide +kernel)
private theorem p2269379003 : Nat.Prime 2269379003 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (127, 1), (812233, 1)]) (.cons p2 (.cons p11 (.cons p127 (.cons p812233 .nil)))) (by decide +kernel)
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p56734477 : Nat.Prime 56734477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (397, 1), (11909, 1)]) (.cons p2 (.cons p3 (.cons p397 (.cons p11909 .nil)))) (by decide +kernel)
private theorem p2269379081 : Nat.Prime 2269379081 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (56734477, 1)]) (.cons p2 (.cons p5 (.cons p56734477 .nil))) (by decide +kernel)
private theorem row11908 : Covered 11908 11909 :=
  one (certified_pair (j:=11908) (d:=39) p2269379003 p2269379081 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p2633131 : Nat.Prime 2633131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1721 .nil))))) (by decide +kernel)
private theorem p2269758923 : Nat.Prime 2269758923 :=
  certified_prime (a:=2) (f:=[(2, 1), (431, 1), (2633131, 1)]) (.cons p2 (.cons p431 (.cons p2633131 .nil))) (by decide +kernel)
private theorem p11348807 : Nat.Prime 11348807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (61, 1), (97, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p97 (.cons p137 .nil))))) (by decide +kernel)
private theorem p2269761401 : Nat.Prime 2269761401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (11348807, 1)]) (.cons p2 (.cons p5 (.cons p11348807 .nil))) (by decide +kernel)
private theorem row11909 : Covered 11909 11910 :=
  one (certified_pair (j:=11909) (d:=1239) p2269758923 p2269761401 (by decide +kernel))
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p60133 : Nat.Prime 60133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5011, 1)]) (.cons p2 (.cons p3 (.cons p5011 .nil))) (by decide +kernel)
private theorem p2270141017 : Nat.Prime 2270141017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 2), (13, 1), (60133, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p60133 .nil))))) (by decide +kernel)
private theorem p21701 : Nat.Prime 21701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2270141611 : Nat.Prime 2270141611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (317, 1), (21701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p317 (.cons p21701 .nil)))))) (by decide +kernel)
private theorem row11910 : Covered 11910 11911 :=
  one (certified_pair (j:=11910) (d:=297) p2270141017 p2270141611 (by decide +kernel))
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p2270522453 : Nat.Prime 2270522453 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (107, 1), (419, 1), (1151, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p419 (.cons p1151 .nil))))) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p415999 : Nat.Prime 415999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 2), (191, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p191 .nil)))) (by decide +kernel)
private theorem p2270522543 : Nat.Prime 2270522543 :=
  certified_prime (a:=5) (f:=[(2, 1), (2729, 1), (415999, 1)]) (.cons p2 (.cons p2729 (.cons p415999 .nil))) (by decide +kernel)
private theorem row11911 : Covered 11911 11912 :=
  one (certified_pair (j:=11911) (d:=45) p2270522453 p2270522543 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p30937 : Nat.Prime 30937 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p556867 : Nat.Prime 556867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (30937, 1)]) (.cons p2 (.cons p3 (.cons p30937 .nil))) (by decide +kernel)
private theorem p2270903627 : Nat.Prime 2270903627 :=
  certified_prime (a:=2) (f:=[(2, 1), (2039, 1), (556867, 1)]) (.cons p2 (.cons p2039 (.cons p556867 .nil))) (by decide +kernel)
private theorem p2270903801 : Nat.Prime 2270903801 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (11, 2), (107, 1), (877, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p107 (.cons p877 .nil))))) (by decide +kernel)
private theorem row11912 : Covered 11912 11913 :=
  one (certified_pair (j:=11912) (d:=87) p2270903627 p2270903801 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p56131 : Nat.Prime 56131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p31545623 : Nat.Prime 31545623 :=
  certified_prime (a:=5) (f:=[(2, 1), (281, 1), (56131, 1)]) (.cons p2 (.cons p281 (.cons p56131 .nil))) (by decide +kernel)
private theorem p2271284857 : Nat.Prime 2271284857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (31545623, 1)]) (.cons p2 (.cons p3 (.cons p31545623 .nil))) (by decide +kernel)
private theorem p13633 : Nat.Prime 13633 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p13883 : Nat.Prime 13883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p631 .nil))) (by decide +kernel)
private theorem p27767 : Nat.Prime 27767 :=
  certified_prime (a:=5) (f:=[(2, 1), (13883, 1)]) (.cons p2 (.cons p13883 .nil)) (by decide +kernel)
private theorem p2271285067 : Nat.Prime 2271285067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13633, 1), (27767, 1)]) (.cons p2 (.cons p3 (.cons p13633 (.cons p27767 .nil)))) (by decide +kernel)
private theorem row11913 : Covered 11913 11914 :=
  one (certified_pair (j:=11913) (d:=105) p2271284857 p2271285067 (by decide +kernel))
private theorem p13499 : Nat.Prime 13499 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (397, 1)]) (.cons p2 (.cons p17 (.cons p397 .nil))) (by decide +kernel)
private theorem p42071 : Nat.Prime 42071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p601 .nil)))) (by decide +kernel)
private theorem p2271665717 : Nat.Prime 2271665717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13499, 1), (42071, 1)]) (.cons p2 (.cons p13499 (.cons p42071 .nil))) (by decide +kernel)
private theorem p224473 : Nat.Prime 224473 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (47, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p199 .nil)))) (by decide +kernel)
private theorem p567916691 : Nat.Prime 567916691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (23, 1), (224473, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p224473 .nil))))) (by decide +kernel)
private theorem p1135833383 : Nat.Prime 1135833383 :=
  certified_prime (a:=5) (f:=[(2, 1), (567916691, 1)]) (.cons p2 (.cons p567916691 .nil)) (by decide +kernel)
private theorem p2271666767 : Nat.Prime 2271666767 :=
  certified_prime (a:=5) (f:=[(2, 1), (1135833383, 1)]) (.cons p2 (.cons p1135833383 .nil)) (by decide +kernel)
private theorem row11914 : Covered 11914 11915 :=
  one (certified_pair (j:=11914) (d:=525) p2271665717 p2271666767 (by decide +kernel))
private theorem p69473 : Nat.Prime 69473 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (167, 1)]) (.cons p2 (.cons p13 (.cons p167 .nil))) (by decide +kernel)
private theorem p972623 : Nat.Prime 972623 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (69473, 1)]) (.cons p2 (.cons p7 (.cons p69473 .nil))) (by decide +kernel)
private theorem p2272047329 : Nat.Prime 2272047329 :=
  certified_prime (a:=3) (f:=[(2, 5), (73, 1), (972623, 1)]) (.cons p2 (.cons p73 (.cons p972623 .nil))) (by decide +kernel)
private theorem p2272047779 : Nat.Prime 2272047779 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (11, 1), (13, 1), (19, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p19 (.cons p23 (.cons p53 .nil))))))) (by decide +kernel)
private theorem row11915 : Covered 11915 11916 :=
  one (certified_pair (j:=11915) (d:=225) p2272047329 p2272047779 (by decide +kernel))
private theorem p31249 : Nat.Prime 31249 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1874941 : Nat.Prime 1874941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31249, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31249 .nil)))) (by decide +kernel)
private theorem p2272428493 : Nat.Prime 2272428493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1), (1874941, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p1874941 .nil)))) (by decide +kernel)
private theorem p115153 : Nat.Prime 115153 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (2399, 1)]) (.cons p2 (.cons p3 (.cons p2399 .nil))) (by decide +kernel)
private theorem p2272429303 : Nat.Prime 2272429303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (23, 1), (115153, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p23 (.cons p115153 .nil)))))) (by decide +kernel)
private theorem row11916 : Covered 11916 11917 :=
  one (certified_pair (j:=11916) (d:=405) p2272428493 p2272429303 (by decide +kernel))
private theorem p12721 : Nat.Prime 12721 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2272810187 : Nat.Prime 2272810187 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 1), (569, 1), (12721, 1)]) (.cons p2 (.cons p157 (.cons p569 (.cons p12721 .nil)))) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p45971 : Nat.Prime 45971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4597, 1)]) (.cons p2 (.cons p5 (.cons p4597 .nil))) (by decide +kernel)
private theorem p551653 : Nat.Prime 551653 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (45971, 1)]) (.cons p2 (.cons p3 (.cons p45971 .nil))) (by decide +kernel)
private theorem p2272810361 : Nat.Prime 2272810361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (103, 1), (551653, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p551653 .nil)))) (by decide +kernel)
private theorem row11917 : Covered 11917 11918 :=
  one (certified_pair (j:=11917) (d:=87) p2272810187 p2272810361 (by decide +kernel))
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p115979 : Nat.Prime 115979 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (563, 1)]) (.cons p2 (.cons p103 (.cons p563 .nil))) (by decide +kernel)
private theorem p927833 : Nat.Prime 927833 :=
  certified_prime (a:=3) (f:=[(2, 3), (115979, 1)]) (.cons p2 (.cons p115979 .nil)) (by decide +kernel)
private theorem p2273190851 : Nat.Prime 2273190851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 2), (927833, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p927833 .nil)))) (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p35518633 : Nat.Prime 35518633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (293, 1), (5051, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p5051 .nil)))) (by decide +kernel)
private theorem p2273192513 : Nat.Prime 2273192513 :=
  certified_prime (a:=3) (f:=[(2, 6), (35518633, 1)]) (.cons p2 (.cons p35518633 .nil)) (by decide +kernel)
private theorem row11918 : Covered 11918 11919 :=
  one (certified_pair (j:=11918) (d:=831) p2273190851 p2273192513 (by decide +kernel))
private theorem p2273571847 : Nat.Prime 2273571847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (53, 1), (26189, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p53 (.cons p26189 .nil)))))) (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p252283 : Nat.Prime 252283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (2213, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2213 .nil)))) (by decide +kernel)
private theorem p2273574397 : Nat.Prime 2273574397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (751, 1), (252283, 1)]) (.cons p2 (.cons p3 (.cons p751 (.cons p252283 .nil)))) (by decide +kernel)
private theorem row11919 : Covered 11919 11920 :=
  one (certified_pair (j:=11919) (d:=1275) p2273571847 p2273574397 (by decide +kernel))
private theorem p725113 : Nat.Prime 725113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 5), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p2273954369 : Nat.Prime 2273954369 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2), (725113, 1)]) (.cons p2 (.cons p7 (.cons p725113 .nil))) (by decide +kernel)
private theorem p187651 : Nat.Prime 187651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 .nil)))) (by decide +kernel)
private theorem p2273954819 : Nat.Prime 2273954819 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (83, 1), (187651, 1)]) (.cons p2 (.cons p73 (.cons p83 (.cons p187651 .nil)))) (by decide +kernel)
private theorem row11920 : Covered 11920 11921 :=
  one (certified_pair (j:=11920) (d:=225) p2273954369 p2273954819 (by decide +kernel))
private theorem p2260771 : Nat.Prime 2260771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (179, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 (.cons p421 .nil))))) (by decide +kernel)
private theorem p2274335627 : Nat.Prime 2274335627 :=
  certified_prime (a:=2) (f:=[(2, 1), (503, 1), (2260771, 1)]) (.cons p2 (.cons p503 (.cons p2260771 .nil))) (by decide +kernel)
private theorem p341287 : Nat.Prime 341287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (5171, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5171 .nil)))) (by decide +kernel)
private theorem p2274336569 : Nat.Prime 2274336569 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (17, 1), (341287, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p341287 .nil)))) (by decide +kernel)
private theorem row11921 : Covered 11921 11922 :=
  one (certified_pair (j:=11921) (d:=471) p2274335627 p2274336569 (by decide +kernel))
private theorem p44383 : Nat.Prime 44383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p569 .nil)))) (by decide +kernel)
private theorem p2274717517 : Nat.Prime 2274717517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4271, 1), (44383, 1)]) (.cons p2 (.cons p3 (.cons p4271 (.cons p44383 .nil)))) (by decide +kernel)
private theorem p2274717751 : Nat.Prime 2274717751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (47, 2), (1373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p1373 .nil))))) (by decide +kernel)
private theorem row11922 : Covered 11922 11923 :=
  one (certified_pair (j:=11922) (d:=117) p2274717517 p2274717751 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p20357 : Nat.Prime 20357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (727, 1)]) (.cons p2 (.cons p7 (.cons p727 .nil))) (by decide +kernel)
private theorem p113754917 : Nat.Prime 113754917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (127, 1), (20357, 1)]) (.cons p2 (.cons p11 (.cons p127 (.cons p20357 .nil)))) (by decide +kernel)
private theorem p2275098341 : Nat.Prime 2275098341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (113754917, 1)]) (.cons p2 (.cons p5 (.cons p113754917 .nil))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p2275100063 : Nat.Prime 2275100063 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (59, 1), (449, 1), (1867, 1)]) (.cons p2 (.cons p23 (.cons p59 (.cons p449 (.cons p1867 .nil))))) (by decide +kernel)
private theorem row11923 : Covered 11923 11924 :=
  one (certified_pair (j:=11923) (d:=861) p2275098341 p2275100063 (by decide +kernel))
private theorem p31079 : Nat.Prime 31079 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (379, 1)]) (.cons p2 (.cons p41 (.cons p379 .nil))) (by decide +kernel)
private theorem p3978113 : Nat.Prime 3978113 :=
  certified_prime (a:=3) (f:=[(2, 7), (31079, 1)]) (.cons p2 (.cons p31079 .nil)) (by decide +kernel)
private theorem p2275480637 : Nat.Prime 2275480637 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (3978113, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p3978113 .nil)))) (by decide +kernel)
private theorem p2275480967 : Nat.Prime 2275480967 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (43, 1), (59, 2), (691, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p59 (.cons p691 .nil))))) (by decide +kernel)
private theorem row11924 : Covered 11924 11925 :=
  one (certified_pair (j:=11924) (d:=165) p2275480637 p2275480967 (by decide +kernel))
private theorem p277883 : Nat.Prime 277883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (743, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p743 .nil)))) (by decide +kernel)
private theorem p2275861771 : Nat.Prime 2275861771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (277883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p277883 .nil)))))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p177913 : Nat.Prime 177913 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 .nil)))) (by decide +kernel)
private theorem p2275863097 : Nat.Prime 2275863097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (41, 1), (177913, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p177913 .nil))))) (by decide +kernel)
private theorem row11925 : Covered 11925 11926 :=
  one (certified_pair (j:=11925) (d:=663) p2275861771 p2275863097 (by decide +kernel))
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p11383 : Nat.Prime 11383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p273193 : Nat.Prime 273193 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11383, 1)]) (.cons p2 (.cons p3 (.cons p11383 .nil))) (by decide +kernel)
private theorem p2276244077 : Nat.Prime 2276244077 :=
  certified_prime (a:=2) (f:=[(2, 2), (2083, 1), (273193, 1)]) (.cons p2 (.cons p2083 (.cons p273193 .nil))) (by decide +kernel)
private theorem p136139 : Nat.Prime 136139 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (1583, 1)]) (.cons p2 (.cons p43 (.cons p1583 .nil))) (by decide +kernel)
private theorem p59901161 : Nat.Prime 59901161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (136139, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p136139 .nil)))) (by decide +kernel)
private theorem p2276244119 : Nat.Prime 2276244119 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (59901161, 1)]) (.cons p2 (.cons p19 (.cons p59901161 .nil))) (by decide +kernel)
private theorem row11926 : Covered 11926 11927 :=
  one (certified_pair (j:=11926) (d:=21) p2276244077 p2276244119 (by decide +kernel))
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p32523217 : Nat.Prime 32523217 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (31, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p1987 .nil))))) (by decide +kernel)
private theorem p2276625191 : Nat.Prime 2276625191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (32523217, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p32523217 .nil)))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p171329 : Nat.Prime 171329 :=
  certified_prime (a:=3) (f:=[(2, 6), (2677, 1)]) (.cons p2 (.cons p2677 .nil)) (by decide +kernel)
private theorem p342659 : Nat.Prime 342659 :=
  certified_prime (a:=2) (f:=[(2, 1), (171329, 1)]) (.cons p2 (.cons p171329 .nil)) (by decide +kernel)
private theorem p2276626397 : Nat.Prime 2276626397 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (151, 1), (342659, 1)]) (.cons p2 (.cons p11 (.cons p151 (.cons p342659 .nil)))) (by decide +kernel)
private theorem row11927 : Covered 11927 11928 :=
  one (certified_pair (j:=11927) (d:=603) p2276625191 p2276626397 (by decide +kernel))
private theorem p14596201 : Nat.Prime 14596201 :=
  certified_prime (a:=38) (f:=[(2, 3), (3, 4), (5, 2), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2277007357 : Nat.Prime 2277007357 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (14596201, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p14596201 .nil)))) (by decide +kernel)
private theorem p4685201 : Nat.Prime 4685201 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (13, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2277007687 : Nat.Prime 2277007687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (4685201, 1)]) (.cons p2 (.cons p3 (.cons p4685201 .nil))) (by decide +kernel)
private theorem row11928 : Covered 11928 11929 :=
  one (certified_pair (j:=11928) (d:=165) p2277007357 p2277007687 (by decide +kernel))
private theorem p2277388667 : Nat.Prime 2277388667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (109, 1), (113, 1), (281, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p109 (.cons p113 (.cons p281 .nil)))))) (by decide +kernel)
private theorem p12377119 : Nat.Prime 12377119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (107, 1), (1483, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 (.cons p1483 .nil))))) (by decide +kernel)
private theorem p2277389897 : Nat.Prime 2277389897 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (12377119, 1)]) (.cons p2 (.cons p23 (.cons p12377119 .nil))) (by decide +kernel)
private theorem row11929 : Covered 11929 11930 :=
  one (certified_pair (j:=11929) (d:=615) p2277388667 p2277389897 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p282461 : Nat.Prime 282461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p487 .nil)))) (by decide +kernel)
private theorem p564923 : Nat.Prime 564923 :=
  certified_prime (a:=2) (f:=[(2, 1), (282461, 1)]) (.cons p2 (.cons p282461 .nil)) (by decide +kernel)
private theorem p3389539 : Nat.Prime 3389539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (564923, 1)]) (.cons p2 (.cons p3 (.cons p564923 .nil))) (by decide +kernel)
private theorem p284721277 : Nat.Prime 284721277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (3389539, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3389539 .nil)))) (by decide +kernel)
private theorem p1138885109 : Nat.Prime 1138885109 :=
  certified_prime (a:=2) (f:=[(2, 2), (284721277, 1)]) (.cons p2 (.cons p284721277 .nil)) (by decide +kernel)
private theorem p2277770219 : Nat.Prime 2277770219 :=
  certified_prime (a:=2) (f:=[(2, 1), (1138885109, 1)]) (.cons p2 (.cons p1138885109 .nil)) (by decide +kernel)
private theorem p2791387 : Nat.Prime 2791387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (79, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 (.cons p151 .nil))))) (by decide +kernel)
private theorem p16748323 : Nat.Prime 16748323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2791387, 1)]) (.cons p2 (.cons p3 (.cons p2791387 .nil))) (by decide +kernel)
private theorem p2277771929 : Nat.Prime 2277771929 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (16748323, 1)]) (.cons p2 (.cons p17 (.cons p16748323 .nil))) (by decide +kernel)
private theorem row11930 : Covered 11930 11931 :=
  one (certified_pair (j:=11930) (d:=855) p2277770219 p2277771929 (by decide +kernel))
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p2278152319 : Nat.Prime 2278152319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (53, 1), (73, 1), (7549, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p73 (.cons p7549 .nil)))))) (by decide +kernel)
private theorem p218969 : Nat.Prime 218969 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1), (271, 1)]) (.cons p2 (.cons p101 (.cons p271 .nil))) (by decide +kernel)
private theorem p2278153477 : Nat.Prime 2278153477 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (17, 2), (218969, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p218969 .nil)))) (by decide +kernel)
private theorem row11931 : Covered 11931 11932 :=
  one (certified_pair (j:=11931) (d:=579) p2278152319 p2278153477 (by decide +kernel))
private theorem p34919 : Nat.Prime 34919 :=
  certified_prime (a:=19) (f:=[(2, 1), (13, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p2278534589 : Nat.Prime 2278534589 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1483, 1), (34919, 1)]) (.cons p2 (.cons p11 (.cons p1483 (.cons p34919 .nil)))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p179497 : Nat.Prime 179497 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p2278534919 : Nat.Prime 2278534919 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (577, 1), (179497, 1)]) (.cons p2 (.cons p11 (.cons p577 (.cons p179497 .nil)))) (by decide +kernel)
private theorem row11932 : Covered 11932 11933 :=
  one (certified_pair (j:=11932) (d:=165) p2278534589 p2278534919 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p2841541 : Nat.Prime 2841541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (3643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p3643 .nil))))) (by decide +kernel)
private theorem p2278915883 : Nat.Prime 2278915883 :=
  certified_prime (a:=2) (f:=[(2, 1), (401, 1), (2841541, 1)]) (.cons p2 (.cons p401 (.cons p2841541 .nil))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p16831 : Nat.Prime 16831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p2278917401 : Nat.Prime 2278917401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (677, 1), (16831, 1)]) (.cons p2 (.cons p5 (.cons p677 (.cons p16831 .nil)))) (by decide +kernel)
private theorem row11933 : Covered 11933 11934 :=
  one (certified_pair (j:=11933) (d:=759) p2278915883 p2278917401 (by decide +kernel))
private theorem p2279297533 : Nat.Prime 2279297533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (37, 1), (271, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p271 (.cons p997 .nil)))))) (by decide +kernel)
private theorem p98543 : Nat.Prime 98543 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1699, 1)]) (.cons p2 (.cons p29 (.cons p1699 .nil))) (by decide +kernel)
private theorem p2279299591 : Nat.Prime 2279299591 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (257, 1), (98543, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p257 (.cons p98543 .nil))))) (by decide +kernel)
private theorem row11934 : Covered 11934 11935 :=
  one (certified_pair (j:=11934) (d:=1029) p2279297533 p2279299591 (by decide +kernel))
private theorem p452497 : Nat.Prime 452497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p857 .nil)))) (by decide +kernel)
private theorem p2279679887 : Nat.Prime 2279679887 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (229, 1), (452497, 1)]) (.cons p2 (.cons p11 (.cons p229 (.cons p452497 .nil)))) (by decide +kernel)
private theorem p942017 : Nat.Prime 942017 :=
  certified_prime (a:=3) (f:=[(2, 6), (41, 1), (359, 1)]) (.cons p2 (.cons p41 (.cons p359 .nil))) (by decide +kernel)
private theorem p2279681141 : Nat.Prime 2279681141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (942017, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p942017 .nil)))) (by decide +kernel)
private theorem row11935 : Covered 11935 11936 :=
  one (certified_pair (j:=11935) (d:=627) p2279679887 p2279681141 (by decide +kernel))
private theorem p13697 : Nat.Prime 13697 :=
  certified_prime (a:=3) (f:=[(2, 7), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p493093 : Nat.Prime 493093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13697, 1)]) (.cons p2 (.cons p3 (.cons p13697 .nil))) (by decide +kernel)
private theorem p2280062033 : Nat.Prime 2280062033 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 2), (493093, 1)]) (.cons p2 (.cons p17 (.cons p493093 .nil))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p94687 : Nat.Prime 94687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (43, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p367 .nil)))) (by decide +kernel)
private theorem p1140031481 : Nat.Prime 1140031481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1), (94687, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p94687 .nil))))) (by decide +kernel)
private theorem p2280062963 : Nat.Prime 2280062963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1140031481, 1)]) (.cons p2 (.cons p1140031481 .nil)) (by decide +kernel)
private theorem row11936 : Covered 11936 11937 :=
  one (certified_pair (j:=11936) (d:=465) p2280062033 p2280062963 (by decide +kernel))
private theorem p13711 : Nat.Prime 13711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 .nil)))) (by decide +kernel)
private theorem p82267 : Nat.Prime 82267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13711, 1)]) (.cons p2 (.cons p3 (.cons p13711 .nil))) (by decide +kernel)
private theorem p822671 : Nat.Prime 822671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (82267, 1)]) (.cons p2 (.cons p5 (.cons p82267 .nil))) (by decide +kernel)
private theorem p34552183 : Nat.Prime 34552183 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (822671, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p822671 .nil)))) (by decide +kernel)
private theorem p2280444079 : Nat.Prime 2280444079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (34552183, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p34552183 .nil)))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p21115231 : Nat.Prime 21115231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (541, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p541 (.cons p1301 .nil))))) (by decide +kernel)
private theorem p2280444949 : Nat.Prime 2280444949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (21115231, 1)]) (.cons p2 (.cons p3 (.cons p21115231 .nil))) (by decide +kernel)
private theorem row11937 : Covered 11937 11938 :=
  one (certified_pair (j:=11937) (d:=435) p2280444079 p2280444949 (by decide +kernel))
private theorem p228082639 : Nat.Prime 228082639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (79, 1), (1297, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p79 (.cons p1297 .nil)))))) (by decide +kernel)
private theorem p2280826391 : Nat.Prime 2280826391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (228082639, 1)]) (.cons p2 (.cons p5 (.cons p228082639 .nil))) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p570206683 : Nat.Prime 570206683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (19, 1), (311, 1), (1787, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p311 (.cons p1787 .nil))))) (by decide +kernel)
private theorem p2280826733 : Nat.Prime 2280826733 :=
  certified_prime (a:=2) (f:=[(2, 2), (570206683, 1)]) (.cons p2 (.cons p570206683 .nil)) (by decide +kernel)
private theorem row11938 : Covered 11938 11939 :=
  one (certified_pair (j:=11938) (d:=171) p2280826391 p2280826733 (by decide +kernel))
private theorem p49411 : Nat.Prime 49411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2865839 : Nat.Prime 2865839 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (49411, 1)]) (.cons p2 (.cons p29 (.cons p49411 .nil))) (by decide +kernel)
private theorem p5731679 : Nat.Prime 5731679 :=
  certified_prime (a:=7) (f:=[(2, 1), (2865839, 1)]) (.cons p2 (.cons p2865839 .nil)) (by decide +kernel)
private theorem p2281208243 : Nat.Prime 2281208243 :=
  certified_prime (a:=2) (f:=[(2, 1), (199, 1), (5731679, 1)]) (.cons p2 (.cons p199 (.cons p5731679 .nil))) (by decide +kernel)
private theorem p2281209041 : Nat.Prime 2281209041 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (53, 1), (59, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p59 (.cons p829 .nil)))))) (by decide +kernel)
private theorem row11939 : Covered 11939 11940 :=
  one (certified_pair (j:=11939) (d:=399) p2281208243 p2281209041 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1234627 : Nat.Prime 1234627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p593 .nil)))) (by decide +kernel)
private theorem p2281590697 : Nat.Prime 2281590697 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (1234627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1234627 .nil))))) (by decide +kernel)
private theorem p170141 : Nat.Prime 170141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p181 .nil)))) (by decide +kernel)
private theorem p2281590811 : Nat.Prime 2281590811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (149, 1), (170141, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p170141 .nil))))) (by decide +kernel)
private theorem row11940 : Covered 11940 11941 :=
  one (certified_pair (j:=11940) (d:=57) p2281590697 p2281590811 (by decide +kernel))
private theorem p2281972643 : Nat.Prime 2281972643 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1), (947, 1), (5171, 1)]) (.cons p2 (.cons p233 (.cons p947 (.cons p5171 .nil)))) (by decide +kernel)
private theorem p11789 : Nat.Prime 11789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (421, 1)]) (.cons p2 (.cons p7 (.cons p421 .nil))) (by decide +kernel)
private theorem p2281973153 : Nat.Prime 2281973153 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (263, 1), (11789, 1)]) (.cons p2 (.cons p23 (.cons p263 (.cons p11789 .nil)))) (by decide +kernel)
private theorem row11941 : Covered 11941 11942 :=
  one (certified_pair (j:=11941) (d:=255) p2281972643 p2281973153 (by decide +kernel))
private theorem p11939 : Nat.Prime 11939 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (127, 1)]) (.cons p2 (.cons p47 (.cons p127 .nil))) (by decide +kernel)
private theorem p23879 : Nat.Prime 23879 :=
  certified_prime (a:=7) (f:=[(2, 1), (11939, 1)]) (.cons p2 (.cons p11939 .nil)) (by decide +kernel)
private theorem p19341991 : Nat.Prime 19341991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (23879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23879 .nil)))) (by decide +kernel)
private theorem p2282354939 : Nat.Prime 2282354939 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (19341991, 1)]) (.cons p2 (.cons p59 (.cons p19341991 .nil))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p11959 : Nat.Prime 11959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p1993 .nil))) (by decide +kernel)
private theorem p574033 : Nat.Prime 574033 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11959, 1)]) (.cons p2 (.cons p3 (.cons p11959 .nil))) (by decide +kernel)
private theorem p2282355209 : Nat.Prime 2282355209 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (71, 1), (574033, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p574033 .nil)))) (by decide +kernel)
private theorem row11942 : Covered 11942 11943 :=
  one (certified_pair (j:=11942) (d:=135) p2282354939 p2282355209 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p2503001 : Nat.Prime 2503001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (2503, 1)]) (.cons p2 (.cons p5 (.cons p2503 .nil))) (by decide +kernel)
private theorem p20024009 : Nat.Prime 20024009 :=
  certified_prime (a:=3) (f:=[(2, 3), (2503001, 1)]) (.cons p2 (.cons p2503001 .nil)) (by decide +kernel)
private theorem p2282737027 : Nat.Prime 2282737027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (20024009, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p20024009 .nil)))) (by decide +kernel)
private theorem p1981543 : Nat.Prime 1981543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (83, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p83 (.cons p173 .nil))))) (by decide +kernel)
private theorem p2282737537 : Nat.Prime 2282737537 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 2), (1981543, 1)]) (.cons p2 (.cons p3 (.cons p1981543 .nil))) (by decide +kernel)
private theorem row11943 : Covered 11943 11944 :=
  one (certified_pair (j:=11943) (d:=255) p2282737027 p2282737537 (by decide +kernel))
private theorem p30137 : Nat.Prime 30137 :=
  certified_prime (a:=3) (f:=[(2, 3), (3767, 1)]) (.cons p2 (.cons p3767 .nil)) (by decide +kernel)
private theorem p37879 : Nat.Prime 37879 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (59, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p107 .nil)))) (by decide +kernel)
private theorem p2283118847 : Nat.Prime 2283118847 :=
  certified_prime (a:=5) (f:=[(2, 1), (30137, 1), (37879, 1)]) (.cons p2 (.cons p30137 (.cons p37879 .nil))) (by decide +kernel)
private theorem p7127 : Nat.Prime 7127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p7 (.cons p509 .nil))) (by decide +kernel)
private theorem p2283120197 : Nat.Prime 2283120197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (673, 1), (7127, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p673 (.cons p7127 .nil))))) (by decide +kernel)
private theorem row11944 : Covered 11944 11945 :=
  one (certified_pair (j:=11944) (d:=675) p2283118847 p2283120197 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p104623 : Nat.Prime 104623 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2283501599 : Nat.Prime 2283501599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (1559, 1), (104623, 1)]) (.cons p2 (.cons p7 (.cons p1559 (.cons p104623 .nil)))) (by decide +kernel)
private theorem p399493 : Nat.Prime 399493 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 6), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p2283501989 : Nat.Prime 2283501989 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1), (399493, 1)]) (.cons p2 (.cons p1429 (.cons p399493 .nil))) (by decide +kernel)
private theorem row11945 : Covered 11945 11946 :=
  one (certified_pair (j:=11945) (d:=195) p2283501599 p2283501989 (by decide +kernel))
private theorem p2283883633 : Nat.Prime 2283883633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (17, 1), (29, 1), (53, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p53 (.cons p607 .nil)))))) (by decide +kernel)
private theorem p71983 : Nat.Prime 71983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (31, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p43 .nil)))) (by decide +kernel)
private theorem p287933 : Nat.Prime 287933 :=
  certified_prime (a:=2) (f:=[(2, 2), (71983, 1)]) (.cons p2 (.cons p71983 .nil)) (by decide +kernel)
private theorem p380647427 : Nat.Prime 380647427 :=
  certified_prime (a:=2) (f:=[(2, 1), (661, 1), (287933, 1)]) (.cons p2 (.cons p661 (.cons p287933 .nil))) (by decide +kernel)
private theorem p2283884563 : Nat.Prime 2283884563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (380647427, 1)]) (.cons p2 (.cons p3 (.cons p380647427 .nil))) (by decide +kernel)
private theorem row11946 : Covered 11946 11947 :=
  one (certified_pair (j:=11946) (d:=465) p2283883633 p2283884563 (by decide +kernel))
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p28817 : Nat.Prime 28817 :=
  certified_prime (a:=3) (f:=[(2, 4), (1801, 1)]) (.cons p2 (.cons p1801 .nil)) (by decide +kernel)
private theorem p2284265957 : Nat.Prime 2284265957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (149, 1), (28817, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p149 (.cons p28817 .nil))))) (by decide +kernel)
private theorem p16481 : Nat.Prime 16481 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p7614223 : Nat.Prime 7614223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (16481, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p16481 .nil))))) (by decide +kernel)
private theorem p228426691 : Nat.Prime 228426691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7614223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7614223 .nil)))) (by decide +kernel)
private theorem p2284266911 : Nat.Prime 2284266911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (228426691, 1)]) (.cons p2 (.cons p5 (.cons p228426691 .nil))) (by decide +kernel)
private theorem row11947 : Covered 11947 11948 :=
  one (certified_pair (j:=11947) (d:=477) p2284265957 p2284266911 (by decide +kernel))
private theorem p80627 : Nat.Prime 80627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p443 .nil)))) (by decide +kernel)
private theorem p1128779 : Nat.Prime 1128779 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (80627, 1)]) (.cons p2 (.cons p7 (.cons p80627 .nil))) (by decide +kernel)
private theorem p2284648697 : Nat.Prime 2284648697 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (1128779, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p1128779 .nil)))) (by decide +kernel)
private theorem p409729 : Nat.Prime 409729 :=
  certified_prime (a:=14) (f:=[(2, 7), (3, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1142324453 : Nat.Prime 1142324453 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (41, 1), (409729, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p409729 .nil)))) (by decide +kernel)
private theorem p2284648907 : Nat.Prime 2284648907 :=
  certified_prime (a:=2) (f:=[(2, 1), (1142324453, 1)]) (.cons p2 (.cons p1142324453 .nil)) (by decide +kernel)
private theorem row11948 : Covered 11948 11949 :=
  one (certified_pair (j:=11948) (d:=105) p2284648697 p2284648907 (by decide +kernel))
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p8655421 : Nat.Prime 8655421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (181, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p797 .nil))))) (by decide +kernel)
private theorem p190419263 : Nat.Prime 190419263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (8655421, 1)]) (.cons p2 (.cons p11 (.cons p8655421 .nil))) (by decide +kernel)
private theorem p2285031157 : Nat.Prime 2285031157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (190419263, 1)]) (.cons p2 (.cons p3 (.cons p190419263 .nil))) (by decide +kernel)
private theorem p6347309 : Nat.Prime 6347309 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (181, 1), (797, 1)]) (.cons p2 (.cons p11 (.cons p181 (.cons p797 .nil)))) (by decide +kernel)
private theorem p380838541 : Nat.Prime 380838541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (6347309, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6347309 .nil)))) (by decide +kernel)
private theorem p2285031247 : Nat.Prime 2285031247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (380838541, 1)]) (.cons p2 (.cons p3 (.cons p380838541 .nil))) (by decide +kernel)
private theorem row11949 : Covered 11949 11950 :=
  one (certified_pair (j:=11949) (d:=45) p2285031157 p2285031247 (by decide +kernel))
private theorem p8627 : Nat.Prime 8627 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (227, 1)]) (.cons p2 (.cons p19 (.cons p227 .nil))) (by decide +kernel)
private theorem p2285413079 : Nat.Prime 2285413079 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (23, 1), (443, 1), (8627, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p443 (.cons p8627 .nil))))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p7247 : Nat.Prime 7247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3623, 1)]) (.cons p2 (.cons p3623 .nil)) (by decide +kernel)
private theorem p9522559 : Nat.Prime 9522559 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (73, 1), (7247, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p7247 .nil)))) (by decide +kernel)
private theorem p95225591 : Nat.Prime 95225591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (9522559, 1)]) (.cons p2 (.cons p5 (.cons p9522559 .nil))) (by decide +kernel)
private theorem p571353547 : Nat.Prime 571353547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (95225591, 1)]) (.cons p2 (.cons p3 (.cons p95225591 .nil))) (by decide +kernel)
private theorem p2285414189 : Nat.Prime 2285414189 :=
  certified_prime (a:=2) (f:=[(2, 2), (571353547, 1)]) (.cons p2 (.cons p571353547 .nil)) (by decide +kernel)
private theorem row11950 : Covered 11950 11951 :=
  one (certified_pair (j:=11950) (d:=555) p2285413079 p2285414189 (by decide +kernel))
private theorem p134269 : Nat.Prime 134269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p167 .nil)))) (by decide +kernel)
private theorem p15038129 : Nat.Prime 15038129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (134269, 1)]) (.cons p2 (.cons p7 (.cons p134269 .nil))) (by decide +kernel)
private theorem p2285795609 : Nat.Prime 2285795609 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (15038129, 1)]) (.cons p2 (.cons p19 (.cons p15038129 .nil))) (by decide +kernel)
private theorem p99089 : Nat.Prime 99089 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (563, 1)]) (.cons p2 (.cons p11 (.cons p563 .nil))) (by decide +kernel)
private theorem p198179 : Nat.Prime 198179 :=
  certified_prime (a:=2) (f:=[(2, 1), (99089, 1)]) (.cons p2 (.cons p99089 .nil)) (by decide +kernel)
private theorem p2285796587 : Nat.Prime 2285796587 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (79, 1), (198179, 1)]) (.cons p2 (.cons p73 (.cons p79 (.cons p198179 .nil)))) (by decide +kernel)
private theorem row11951 : Covered 11951 11952 :=
  one (certified_pair (j:=11951) (d:=489) p2285795609 p2285796587 (by decide +kernel))
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p34327 : Nat.Prime 34327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p2286178201 : Nat.Prime 2286178201 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (37, 1), (34327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p34327 .nil))))) (by decide +kernel)
private theorem p598163 : Nat.Prime 598163 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (73, 1), (241, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p241 .nil)))) (by decide +kernel)
private theorem p2286178987 : Nat.Prime 2286178987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1), (598163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p598163 .nil))))) (by decide +kernel)
private theorem row11952 : Covered 11952 11953 :=
  one (certified_pair (j:=11952) (d:=393) p2286178201 p2286178987 (by decide +kernel))
private theorem p20047 : Nat.Prime 20047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p228656083 : Nat.Prime 228656083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1901, 1), (20047, 1)]) (.cons p2 (.cons p3 (.cons p1901 (.cons p20047 .nil)))) (by decide +kernel)
private theorem p2286560831 : Nat.Prime 2286560831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (228656083, 1)]) (.cons p2 (.cons p5 (.cons p228656083 .nil))) (by decide +kernel)
private theorem p5954587 : Nat.Prime 5954587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (83, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p1087 .nil))))) (by decide +kernel)
private theorem p571640353 : Nat.Prime 571640353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (5954587, 1)]) (.cons p2 (.cons p3 (.cons p5954587 .nil))) (by decide +kernel)
private theorem p2286561413 : Nat.Prime 2286561413 :=
  certified_prime (a:=2) (f:=[(2, 2), (571640353, 1)]) (.cons p2 (.cons p571640353 .nil)) (by decide +kernel)
private theorem row11953 : Covered 11953 11954 :=
  one (certified_pair (j:=11953) (d:=291) p2286560831 p2286561413 (by decide +kernel))
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p2286943517 : Nat.Prime 2286943517 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (659, 1), (6067, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p659 (.cons p6067 .nil))))) (by decide +kernel)
private theorem p103951993 : Nat.Prime 103951993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (79, 1), (109, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p109 (.cons p503 .nil))))) (by decide +kernel)
private theorem p2286943847 : Nat.Prime 2286943847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (103951993, 1)]) (.cons p2 (.cons p11 (.cons p103951993 .nil))) (by decide +kernel)
private theorem row11954 : Covered 11954 11955 :=
  one (certified_pair (j:=11954) (d:=165) p2286943517 p2286943847 (by decide +kernel))
private theorem p76244209 : Nat.Prime 76244209 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (797, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p797 (.cons p1993 .nil)))) (by decide +kernel)
private theorem p2287326271 : Nat.Prime 2287326271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (76244209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p76244209 .nil)))) (by decide +kernel)
private theorem p2287326277 : Nat.Prime 2287326277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (2657, 2)]) (.cons p2 (.cons p3 (.cons p2657 .nil))) (by decide +kernel)
private theorem row11955 : Covered 11955 11956 :=
  one (certified_pair (j:=11955) (d:=3) p2287326271 p2287326277 (by decide +kernel))
private theorem p428731 : Nat.Prime 428731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p461 .nil))))) (by decide +kernel)
private theorem p19721627 : Nat.Prime 19721627 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (428731, 1)]) (.cons p2 (.cons p23 (.cons p428731 .nil))) (by decide +kernel)
private theorem p2287708733 : Nat.Prime 2287708733 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (19721627, 1)]) (.cons p2 (.cons p29 (.cons p19721627 .nil))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p929963 : Nat.Prime 929963 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (41, 1), (1031, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p27898891 : Nat.Prime 27898891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (929963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p929963 .nil)))) (by decide +kernel)
private theorem p2287709063 : Nat.Prime 2287709063 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (27898891, 1)]) (.cons p2 (.cons p41 (.cons p27898891 .nil))) (by decide +kernel)
private theorem row11956 : Covered 11956 11957 :=
  one (certified_pair (j:=11956) (d:=165) p2287708733 p2287709063 (by decide +kernel))
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p11699 : Nat.Prime 11699 :=
  certified_prime (a:=2) (f:=[(2, 1), (5849, 1)]) (.cons p2 (.cons p5849 .nil)) (by decide +kernel)
private theorem p2971547 : Nat.Prime 2971547 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (11699, 1)]) (.cons p2 (.cons p127 (.cons p11699 .nil))) (by decide +kernel)
private theorem p2288091191 : Nat.Prime 2288091191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (2971547, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p2971547 .nil))))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p52002089 : Nat.Prime 52002089 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (97, 1), (3527, 1)]) (.cons p2 (.cons p19 (.cons p97 (.cons p3527 .nil)))) (by decide +kernel)
private theorem p2288091917 : Nat.Prime 2288091917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (52002089, 1)]) (.cons p2 (.cons p11 (.cons p52002089 .nil))) (by decide +kernel)
private theorem row11957 : Covered 11957 11958 :=
  one (certified_pair (j:=11957) (d:=363) p2288091191 p2288091917 (by decide +kernel))
private theorem p2444951 : Nat.Prime 2444951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1), (457, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p457 .nil)))) (by decide +kernel)
private theorem p2288474137 : Nat.Prime 2288474137 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (13, 1), (2444951, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2444951 .nil)))) (by decide +kernel)
private theorem p101063 : Nat.Prime 101063 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 3), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p606379 : Nat.Prime 606379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (101063, 1)]) (.cons p2 (.cons p3 (.cons p101063 .nil))) (by decide +kernel)
private theorem p2288474347 : Nat.Prime 2288474347 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (17, 1), (37, 1), (606379, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p606379 .nil))))) (by decide +kernel)
private theorem row11958 : Covered 11958 11959 :=
  one (certified_pair (j:=11958) (d:=105) p2288474137 p2288474347 (by decide +kernel))
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2288856737 : Nat.Prime 2288856737 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (971, 1), (3877, 1)]) (.cons p2 (.cons p19 (.cons p971 (.cons p3877 .nil)))) (by decide +kernel)
private theorem p874277 : Nat.Prime 874277 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p2288857187 : Nat.Prime 2288857187 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (874277, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p874277 .nil))))) (by decide +kernel)
private theorem row11959 : Covered 11959 11960 :=
  one (certified_pair (j:=11959) (d:=225) p2288856737 p2288857187 (by decide +kernel))
private theorem p72307 : Nat.Prime 72307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p2289239621 : Nat.Prime 2289239621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1583, 1), (72307, 1)]) (.cons p2 (.cons p5 (.cons p1583 (.cons p72307 .nil)))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p20439641 : Nat.Prime 20439641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (23, 1), (1709, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p1709 .nil))))) (by decide +kernel)
private theorem p163517129 : Nat.Prime 163517129 :=
  certified_prime (a:=3) (f:=[(2, 3), (20439641, 1)]) (.cons p2 (.cons p20439641 .nil)) (by decide +kernel)
private theorem p2289239807 : Nat.Prime 2289239807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (163517129, 1)]) (.cons p2 (.cons p7 (.cons p163517129 .nil))) (by decide +kernel)
private theorem row11960 : Covered 11960 11961 :=
  one (certified_pair (j:=11960) (d:=93) p2289239621 p2289239807 (by decide +kernel))
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p36319 : Nat.Prime 36319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (6053, 1)]) (.cons p2 (.cons p3 (.cons p6053 .nil))) (by decide +kernel)
private theorem p2289622399 : Nat.Prime 2289622399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (79, 1), (36319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p79 (.cons p36319 .nil)))))) (by decide +kernel)
private theorem p440651 : Nat.Prime 440651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (1259, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p2289622597 : Nat.Prime 2289622597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (433, 1), (440651, 1)]) (.cons p2 (.cons p3 (.cons p433 (.cons p440651 .nil)))) (by decide +kernel)
private theorem row11961 : Covered 11961 11962 :=
  one (certified_pair (j:=11961) (d:=99) p2289622399 p2289622597 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p2395403 : Nat.Prime 2395403 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (1499, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p1499 .nil)))) (by decide +kernel)
private theorem p2290005269 : Nat.Prime 2290005269 :=
  certified_prime (a:=2) (f:=[(2, 2), (239, 1), (2395403, 1)]) (.cons p2 (.cons p239 (.cons p2395403 .nil))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p475697 : Nat.Prime 475697 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (2287, 1)]) (.cons p2 (.cons p13 (.cons p2287 .nil))) (by decide +kernel)
private theorem p2290005359 : Nat.Prime 2290005359 :=
  certified_prime (a:=11) (f:=[(2, 1), (29, 1), (83, 1), (475697, 1)]) (.cons p2 (.cons p29 (.cons p83 (.cons p475697 .nil)))) (by decide +kernel)
private theorem row11962 : Covered 11962 11963 :=
  one (certified_pair (j:=11962) (d:=45) p2290005269 p2290005359 (by decide +kernel))
private theorem p2290388141 : Nat.Prime 2290388141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (433, 1), (3623, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p433 (.cons p3623 .nil))))) (by decide +kernel)
private theorem p114519409 : Nat.Prime 114519409 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (997, 1), (2393, 1)]) (.cons p2 (.cons p3 (.cons p997 (.cons p2393 .nil)))) (by decide +kernel)
private theorem p1145194091 : Nat.Prime 1145194091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (114519409, 1)]) (.cons p2 (.cons p5 (.cons p114519409 .nil))) (by decide +kernel)
private theorem p2290388183 : Nat.Prime 2290388183 :=
  certified_prime (a:=5) (f:=[(2, 1), (1145194091, 1)]) (.cons p2 (.cons p1145194091 .nil)) (by decide +kernel)
private theorem row11963 : Covered 11963 11964 :=
  one (certified_pair (j:=11963) (d:=21) p2290388141 p2290388183 (by decide +kernel))
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p127265057 : Nat.Prime 127265057 :=
  certified_prime (a:=3) (f:=[(2, 5), (997, 1), (3989, 1)]) (.cons p2 (.cons p997 (.cons p3989 .nil))) (by decide +kernel)
private theorem p2290771027 : Nat.Prime 2290771027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (127265057, 1)]) (.cons p2 (.cons p3 (.cons p127265057 .nil))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5281 : Nat.Prime 5281 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2290771057 : Nat.Prime 2290771057 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (1291, 1), (5281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1291 (.cons p5281 .nil))))) (by decide +kernel)
private theorem row11964 : Covered 11964 11965 :=
  one (certified_pair (j:=11964) (d:=15) p2290771027 p2290771057 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p56087 : Nat.Prime 56087 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (967, 1)]) (.cons p2 (.cons p29 (.cons p967 .nil))) (by decide +kernel)
private theorem p2291153951 : Nat.Prime 2291153951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (19, 1), (43, 1), (56087, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p56087 .nil))))) (by decide +kernel)
private theorem p2291153957 : Nat.Prime 2291153957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 2), (263, 2)]) (.cons p2 (.cons p7 (.cons p13 (.cons p263 .nil)))) (by decide +kernel)
private theorem row11965 : Covered 11965 11966 :=
  one (certified_pair (j:=11965) (d:=3) p2291153951 p2291153957 (by decide +kernel))
private theorem p682411 : Nat.Prime 682411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p2291536139 : Nat.Prime 2291536139 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (73, 1), (682411, 1)]) (.cons p2 (.cons p23 (.cons p73 (.cons p682411 .nil)))) (by decide +kernel)
private theorem p74131 : Nat.Prime 74131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p353 .nil))))) (by decide +kernel)
private theorem p12454009 : Nat.Prime 12454009 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (7, 1), (74131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p74131 .nil)))) (by decide +kernel)
private theorem p2291537657 : Nat.Prime 2291537657 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (12454009, 1)]) (.cons p2 (.cons p23 (.cons p12454009 .nil))) (by decide +kernel)
private theorem row11966 : Covered 11966 11967 :=
  one (certified_pair (j:=11966) (d:=759) p2291536139 p2291537657 (by decide +kernel))
private theorem p21991 : Nat.Prime 21991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p733 .nil)))) (by decide +kernel)
private theorem p131947 : Nat.Prime 131947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (21991, 1)]) (.cons p2 (.cons p3 (.cons p21991 .nil))) (by decide +kernel)
private theorem p2291919391 : Nat.Prime 2291919391 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (193, 1), (131947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p131947 .nil))))) (by decide +kernel)
private theorem p9689 : Nat.Prime 9689 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p77513 : Nat.Prime 77513 :=
  certified_prime (a:=3) (f:=[(2, 3), (9689, 1)]) (.cons p2 (.cons p9689 .nil)) (by decide +kernel)
private theorem p155027 : Nat.Prime 155027 :=
  certified_prime (a:=2) (f:=[(2, 1), (77513, 1)]) (.cons p2 (.cons p77513 .nil)) (by decide +kernel)
private theorem p2170379 : Nat.Prime 2170379 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (155027, 1)]) (.cons p2 (.cons p7 (.cons p155027 .nil))) (by decide +kernel)
private theorem p17363033 : Nat.Prime 17363033 :=
  certified_prime (a:=3) (f:=[(2, 3), (2170379, 1)]) (.cons p2 (.cons p2170379 .nil)) (by decide +kernel)
private theorem p2291920357 : Nat.Prime 2291920357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (17363033, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17363033 .nil)))) (by decide +kernel)
private theorem row11967 : Covered 11967 11968 :=
  one (certified_pair (j:=11967) (d:=483) p2291919391 p2291920357 (by decide +kernel))
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p2292302813 : Nat.Prime 2292302813 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (3119, 1), (5927, 1)]) (.cons p2 (.cons p31 (.cons p3119 (.cons p5927 .nil)))) (by decide +kernel)
private theorem p6421 : Nat.Prime 6421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p385261 : Nat.Prime 385261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (6421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6421 .nil)))) (by decide +kernel)
private theorem p2292302951 : Nat.Prime 2292302951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7, 1), (17, 1), (385261, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p385261 .nil))))) (by decide +kernel)
private theorem row11968 : Covered 11968 11969 :=
  one (certified_pair (j:=11968) (d:=69) p2292302813 p2292302951 (by decide +kernel))
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p15263 : Nat.Prime 15263 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (587, 1)]) (.cons p2 (.cons p13 (.cons p587 .nil))) (by decide +kernel)
private theorem p2292685757 : Nat.Prime 2292685757 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (47, 2), (15263, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p15263 .nil)))) (by decide +kernel)
private theorem p831889 : Nat.Prime 831889 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (53, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1146343043 : Nat.Prime 1146343043 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (53, 1), (831889, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p831889 .nil)))) (by decide +kernel)
private theorem p2292686087 : Nat.Prime 2292686087 :=
  certified_prime (a:=5) (f:=[(2, 1), (1146343043, 1)]) (.cons p2 (.cons p1146343043 .nil)) (by decide +kernel)
private theorem row11969 : Covered 11969 11970 :=
  one (certified_pair (j:=11969) (d:=165) p2292685757 p2292686087 (by decide +kernel))
private theorem p83903 : Nat.Prime 83903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (461, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p461 .nil)))) (by decide +kernel)
private theorem p2293068991 : Nat.Prime 2293068991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (911, 1), (83903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p911 (.cons p83903 .nil))))) (by decide +kernel)
private theorem p2293068997 : Nat.Prime 2293068997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (23, 2), (347, 2)]) (.cons p2 (.cons p3 (.cons p23 (.cons p347 .nil)))) (by decide +kernel)
private theorem row11970 : Covered 11970 11971 :=
  one (certified_pair (j:=11970) (d:=3) p2293068991 p2293068997 (by decide +kernel))
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p2293451843 : Nat.Prime 2293451843 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (113, 1), (863, 1), (1069, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p863 (.cons p1069 .nil))))) (by decide +kernel)
private theorem p497711 : Nat.Prime 497711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (71, 1), (701, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p701 .nil)))) (by decide +kernel)
private theorem p35835193 : Nat.Prime 35835193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (497711, 1)]) (.cons p2 (.cons p3 (.cons p497711 .nil))) (by decide +kernel)
private theorem p2293452353 : Nat.Prime 2293452353 :=
  certified_prime (a:=3) (f:=[(2, 6), (35835193, 1)]) (.cons p2 (.cons p35835193 .nil)) (by decide +kernel)
private theorem row11971 : Covered 11971 11972 :=
  one (certified_pair (j:=11971) (d:=255) p2293451843 p2293452353 (by decide +kernel))
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p138433 : Nat.Prime 138433 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p2293834811 : Nat.Prime 2293834811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1657, 1), (138433, 1)]) (.cons p2 (.cons p5 (.cons p1657 (.cons p138433 .nil)))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p40961351 : Nat.Prime 40961351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (409, 1), (2003, 1)]) (.cons p2 (.cons p5 (.cons p409 (.cons p2003 .nil)))) (by decide +kernel)
private theorem p2293835657 : Nat.Prime 2293835657 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (40961351, 1)]) (.cons p2 (.cons p7 (.cons p40961351 .nil))) (by decide +kernel)
private theorem row11972 : Covered 11972 11973 :=
  one (certified_pair (j:=11972) (d:=423) p2293834811 p2293835657 (by decide +kernel))
private theorem p2294217931 : Nat.Prime 2294217931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (37, 1), (61, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p37 (.cons p61 (.cons p1093 .nil))))))) (by decide +kernel)
private theorem p2896741 : Nat.Prime 2896741 :=
  certified_prime (a:=24) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (11, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p2294218873 : Nat.Prime 2294218873 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (11, 1), (2896741, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2896741 .nil)))) (by decide +kernel)
private theorem row11973 : Covered 11973 11974 :=
  one (certified_pair (j:=11973) (d:=471) p2294217931 p2294218873 (by decide +kernel))
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p53773 : Nat.Prime 53773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4481, 1)]) (.cons p2 (.cons p3 (.cons p4481 .nil))) (by decide +kernel)
private theorem p286825183 : Nat.Prime 286825183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (127, 1), (53773, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p53773 .nil))))) (by decide +kernel)
private theorem p1147300733 : Nat.Prime 1147300733 :=
  certified_prime (a:=2) (f:=[(2, 2), (286825183, 1)]) (.cons p2 (.cons p286825183 .nil)) (by decide +kernel)
private theorem p2294601467 : Nat.Prime 2294601467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1147300733, 1)]) (.cons p2 (.cons p1147300733 .nil)) (by decide +kernel)
private theorem p10303 : Nat.Prime 10303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p2294601737 : Nat.Prime 2294601737 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (41, 1), (97, 1), (10303, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p97 (.cons p10303 .nil))))) (by decide +kernel)
private theorem row11974 : Covered 11974 11975 :=
  one (certified_pair (j:=11974) (d:=135) p2294601467 p2294601737 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p7639 : Nat.Prime 7639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2294984771 : Nat.Prime 2294984771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (2311, 1), (7639, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2311 (.cons p7639 .nil))))) (by decide +kernel)
private theorem p389773 : Nat.Prime 389773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p1559093 : Nat.Prime 1559093 :=
  certified_prime (a:=2) (f:=[(2, 2), (389773, 1)]) (.cons p2 (.cons p389773 .nil)) (by decide +kernel)
private theorem p2294984897 : Nat.Prime 2294984897 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (1559093, 1)]) (.cons p2 (.cons p23 (.cons p1559093 .nil))) (by decide +kernel)
private theorem row11975 : Covered 11975 11976 :=
  one (certified_pair (j:=11975) (d:=63) p2294984771 p2294984897 (by decide +kernel))
private theorem p771293 : Nat.Prime 771293 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (4703, 1)]) (.cons p2 (.cons p41 (.cons p4703 .nil))) (by decide +kernel)
private theorem p2295367969 : Nat.Prime 2295367969 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (31, 1), (771293, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p771293 .nil)))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p14159 : Nat.Prime 14159 :=
  certified_prime (a:=13) (f:=[(2, 1), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p28319 : Nat.Prime 28319 :=
  certified_prime (a:=7) (f:=[(2, 1), (14159, 1)]) (.cons p2 (.cons p14159 .nil)) (by decide +kernel)
private theorem p2295368227 : Nat.Prime 2295368227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (19, 1), (79, 1), (28319, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 (.cons p28319 .nil))))) (by decide +kernel)
private theorem row11976 : Covered 11976 11977 :=
  one (certified_pair (j:=11976) (d:=129) p2295367969 p2295368227 (by decide +kernel))
private theorem p2295751151 : Nat.Prime 2295751151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7, 1), (11, 2), (151, 1), (359, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p151 (.cons p359 .nil)))))) (by decide +kernel)
private theorem p3416297 : Nat.Prime 3416297 :=
  certified_prime (a:=5) (f:=[(2, 3), (13, 1), (107, 1), (307, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p307 .nil)))) (by decide +kernel)
private theorem p47828159 : Nat.Prime 47828159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (3416297, 1)]) (.cons p2 (.cons p7 (.cons p3416297 .nil))) (by decide +kernel)
private theorem p573937909 : Nat.Prime 573937909 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (47828159, 1)]) (.cons p2 (.cons p3 (.cons p47828159 .nil))) (by decide +kernel)
private theorem p2295751637 : Nat.Prime 2295751637 :=
  certified_prime (a:=2) (f:=[(2, 2), (573937909, 1)]) (.cons p2 (.cons p573937909 .nil)) (by decide +kernel)
private theorem row11977 : Covered 11977 11978 :=
  one (certified_pair (j:=11977) (d:=243) p2295751151 p2295751637 (by decide +kernel))
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p33577 : Nat.Prime 33577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1399, 1)]) (.cons p2 (.cons p3 (.cons p1399 .nil))) (by decide +kernel)
private theorem p537233 : Nat.Prime 537233 :=
  certified_prime (a:=3) (f:=[(2, 4), (33577, 1)]) (.cons p2 (.cons p33577 .nil)) (by decide +kernel)
private theorem p2296133843 : Nat.Prime 2296133843 :=
  certified_prime (a:=2) (f:=[(2, 1), (2137, 1), (537233, 1)]) (.cons p2 (.cons p2137 (.cons p537233 .nil))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p30697 : Nat.Prime 30697 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p1279 .nil))) (by decide +kernel)
private theorem p2296135601 : Nat.Prime 2296135601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (11, 1), (17, 1), (30697, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p30697 .nil))))) (by decide +kernel)
private theorem row11978 : Covered 11978 11979 :=
  one (certified_pair (j:=11978) (d:=879) p2296133843 p2296135601 (by decide +kernel))
private theorem p231131 : Nat.Prime 231131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p797 .nil)))) (by decide +kernel)
private theorem p8320717 : Nat.Prime 8320717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (231131, 1)]) (.cons p2 (.cons p3 (.cons p231131 .nil))) (by decide +kernel)
private theorem p2296517893 : Nat.Prime 2296517893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (8320717, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p8320717 .nil)))) (by decide +kernel)
private theorem p264881 : Nat.Prime 264881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p2296518271 : Nat.Prime 2296518271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 2), (264881, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p264881 .nil))))) (by decide +kernel)
private theorem row11979 : Covered 11979 11980 :=
  one (certified_pair (j:=11979) (d:=189) p2296517893 p2296518271 (by decide +kernel))
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p20983 : Nat.Prime 20983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p269 .nil)))) (by decide +kernel)
private theorem p125899 : Nat.Prime 125899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20983, 1)]) (.cons p2 (.cons p3 (.cons p20983 .nil))) (by decide +kernel)
private theorem p2296901357 : Nat.Prime 2296901357 :=
  certified_prime (a:=2) (f:=[(2, 2), (4561, 1), (125899, 1)]) (.cons p2 (.cons p4561 (.cons p125899 .nil))) (by decide +kernel)
private theorem p2296901591 : Nat.Prime 2296901591 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (41, 2), (107, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p107 (.cons p1277 .nil))))) (by decide +kernel)
private theorem row11980 : Covered 11980 11981 :=
  one (certified_pair (j:=11980) (d:=117) p2296901357 p2296901591 (by decide +kernel))
private theorem p62119 : Nat.Prime 62119 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p2297284859 : Nat.Prime 2297284859 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (41, 2), (62119, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p62119 .nil)))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p72497 : Nat.Prime 72497 :=
  certified_prime (a:=5) (f:=[(2, 4), (23, 1), (197, 1)]) (.cons p2 (.cons p23 (.cons p197 .nil))) (by decide +kernel)
private theorem p2297284937 : Nat.Prime 2297284937 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (233, 1), (72497, 1)]) (.cons p2 (.cons p17 (.cons p233 (.cons p72497 .nil)))) (by decide +kernel)
private theorem row11981 : Covered 11981 11982 :=
  one (certified_pair (j:=11981) (d:=39) p2297284859 p2297284937 (by decide +kernel))
private theorem p9013 : Nat.Prime 9013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p2036939 : Nat.Prime 2036939 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (9013, 1)]) (.cons p2 (.cons p113 (.cons p9013 .nil))) (by decide +kernel)
private theorem p4073879 : Nat.Prime 4073879 :=
  certified_prime (a:=23) (f:=[(2, 1), (2036939, 1)]) (.cons p2 (.cons p2036939 .nil)) (by decide +kernel)
private theorem p8147759 : Nat.Prime 8147759 :=
  certified_prime (a:=7) (f:=[(2, 1), (4073879, 1)]) (.cons p2 (.cons p4073879 .nil)) (by decide +kernel)
private theorem p2297668039 : Nat.Prime 2297668039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (8147759, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p8147759 .nil)))) (by decide +kernel)
private theorem p312353 : Nat.Prime 312353 :=
  certified_prime (a:=3) (f:=[(2, 5), (43, 1), (227, 1)]) (.cons p2 (.cons p43 (.cons p227 .nil))) (by decide +kernel)
private theorem p2297668669 : Nat.Prime 2297668669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (613, 1), (312353, 1)]) (.cons p2 (.cons p3 (.cons p613 (.cons p312353 .nil)))) (by decide +kernel)
private theorem row11982 : Covered 11982 11983 :=
  one (certified_pair (j:=11982) (d:=315) p2297668039 p2297668669 (by decide +kernel))
private theorem p587737 : Nat.Prime 587737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p2298051671 : Nat.Prime 2298051671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (587737, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p587737 .nil))))) (by decide +kernel)
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p574513003 : Nat.Prime 574513003 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (1871, 1), (2437, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1871 (.cons p2437 .nil))))) (by decide +kernel)
private theorem p2298052013 : Nat.Prime 2298052013 :=
  certified_prime (a:=2) (f:=[(2, 2), (574513003, 1)]) (.cons p2 (.cons p574513003 .nil)) (by decide +kernel)
private theorem row11983 : Covered 11983 11984 :=
  one (certified_pair (j:=11983) (d:=171) p2298051671 p2298052013 (by decide +kernel))
private theorem p25169 : Nat.Prime 25169 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 2), (13, 1)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p1510141 : Nat.Prime 1510141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (25169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p25169 .nil)))) (by decide +kernel)
private theorem p2298434603 : Nat.Prime 2298434603 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1), (1510141, 1)]) (.cons p2 (.cons p761 (.cons p1510141 .nil))) (by decide +kernel)
private theorem p8263 : Nat.Prime 8263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p57460903 : Nat.Prime 57460903 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (61, 1), (8263, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 (.cons p8263 .nil))))) (by decide +kernel)
private theorem p2298436121 : Nat.Prime 2298436121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (57460903, 1)]) (.cons p2 (.cons p5 (.cons p57460903 .nil))) (by decide +kernel)
private theorem row11984 : Covered 11984 11985 :=
  one (certified_pair (j:=11984) (d:=759) p2298434603 p2298436121 (by decide +kernel))
private theorem p997751 : Nat.Prime 997751 :=
  certified_prime (a:=38) (f:=[(2, 1), (5, 3), (13, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p307 .nil)))) (by decide +kernel)
private theorem p31928033 : Nat.Prime 31928033 :=
  certified_prime (a:=3) (f:=[(2, 5), (997751, 1)]) (.cons p2 (.cons p997751 .nil)) (by decide +kernel)
private theorem p2298818377 : Nat.Prime 2298818377 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (31928033, 1)]) (.cons p2 (.cons p3 (.cons p31928033 .nil))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p15325463 : Nat.Prime 15325463 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1), (5281, 1)]) (.cons p2 (.cons p1451 (.cons p5281 .nil))) (by decide +kernel)
private theorem p2298819451 : Nat.Prime 2298819451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (15325463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15325463 .nil)))) (by decide +kernel)
private theorem row11985 : Covered 11985 11986 :=
  one (certified_pair (j:=11985) (d:=537) p2298818377 p2298819451 (by decide +kernel))
private theorem p107119 : Nat.Prime 107119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p541 .nil)))) (by decide +kernel)
private theorem p1149601109 : Nat.Prime 1149601109 :=
  certified_prime (a:=2) (f:=[(2, 2), (2683, 1), (107119, 1)]) (.cons p2 (.cons p2683 (.cons p107119 .nil))) (by decide +kernel)
private theorem p2299202219 : Nat.Prime 2299202219 :=
  certified_prime (a:=2) (f:=[(2, 1), (1149601109, 1)]) (.cons p2 (.cons p1149601109 .nil)) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p10939 : Nat.Prime 10939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p1823 .nil))) (by decide +kernel)
private theorem p2299202777 : Nat.Prime 2299202777 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (43, 1), (47, 1), (10939, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p47 (.cons p10939 .nil))))) (by decide +kernel)
private theorem row11986 : Covered 11986 11987 :=
  one (certified_pair (j:=11986) (d:=279) p2299202219 p2299202777 (by decide +kernel))
private theorem p13933 : Nat.Prime 13933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p2299585919 : Nat.Prime 2299585919 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11789, 1), (13933, 1)]) (.cons p2 (.cons p7 (.cons p11789 (.cons p13933 .nil)))) (by decide +kernel)
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p72469 : Nat.Prime 72469 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2299586309 : Nat.Prime 2299586309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7933, 1), (72469, 1)]) (.cons p2 (.cons p7933 (.cons p72469 .nil))) (by decide +kernel)
private theorem row11987 : Covered 11987 11988 :=
  one (certified_pair (j:=11987) (d:=195) p2299585919 p2299586309 (by decide +kernel))
private theorem p2299969603 : Nat.Prime 2299969603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (1303, 1), (14009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1303 (.cons p14009 .nil))))) (by decide +kernel)
private theorem p1197901 : Nat.Prime 1197901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 3)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2299969921 : Nat.Prime 2299969921 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (1197901, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1197901 .nil)))) (by decide +kernel)
private theorem row11988 : Covered 11988 11989 :=
  one (certified_pair (j:=11988) (d:=159) p2299969603 p2299969921 (by decide +kernel))
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p13313 : Nat.Prime 13313 :=
  certified_prime (a:=3) (f:=[(2, 10), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p2300353271 : Nat.Prime 2300353271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (37, 1), (467, 1), (13313, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p467 (.cons p13313 .nil))))) (by decide +kernel)
private theorem p27077 : Nat.Prime 27077 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (967, 1)]) (.cons p2 (.cons p7 (.cons p967 .nil))) (by decide +kernel)
private theorem p2300353613 : Nat.Prime 2300353613 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (317, 1), (27077, 1)]) (.cons p2 (.cons p67 (.cons p317 (.cons p27077 .nil)))) (by decide +kernel)
private theorem row11989 : Covered 11989 11990 :=
  one (certified_pair (j:=11989) (d:=171) p2300353271 p2300353613 (by decide +kernel))
private theorem p3496561 : Nat.Prime 3496561 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p857 .nil))))) (by decide +kernel)
private theorem p2300737139 : Nat.Prime 2300737139 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (47, 1), (3496561, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p3496561 .nil)))) (by decide +kernel)
private theorem p4638583 : Nat.Prime 4638583 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (13, 1), (43, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p461 .nil))))) (by decide +kernel)
private theorem p2300737169 : Nat.Prime 2300737169 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (4638583, 1)]) (.cons p2 (.cons p31 (.cons p4638583 .nil))) (by decide +kernel)
private theorem row11990 : Covered 11990 11991 :=
  one (certified_pair (j:=11990) (d:=15) p2300737139 p2300737169 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p517571 : Nat.Prime 517571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (709, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p709 .nil)))) (by decide +kernel)
private theorem p2301120667 : Nat.Prime 2301120667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (19, 1), (517571, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p517571 .nil))))) (by decide +kernel)
private theorem p16063 : Nat.Prime 16063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2677, 1)]) (.cons p2 (.cons p3 (.cons p2677 .nil))) (by decide +kernel)
private theorem p2301121129 : Nat.Prime 2301121129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (47, 1), (127, 1), (16063, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p127 (.cons p16063 .nil))))) (by decide +kernel)
private theorem row11991 : Covered 11991 11992 :=
  one (certified_pair (j:=11991) (d:=231) p2301120667 p2301121129 (by decide +kernel))
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p32117 : Nat.Prime 32117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p2301504221 : Nat.Prime 2301504221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3583, 1), (32117, 1)]) (.cons p2 (.cons p5 (.cons p3583 (.cons p32117 .nil)))) (by decide +kernel)
private theorem p67891 : Nat.Prime 67891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p73 .nil))))) (by decide +kernel)
private theorem p10183651 : Nat.Prime 10183651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (67891, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67891 .nil)))) (by decide +kernel)
private theorem p2301505127 : Nat.Prime 2301505127 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (10183651, 1)]) (.cons p2 (.cons p113 (.cons p10183651 .nil))) (by decide +kernel)
private theorem row11992 : Covered 11992 11993 :=
  one (certified_pair (j:=11992) (d:=453) p2301504221 p2301505127 (by decide +kernel))
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p23488649 : Nat.Prime 23488649 :=
  certified_prime (a:=3) (f:=[(2, 3), (1229, 1), (2389, 1)]) (.cons p2 (.cons p1229 (.cons p2389 .nil))) (by decide +kernel)
private theorem p2301887603 : Nat.Prime 2301887603 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (23488649, 1)]) (.cons p2 (.cons p7 (.cons p23488649 .nil))) (by decide +kernel)
private theorem p18211 : Nat.Prime 18211 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p607 .nil)))) (by decide +kernel)
private theorem p182111 : Nat.Prime 182111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (18211, 1)]) (.cons p2 (.cons p5 (.cons p18211 .nil))) (by decide +kernel)
private theorem p364223 : Nat.Prime 364223 :=
  certified_prime (a:=5) (f:=[(2, 1), (182111, 1)]) (.cons p2 (.cons p182111 .nil)) (by decide +kernel)
private theorem p2301889361 : Nat.Prime 2301889361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (79, 1), (364223, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p364223 .nil)))) (by decide +kernel)
private theorem row11993 : Covered 11993 11994 :=
  one (certified_pair (j:=11993) (d:=879) p2301887603 p2301889361 (by decide +kernel))
private theorem p28289 : Nat.Prime 28289 :=
  certified_prime (a:=6) (f:=[(2, 7), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p2302271977 : Nat.Prime 2302271977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3391, 1), (28289, 1)]) (.cons p2 (.cons p3 (.cons p3391 (.cons p28289 .nil)))) (by decide +kernel)
private theorem p137089 : Nat.Prime 137089 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2302272667 : Nat.Prime 2302272667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (311, 1), (137089, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p137089 .nil)))) (by decide +kernel)
private theorem row11994 : Covered 11994 11995 :=
  one (certified_pair (j:=11994) (d:=345) p2302271977 p2302272667 (by decide +kernel))
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p1151327993 : Nat.Prime 1151327993 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (2543, 1), (3329, 1)]) (.cons p2 (.cons p17 (.cons p2543 (.cons p3329 .nil)))) (by decide +kernel)
private theorem p2302655987 : Nat.Prime 2302655987 :=
  certified_prime (a:=2) (f:=[(2, 1), (1151327993, 1)]) (.cons p2 (.cons p1151327993 .nil)) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2302656401 : Nat.Prime 2302656401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (11, 1), (419, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p419 (.cons p1249 .nil))))) (by decide +kernel)
private theorem row11995 : Covered 11995 11996 :=
  one (certified_pair (j:=11995) (d:=207) p2302655987 p2302656401 (by decide +kernel))
private theorem p1975163 : Nat.Prime 1975163 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (43, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p43 (.cons p193 .nil))))) (by decide +kernel)
private theorem p2303040059 : Nat.Prime 2303040059 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (53, 1), (1975163, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p1975163 .nil)))) (by decide +kernel)
private theorem p17683 : Nat.Prime 17683 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p421 .nil)))) (by decide +kernel)
private theorem p389027 : Nat.Prime 389027 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17683, 1)]) (.cons p2 (.cons p11 (.cons p17683 .nil))) (by decide +kernel)
private theorem p7780541 : Nat.Prime 7780541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (389027, 1)]) (.cons p2 (.cons p5 (.cons p389027 .nil))) (by decide +kernel)
private theorem p2303040137 : Nat.Prime 2303040137 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (7780541, 1)]) (.cons p2 (.cons p37 (.cons p7780541 .nil))) (by decide +kernel)
private theorem row11996 : Covered 11996 11997 :=
  one (certified_pair (j:=11996) (d:=39) p2303040059 p2303040137 (by decide +kernel))
private theorem p367021 : Nat.Prime 367021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2039 .nil)))) (by decide +kernel)
private theorem p2303423797 : Nat.Prime 2303423797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1), (367021, 1)]) (.cons p2 (.cons p3 (.cons p523 (.cons p367021 .nil)))) (by decide +kernel)
private theorem p32939 : Nat.Prime 32939 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (383, 1)]) (.cons p2 (.cons p43 (.cons p383 .nil))) (by decide +kernel)
private theorem p2303424271 : Nat.Prime 2303424271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (37, 1), (32939, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p32939 .nil)))))) (by decide +kernel)
private theorem row11997 : Covered 11997 11998 :=
  one (certified_pair (j:=11997) (d:=237) p2303423797 p2303424271 (by decide +kernel))
private theorem p6203 : Nat.Prime 6203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p2303806607 : Nat.Prime 2303806607 :=
  certified_prime (a:=5) (f:=[(2, 1), (233, 1), (797, 1), (6203, 1)]) (.cons p2 (.cons p233 (.cons p797 (.cons p6203 .nil)))) (by decide +kernel)
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p87811 : Nat.Prime 87811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2927, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2927 .nil)))) (by decide +kernel)
private theorem p2303809397 : Nat.Prime 2303809397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (937, 1), (87811, 1)]) (.cons p2 (.cons p7 (.cons p937 (.cons p87811 .nil)))) (by decide +kernel)
private theorem row11998 : Covered 11998 11999 :=
  one (certified_pair (j:=11998) (d:=1395) p2303806607 p2303809397 (by decide +kernel))
private theorem p207847 : Nat.Prime 207847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p2304191843 : Nat.Prime 2304191843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (241, 1), (207847, 1)]) (.cons p2 (.cons p23 (.cons p241 (.cons p207847 .nil)))) (by decide +kernel)
private theorem p14401201 : Nat.Prime 14401201 :=
  certified_prime (a:=28) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1091 .nil))))) (by decide +kernel)
private theorem p2304192161 : Nat.Prime 2304192161 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (14401201, 1)]) (.cons p2 (.cons p5 (.cons p14401201 .nil))) (by decide +kernel)
private theorem row11999 : Covered 11999 12000 :=
  one (certified_pair (j:=11999) (d:=159) p2304191843 p2304192161 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p7112887 : Nat.Prime 7112887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (47, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p2293 .nil))))) (by decide +kernel)
private theorem p2304575389 : Nat.Prime 2304575389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7112887, 1)]) (.cons p2 (.cons p3 (.cons p7112887 .nil))) (by decide +kernel)
private theorem p4093 : Nat.Prime 4093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p49117 : Nat.Prime 49117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4093, 1)]) (.cons p2 (.cons p3 (.cons p4093 .nil))) (by decide +kernel)
private theorem p491171 : Nat.Prime 491171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (49117, 1)]) (.cons p2 (.cons p5 (.cons p49117 .nil))) (by decide +kernel)
private theorem p982343 : Nat.Prime 982343 :=
  certified_prime (a:=5) (f:=[(2, 1), (491171, 1)]) (.cons p2 (.cons p491171 .nil)) (by decide +kernel)
private theorem p2304576679 : Nat.Prime 2304576679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (982343, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p982343 .nil))))) (by decide +kernel)
private theorem row12000 : Covered 12000 12001 :=
  one (certified_pair (j:=12000) (d:=645) p2304575389 p2304576679 (by decide +kernel))
private theorem p20071 : Nat.Prime 20071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p361279 : Nat.Prime 361279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (20071, 1)]) (.cons p2 (.cons p3 (.cons p20071 .nil))) (by decide +kernel)
private theorem p1152480011 : Nat.Prime 1152480011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (29, 1), (361279, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p361279 .nil))))) (by decide +kernel)
private theorem p2304960023 : Nat.Prime 2304960023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1152480011, 1)]) (.cons p2 (.cons p1152480011 .nil)) (by decide +kernel)
private theorem p9803 : Nat.Prime 9803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (29, 1)]) (.cons p2 (.cons p13 (.cons p29 .nil))) (by decide +kernel)
private theorem p5940619 : Nat.Prime 5940619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (9803, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p9803 .nil)))) (by decide +kernel)
private theorem p2304960173 : Nat.Prime 2304960173 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (5940619, 1)]) (.cons p2 (.cons p97 (.cons p5940619 .nil))) (by decide +kernel)
private theorem row12001 : Covered 12001 12002 :=
  one (certified_pair (j:=12001) (d:=75) p2304960023 p2304960173 (by decide +kernel))
private theorem p12373 : Nat.Prime 12373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p1031 .nil))) (by decide +kernel)
private theorem p420683 : Nat.Prime 420683 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (12373, 1)]) (.cons p2 (.cons p17 (.cons p12373 .nil))) (by decide +kernel)
private theorem p2305342841 : Nat.Prime 2305342841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (137, 1), (420683, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p420683 .nil)))) (by decide +kernel)
private theorem p5678191 : Nat.Prime 5678191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (9013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p9013 .nil))))) (by decide +kernel)
private theorem p2305345547 : Nat.Prime 2305345547 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (5678191, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p5678191 .nil)))) (by decide +kernel)
private theorem row12002 : Covered 12002 12003 :=
  one (certified_pair (j:=12002) (d:=1353) p2305342841 p2305345547 (by decide +kernel))
private theorem p224993 : Nat.Prime 224993 :=
  certified_prime (a:=5) (f:=[(2, 5), (79, 1), (89, 1)]) (.cons p2 (.cons p79 (.cons p89 .nil))) (by decide +kernel)
private theorem p192144023 : Nat.Prime 192144023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (61, 1), (224993, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p224993 .nil)))) (by decide +kernel)
private theorem p2305728277 : Nat.Prime 2305728277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (192144023, 1)]) (.cons p2 (.cons p3 (.cons p192144023 .nil))) (by decide +kernel)
private theorem p147011 : Nat.Prime 147011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (61, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p241 .nil)))) (by decide +kernel)
private theorem p294023 : Nat.Prime 294023 :=
  certified_prime (a:=5) (f:=[(2, 1), (147011, 1)]) (.cons p2 (.cons p147011 .nil)) (by decide +kernel)
private theorem p2305728367 : Nat.Prime 2305728367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1307, 1), (294023, 1)]) (.cons p2 (.cons p3 (.cons p1307 (.cons p294023 .nil)))) (by decide +kernel)
private theorem row12003 : Covered 12003 12004 :=
  one (certified_pair (j:=12003) (d:=45) p2305728277 p2305728367 (by decide +kernel))
private theorem p7853 : Nat.Prime 7853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1)]) (.cons p2 (.cons p13 (.cons p151 .nil))) (by decide +kernel)
private theorem p14683 : Nat.Prime 14683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p2447 .nil))) (by decide +kernel)
private theorem p2306111981 : Nat.Prime 2306111981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7853, 1), (14683, 1)]) (.cons p2 (.cons p5 (.cons p7853 (.cons p14683 .nil)))) (by decide +kernel)
private theorem p4254821 : Nat.Prime 4254821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (229, 1), (929, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p929 .nil)))) (by decide +kernel)
private theorem p2306112983 : Nat.Prime 2306112983 :=
  certified_prime (a:=5) (f:=[(2, 1), (271, 1), (4254821, 1)]) (.cons p2 (.cons p271 (.cons p4254821 .nil))) (by decide +kernel)
private theorem row12004 : Covered 12004 12005 :=
  one (certified_pair (j:=12004) (d:=501) p2306111981 p2306112983 (by decide +kernel))
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p835687 : Nat.Prime 835687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1), (2731, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2731 .nil)))) (by decide +kernel)
private theorem p5014123 : Nat.Prime 5014123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (835687, 1)]) (.cons p2 (.cons p3 (.cons p835687 .nil))) (by decide +kernel)
private theorem p2306496581 : Nat.Prime 2306496581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (5014123, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p5014123 .nil)))) (by decide +kernel)
private theorem p7681 : Nat.Prime 7681 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2306496767 : Nat.Prime 2306496767 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (89, 1), (241, 1), (7681, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p241 (.cons p7681 .nil))))) (by decide +kernel)
private theorem row12005 : Covered 12005 12006 :=
  one (certified_pair (j:=12005) (d:=93) p2306496581 p2306496767 (by decide +kernel))
private theorem p2306880757 : Nat.Prime 2306880757 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (17, 1), (53, 1), (151, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 (.cons p151 (.cons p157 .nil)))))) (by decide +kernel)
private theorem p8609 : Nat.Prime 8609 :=
  certified_prime (a:=3) (f:=[(2, 5), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p172181 : Nat.Prime 172181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (8609, 1)]) (.cons p2 (.cons p5 (.cons p8609 .nil))) (by decide +kernel)
private theorem p2306881039 : Nat.Prime 2306881039 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (29, 1), (172181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p172181 .nil)))))) (by decide +kernel)
private theorem row12006 : Covered 12006 12007 :=
  one (certified_pair (j:=12006) (d:=141) p2306880757 p2306881039 (by decide +kernel))
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p306247 : Nat.Prime 306247 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (43, 1), (1187, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p2307264899 : Nat.Prime 2307264899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3767, 1), (306247, 1)]) (.cons p2 (.cons p3767 (.cons p306247 .nil))) (by decide +kernel)
private theorem p80471 : Nat.Prime 80471 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (619, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p619 .nil)))) (by decide +kernel)
private theorem p2575073 : Nat.Prime 2575073 :=
  certified_prime (a:=3) (f:=[(2, 5), (80471, 1)]) (.cons p2 (.cons p80471 .nil)) (by decide +kernel)
private theorem p2307265409 : Nat.Prime 2307265409 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (2575073, 1)]) (.cons p2 (.cons p7 (.cons p2575073 .nil))) (by decide +kernel)
private theorem row12007 : Covered 12007 12008 :=
  one (certified_pair (j:=12007) (d:=255) p2307264899 p2307265409 (by decide +kernel))
private theorem p1696801 : Nat.Prime 1696801 :=
  certified_prime (a:=26) (f:=[(2, 5), (3, 1), (5, 2), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 .nil))))) (by decide +kernel)
private theorem p2307649361 : Nat.Prime 2307649361 :=
  certified_prime (a:=14) (f:=[(2, 4), (5, 1), (17, 1), (1696801, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1696801 .nil)))) (by decide +kernel)
private theorem p2307649523 : Nat.Prime 2307649523 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (37, 1), (47, 2), (743, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p47 (.cons p743 .nil))))) (by decide +kernel)
private theorem row12008 : Covered 12008 12009 :=
  one (certified_pair (j:=12008) (d:=81) p2307649361 p2307649523 (by decide +kernel))
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p16183 : Nat.Prime 16183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p161831 : Nat.Prime 161831 :=
  certified_prime (a:=53) (f:=[(2, 1), (5, 1), (16183, 1)]) (.cons p2 (.cons p5 (.cons p16183 .nil))) (by decide +kernel)
private theorem p2308033723 : Nat.Prime 2308033723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2377, 1), (161831, 1)]) (.cons p2 (.cons p3 (.cons p2377 (.cons p161831 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p1282241 : Nat.Prime 1282241 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (4007, 1)]) (.cons p2 (.cons p5 (.cons p4007 .nil))) (by decide +kernel)
private theorem p2308033801 : Nat.Prime 2308033801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (1282241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1282241 .nil)))) (by decide +kernel)
private theorem row12009 : Covered 12009 12010 :=
  one (certified_pair (j:=12009) (d:=39) p2308033723 p2308033801 (by decide +kernel))
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p33349 : Nat.Prime 33349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p397 .nil)))) (by decide +kernel)
private theorem p2308417781 : Nat.Prime 2308417781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3461, 1), (33349, 1)]) (.cons p2 (.cons p5 (.cons p3461 (.cons p33349 .nil)))) (by decide +kernel)
private theorem p2206901 : Nat.Prime 2206901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (29, 1), (761, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p761 .nil)))) (by decide +kernel)
private theorem p2308418447 : Nat.Prime 2308418447 :=
  certified_prime (a:=5) (f:=[(2, 1), (523, 1), (2206901, 1)]) (.cons p2 (.cons p523 (.cons p2206901 .nil))) (by decide +kernel)
private theorem row12010 : Covered 12010 12011 :=
  one (certified_pair (j:=12010) (d:=333) p2308417781 p2308418447 (by decide +kernel))
private theorem p9127 : Nat.Prime 9127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p63241 : Nat.Prime 63241 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p2308802429 : Nat.Prime 2308802429 :=
  certified_prime (a:=2) (f:=[(2, 2), (9127, 1), (63241, 1)]) (.cons p2 (.cons p9127 (.cons p63241 .nil))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p2308802567 : Nat.Prime 2308802567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (71, 1), (1091, 1), (2129, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p1091 (.cons p2129 .nil))))) (by decide +kernel)
private theorem row12011 : Covered 12011 12012 :=
  one (certified_pair (j:=12011) (d:=69) p2308802429 p2308802567 (by decide +kernel))
private theorem p2309186749 : Nat.Prime 2309186749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (41, 1), (79, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p79 (.cons p491 .nil)))))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p36107 : Nat.Prime 36107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2579, 1)]) (.cons p2 (.cons p7 (.cons p2579 .nil))) (by decide +kernel)
private theorem p2309187079 : Nat.Prime 2309187079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (19, 1), (36107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 (.cons p36107 .nil)))))) (by decide +kernel)
private theorem row12012 : Covered 12012 12013 :=
  one (certified_pair (j:=12012) (d:=165) p2309186749 p2309187079 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12011 : Nat.Prime 12011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1201, 1)]) (.cons p2 (.cons p5 (.cons p1201 .nil))) (by decide +kernel)
private theorem p24023 : Nat.Prime 24023 :=
  certified_prime (a:=5) (f:=[(2, 1), (12011, 1)]) (.cons p2 (.cons p12011 .nil)) (by decide +kernel)
private theorem p2309571221 : Nat.Prime 2309571221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (19, 1), (23, 1), (24023, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p23 (.cons p24023 .nil)))))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p37811 : Nat.Prime 37811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (19, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p199 .nil)))) (by decide +kernel)
private theorem p2309571503 : Nat.Prime 2309571503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (4363, 1), (37811, 1)]) (.cons p2 (.cons p7 (.cons p4363 (.cons p37811 .nil)))) (by decide +kernel)
private theorem row12013 : Covered 12013 12014 :=
  one (certified_pair (j:=12013) (d:=141) p2309571221 p2309571503 (by decide +kernel))
private theorem p24851 : Nat.Prime 24851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p447319 : Nat.Prime 447319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (24851, 1)]) (.cons p2 (.cons p3 (.cons p24851 .nil))) (by decide +kernel)
private theorem p2309955317 : Nat.Prime 2309955317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1291, 1), (447319, 1)]) (.cons p2 (.cons p1291 (.cons p447319 .nil))) (by decide +kernel)
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p185063 : Nat.Prime 185063 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (5443, 1)]) (.cons p2 (.cons p17 (.cons p5443 .nil))) (by decide +kernel)
private theorem p2309956367 : Nat.Prime 2309956367 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 2), (185063, 1)]) (.cons p2 (.cons p79 (.cons p185063 .nil))) (by decide +kernel)
private theorem row12014 : Covered 12014 12015 :=
  one (certified_pair (j:=12014) (d:=525) p2309955317 p2309956367 (by decide +kernel))
private theorem p334541 : Nat.Prime 334541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p389 .nil)))) (by decide +kernel)
private theorem p2310340147 : Nat.Prime 2310340147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1151, 1), (334541, 1)]) (.cons p2 (.cons p3 (.cons p1151 (.cons p334541 .nil)))) (by decide +kernel)
private theorem p109391 : Nat.Prime 109391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (10939, 1)]) (.cons p2 (.cons p5 (.cons p10939 .nil))) (by decide +kernel)
private theorem p875129 : Nat.Prime 875129 :=
  certified_prime (a:=3) (f:=[(2, 3), (109391, 1)]) (.cons p2 (.cons p109391 .nil)) (by decide +kernel)
private theorem p2310340561 : Nat.Prime 2310340561 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (875129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p875129 .nil))))) (by decide +kernel)
private theorem row12015 : Covered 12015 12016 :=
  one (certified_pair (j:=12015) (d:=207) p2310340147 p2310340561 (by decide +kernel))
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p2310724853 : Nat.Prime 2310724853 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (1597, 1), (6131, 1)]) (.cons p2 (.cons p59 (.cons p1597 (.cons p6131 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p92503 : Nat.Prime 92503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (571, 1)]) (.cons p2 (.cons p3 (.cons p571 .nil))) (by decide +kernel)
private theorem p1155362471 : Nat.Prime 1155362471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1249, 1), (92503, 1)]) (.cons p2 (.cons p5 (.cons p1249 (.cons p92503 .nil)))) (by decide +kernel)
private theorem p2310724943 : Nat.Prime 2310724943 :=
  certified_prime (a:=5) (f:=[(2, 1), (1155362471, 1)]) (.cons p2 (.cons p1155362471 .nil)) (by decide +kernel)
private theorem row12016 : Covered 12016 12017 :=
  one (certified_pair (j:=12016) (d:=45) p2310724853 p2310724943 (by decide +kernel))
private theorem p108401 : Nat.Prime 108401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p2311109321 : Nat.Prime 2311109321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (41, 1), (108401, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 (.cons p108401 .nil))))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p2311109627 : Nat.Prime 2311109627 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1), (1613, 1), (1931, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p1613 (.cons p1931 .nil))))) (by decide +kernel)
private theorem row12017 : Covered 12017 12018 :=
  one (certified_pair (j:=12017) (d:=153) p2311109321 p2311109627 (by decide +kernel))
private theorem p2311493851 : Nat.Prime 2311493851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (263, 1), (19531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 (.cons p19531 .nil))))) (by decide +kernel)
private theorem p41729 : Nat.Prime 41729 :=
  certified_prime (a:=3) (f:=[(2, 8), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p83459 : Nat.Prime 83459 :=
  certified_prime (a:=2) (f:=[(2, 1), (41729, 1)]) (.cons p2 (.cons p41729 .nil)) (by decide +kernel)
private theorem p166919 : Nat.Prime 166919 :=
  certified_prime (a:=7) (f:=[(2, 1), (83459, 1)]) (.cons p2 (.cons p83459 .nil)) (by decide +kernel)
private theorem p2311494313 : Nat.Prime 2311494313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (577, 1), (166919, 1)]) (.cons p2 (.cons p3 (.cons p577 (.cons p166919 .nil)))) (by decide +kernel)
private theorem row12018 : Covered 12018 12019 :=
  one (certified_pair (j:=12018) (d:=231) p2311493851 p2311494313 (by decide +kernel))
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p36131 : Nat.Prime 36131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3613, 1)]) (.cons p2 (.cons p5 (.cons p3613 .nil))) (by decide +kernel)
private theorem p2311878167 : Nat.Prime 2311878167 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (107, 1), (36131, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p107 (.cons p36131 .nil))))) (by decide +kernel)
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p23057 : Nat.Prime 23057 :=
  certified_prime (a:=5) (f:=[(2, 4), (11, 1), (131, 1)]) (.cons p2 (.cons p11 (.cons p131 .nil))) (by decide +kernel)
private theorem p2311879277 : Nat.Prime 2311879277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3581, 1), (23057, 1)]) (.cons p2 (.cons p7 (.cons p3581 (.cons p23057 .nil)))) (by decide +kernel)
private theorem row12019 : Covered 12019 12020 :=
  one (certified_pair (j:=12019) (d:=555) p2311878167 p2311879277 (by decide +kernel))
private theorem p2312263361 : Nat.Prime 2312263361 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (11, 1), (601, 1), (1093, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p601 (.cons p1093 .nil))))) (by decide +kernel)
private theorem p51673 : Nat.Prime 51673 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p2153 .nil))) (by decide +kernel)
private theorem p105102883 : Nat.Prime 105102883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (113, 1), (51673, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p51673 .nil)))) (by decide +kernel)
private theorem p2312263427 : Nat.Prime 2312263427 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (105102883, 1)]) (.cons p2 (.cons p11 (.cons p105102883 .nil))) (by decide +kernel)
private theorem row12020 : Covered 12020 12021 :=
  one (certified_pair (j:=12020) (d:=33) p2312263361 p2312263427 (by decide +kernel))
private theorem p80317 : Nat.Prime 80317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p97 .nil)))) (by decide +kernel)
private theorem p2312647699 : Nat.Prime 2312647699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4799, 1), (80317, 1)]) (.cons p2 (.cons p3 (.cons p4799 (.cons p80317 .nil)))) (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p2312648497 : Nat.Prime 2312648497 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 5), (179, 1), (3323, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p3323 .nil)))) (by decide +kernel)
private theorem row12021 : Covered 12021 12022 :=
  one (certified_pair (j:=12021) (d:=399) p2312647699 p2312648497 (by decide +kernel))
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p22147 : Nat.Prime 22147 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3691, 1)]) (.cons p2 (.cons p3 (.cons p3691 .nil))) (by decide +kernel)
private theorem p2313032681 : Nat.Prime 2313032681 :=
  certified_prime (a:=12) (f:=[(2, 3), (5, 1), (7, 1), (373, 1), (22147, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p373 (.cons p22147 .nil))))) (by decide +kernel)
private theorem p173209 : Nat.Prime 173209 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (7, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p2313032987 : Nat.Prime 2313032987 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (607, 1), (173209, 1)]) (.cons p2 (.cons p11 (.cons p607 (.cons p173209 .nil)))) (by decide +kernel)
private theorem row12022 : Covered 12022 12023 :=
  one (certified_pair (j:=12022) (d:=153) p2313032681 p2313032987 (by decide +kernel))
private theorem p236449 : Nat.Prime 236449 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (821, 1)]) (.cons p2 (.cons p3 (.cons p821 .nil))) (by decide +kernel)
private theorem p2313417017 : Nat.Prime 2313417017 :=
  certified_prime (a:=3) (f:=[(2, 3), (1223, 1), (236449, 1)]) (.cons p2 (.cons p1223 (.cons p236449 .nil))) (by decide +kernel)
private theorem p9857 : Nat.Prime 9857 :=
  certified_prime (a:=5) (f:=[(2, 7), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p2313418187 : Nat.Prime 2313418187 :=
  certified_prime (a:=2) (f:=[(2, 1), (239, 1), (491, 1), (9857, 1)]) (.cons p2 (.cons p239 (.cons p491 (.cons p9857 .nil)))) (by decide +kernel)
private theorem row12023 : Covered 12023 12024 :=
  one (certified_pair (j:=12023) (d:=585) p2313417017 p2313418187 (by decide +kernel))
private theorem p8737 : Nat.Prime 8737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2313802237 : Nat.Prime 2313802237 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (29, 1), (761, 1), (8737, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p761 (.cons p8737 .nil))))) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p93419 : Nat.Prime 93419 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (3593, 1)]) (.cons p2 (.cons p13 (.cons p3593 .nil))) (by decide +kernel)
private theorem p2989409 : Nat.Prime 2989409 :=
  certified_prime (a:=3) (f:=[(2, 5), (93419, 1)]) (.cons p2 (.cons p93419 .nil)) (by decide +kernel)
private theorem p2313802567 : Nat.Prime 2313802567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (2989409, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2989409 .nil)))) (by decide +kernel)
private theorem row12024 : Covered 12024 12025 :=
  one (certified_pair (j:=12024) (d:=165) p2313802237 p2313802567 (by decide +kernel))
private theorem p21557 : Nat.Prime 21557 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (317, 1)]) (.cons p2 (.cons p17 (.cons p317 .nil))) (by decide +kernel)
private theorem p16297093 : Nat.Prime 16297093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (21557, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p21557 .nil)))) (by decide +kernel)
private theorem p2314187207 : Nat.Prime 2314187207 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (16297093, 1)]) (.cons p2 (.cons p71 (.cons p16297093 .nil))) (by decide +kernel)
private theorem p1502719 : Nat.Prime 1502719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p967 .nil))))) (by decide +kernel)
private theorem p2314187261 : Nat.Prime 2314187261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (1502719, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1502719 .nil))))) (by decide +kernel)
private theorem row12025 : Covered 12025 12026 :=
  one (certified_pair (j:=12025) (d:=27) p2314187207 p2314187261 (by decide +kernel))
private theorem p50707 : Nat.Prime 50707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p2314571723 : Nat.Prime 2314571723 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (787, 1), (50707, 1)]) (.cons p2 (.cons p29 (.cons p787 (.cons p50707 .nil)))) (by decide +kernel)
private theorem p92761 : Nat.Prime 92761 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (5, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p773 .nil)))) (by decide +kernel)
private theorem p2314572473 : Nat.Prime 2314572473 :=
  certified_prime (a:=3) (f:=[(2, 3), (3119, 1), (92761, 1)]) (.cons p2 (.cons p3119 (.cons p92761 .nil))) (by decide +kernel)
private theorem row12026 : Covered 12026 12027 :=
  one (certified_pair (j:=12026) (d:=375) p2314571723 p2314572473 (by decide +kernel))
private theorem p39953 : Nat.Prime 39953 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (227, 1)]) (.cons p2 (.cons p11 (.cons p227 .nil))) (by decide +kernel)
private theorem p2314956727 : Nat.Prime 2314956727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (29, 1), (37, 1), (39953, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p39953 .nil))))) (by decide +kernel)
private theorem p2314957261 : Nat.Prime 2314957261 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (109, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p109 (.cons p4597 .nil))))))) (by decide +kernel)
private theorem row12027 : Covered 12027 12028 :=
  one (certified_pair (j:=12027) (d:=267) p2314956727 p2314957261 (by decide +kernel))
private theorem p60930029 : Nat.Prime 60930029 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (277, 1), (433, 1)]) (.cons p2 (.cons p127 (.cons p277 (.cons p433 .nil)))) (by decide +kernel)
private theorem p2315341103 : Nat.Prime 2315341103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (60930029, 1)]) (.cons p2 (.cons p19 (.cons p60930029 .nil))) (by decide +kernel)
private theorem p1346129 : Nat.Prime 1346129 :=
  certified_prime (a:=13) (f:=[(2, 4), (7, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p2692259 : Nat.Prime 2692259 :=
  certified_prime (a:=2) (f:=[(2, 1), (1346129, 1)]) (.cons p2 (.cons p1346129 .nil)) (by decide +kernel)
private theorem p2315342741 : Nat.Prime 2315342741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (2692259, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p2692259 .nil)))) (by decide +kernel)
private theorem row12028 : Covered 12028 12029 :=
  one (certified_pair (j:=12028) (d:=819) p2315341103 p2315342741 (by decide +kernel))
private theorem p26141 : Nat.Prime 26141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1307, 1)]) (.cons p2 (.cons p5 (.cons p1307 .nil))) (by decide +kernel)
private theorem p44293 : Nat.Prime 44293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3691, 1)]) (.cons p2 (.cons p3 (.cons p3691 .nil))) (by decide +kernel)
private theorem p2315726627 : Nat.Prime 2315726627 :=
  certified_prime (a:=2) (f:=[(2, 1), (26141, 1), (44293, 1)]) (.cons p2 (.cons p26141 (.cons p44293 .nil))) (by decide +kernel)
private theorem p9045809 : Nat.Prime 9045809 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (47, 1), (523, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p523 .nil)))) (by decide +kernel)
private theorem p72366473 : Nat.Prime 72366473 :=
  certified_prime (a:=3) (f:=[(2, 3), (9045809, 1)]) (.cons p2 (.cons p9045809 .nil)) (by decide +kernel)
private theorem p2315727137 : Nat.Prime 2315727137 :=
  certified_prime (a:=3) (f:=[(2, 5), (72366473, 1)]) (.cons p2 (.cons p72366473 .nil)) (by decide +kernel)
private theorem row12029 : Covered 12029 12030 :=
  one (certified_pair (j:=12029) (d:=255) p2315726627 p2315727137 (by decide +kernel))
private theorem p1029383 : Nat.Prime 1029383 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (103, 1), (263, 1)]) (.cons p2 (.cons p19 (.cons p103 (.cons p263 .nil)))) (by decide +kernel)
private theorem p2316111751 : Nat.Prime 2316111751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 3), (1029383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1029383 .nil)))) (by decide +kernel)
private theorem p10267 : Nat.Prime 10267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p2316111997 : Nat.Prime 2316111997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (1709, 1), (10267, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1709 (.cons p10267 .nil))))) (by decide +kernel)
private theorem row12030 : Covered 12030 12031 :=
  one (certified_pair (j:=12030) (d:=123) p2316111751 p2316111997 (by decide +kernel))
private theorem p63703 : Nat.Prime 63703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3539, 1)]) (.cons p2 (.cons p3 (.cons p3539 .nil))) (by decide +kernel)
private theorem p2316495893 : Nat.Prime 2316495893 :=
  certified_prime (a:=2) (f:=[(2, 2), (9091, 1), (63703, 1)]) (.cons p2 (.cons p9091 (.cons p63703 .nil))) (by decide +kernel)
private theorem p114769 : Nat.Prime 114769 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p6656603 : Nat.Prime 6656603 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (114769, 1)]) (.cons p2 (.cons p29 (.cons p114769 .nil))) (by decide +kernel)
private theorem p39939619 : Nat.Prime 39939619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6656603, 1)]) (.cons p2 (.cons p3 (.cons p6656603 .nil))) (by decide +kernel)
private theorem p2316497903 : Nat.Prime 2316497903 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (39939619, 1)]) (.cons p2 (.cons p29 (.cons p39939619 .nil))) (by decide +kernel)
private theorem row12031 : Covered 12031 12032 :=
  one (certified_pair (j:=12031) (d:=1005) p2316495893 p2316497903 (by decide +kernel))
private theorem p7541 : Nat.Prime 7541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2316881759 : Nat.Prime 2316881759 :=
  certified_prime (a:=11) (f:=[(2, 1), (149, 1), (1031, 1), (7541, 1)]) (.cons p2 (.cons p149 (.cons p1031 (.cons p7541 .nil)))) (by decide +kernel)
private theorem p181063 : Nat.Prime 181063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p479 .nil)))) (by decide +kernel)
private theorem p2316882149 : Nat.Prime 2316882149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (457, 1), (181063, 1)]) (.cons p2 (.cons p7 (.cons p457 (.cons p181063 .nil)))) (by decide +kernel)
private theorem row12032 : Covered 12032 12033 :=
  one (certified_pair (j:=12032) (d:=195) p2316881759 p2316882149 (by decide +kernel))
private theorem p2317267021 : Nat.Prime 2317267021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (1223, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1223 (.cons p1373 .nil)))))) (by decide +kernel)
private theorem p2317267063 : Nat.Prime 2317267063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (281, 1), (13883, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p281 (.cons p13883 .nil))))) (by decide +kernel)
private theorem row12033 : Covered 12033 12034 :=
  one (certified_pair (j:=12033) (d:=21) p2317267021 p2317267063 (by decide +kernel))
private theorem p4869017 : Nat.Prime 4869017 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (103, 1), (311, 1)]) (.cons p2 (.cons p19 (.cons p103 (.cons p311 .nil)))) (by decide +kernel)
private theorem p2317652093 : Nat.Prime 2317652093 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (17, 1), (4869017, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p4869017 .nil)))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p2317652231 : Nat.Prime 2317652231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (79, 1), (1429, 1), (2053, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p1429 (.cons p2053 .nil))))) (by decide +kernel)
private theorem row12034 : Covered 12034 12035 :=
  one (certified_pair (j:=12034) (d:=69) p2317652093 p2317652231 (by decide +kernel))
private theorem p5105809 : Nat.Prime 5105809 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (53, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p223 .nil)))) (by decide +kernel)
private theorem p2318037287 : Nat.Prime 2318037287 :=
  certified_prime (a:=5) (f:=[(2, 1), (227, 1), (5105809, 1)]) (.cons p2 (.cons p227 (.cons p5105809 .nil))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p50261 : Nat.Prime 50261 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (359, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p359 .nil)))) (by decide +kernel)
private theorem p115901867 : Nat.Prime 115901867 :=
  certified_prime (a:=2) (f:=[(2, 1), (1153, 1), (50261, 1)]) (.cons p2 (.cons p1153 (.cons p50261 .nil))) (by decide +kernel)
private theorem p2318037341 : Nat.Prime 2318037341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (115901867, 1)]) (.cons p2 (.cons p5 (.cons p115901867 .nil))) (by decide +kernel)
private theorem row12035 : Covered 12035 12036 :=
  one (certified_pair (j:=12035) (d:=27) p2318037287 p2318037341 (by decide +kernel))
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p2318422459 : Nat.Prime 2318422459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (491, 1), (2467, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p491 (.cons p2467 .nil)))))) (by decide +kernel)
private theorem p166841 : Nat.Prime 166841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p97 .nil)))) (by decide +kernel)
private theorem p2318422537 : Nat.Prime 2318422537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (193, 1), (166841, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p166841 .nil)))) (by decide +kernel)
private theorem row12036 : Covered 12036 12037 :=
  one (certified_pair (j:=12036) (d:=39) p2318422459 p2318422537 (by decide +kernel))
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p24239 : Nat.Prime 24239 :=
  certified_prime (a:=13) (f:=[(2, 1), (12119, 1)]) (.cons p2 (.cons p12119 .nil)) (by decide +kernel)
private theorem p290869 : Nat.Prime 290869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (24239, 1)]) (.cons p2 (.cons p3 (.cons p24239 .nil))) (by decide +kernel)
private theorem p2318807669 : Nat.Prime 2318807669 :=
  certified_prime (a:=2) (f:=[(2, 2), (1993, 1), (290869, 1)]) (.cons p2 (.cons p1993 (.cons p290869 .nil))) (by decide +kernel)
private theorem p146983 : Nat.Prime 146983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p131 .nil))))) (by decide +kernel)
private theorem p587933 : Nat.Prime 587933 :=
  certified_prime (a:=2) (f:=[(2, 2), (146983, 1)]) (.cons p2 (.cons p146983 .nil)) (by decide +kernel)
private theorem p579701939 : Nat.Prime 579701939 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (587933, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p587933 .nil)))) (by decide +kernel)
private theorem p1159403879 : Nat.Prime 1159403879 :=
  certified_prime (a:=7) (f:=[(2, 1), (579701939, 1)]) (.cons p2 (.cons p579701939 .nil)) (by decide +kernel)
private theorem p2318807759 : Nat.Prime 2318807759 :=
  certified_prime (a:=7) (f:=[(2, 1), (1159403879, 1)]) (.cons p2 (.cons p1159403879 .nil)) (by decide +kernel)
private theorem row12037 : Covered 12037 12038 :=
  one (certified_pair (j:=12037) (d:=45) p2318807669 p2318807759 (by decide +kernel))
private theorem p707071 : Nat.Prime 707071 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p2319192881 : Nat.Prime 2319192881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (41, 1), (707071, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p707071 .nil)))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p44879 : Nat.Prime 44879 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (1181, 1)]) (.cons p2 (.cons p19 (.cons p1181 .nil))) (by decide +kernel)
private theorem p89759 : Nat.Prime 89759 :=
  certified_prime (a:=13) (f:=[(2, 1), (44879, 1)]) (.cons p2 (.cons p44879 .nil)) (by decide +kernel)
private theorem p2319193043 : Nat.Prime 2319193043 :=
  certified_prime (a:=2) (f:=[(2, 1), (12919, 1), (89759, 1)]) (.cons p2 (.cons p12919 (.cons p89759 .nil))) (by decide +kernel)
private theorem row12038 : Covered 12038 12039 :=
  one (certified_pair (j:=12038) (d:=81) p2319192881 p2319193043 (by decide +kernel))
private theorem p2319578101 : Nat.Prime 2319578101 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 3), (5, 2), (7, 1), (31, 1), (37, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p37 (.cons p107 .nil))))))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2319578383 : Nat.Prime 2319578383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (599, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p599 (.cons p2551 .nil)))))) (by decide +kernel)
private theorem row12039 : Covered 12039 12040 :=
  one (certified_pair (j:=12039) (d:=141) p2319578101 p2319578383 (by decide +kernel))
private theorem p131101 : Nat.Prime 131101 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (5, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1159981649 : Nat.Prime 1159981649 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (79, 1), (131101, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p131101 .nil)))) (by decide +kernel)
private theorem p2319963299 : Nat.Prime 2319963299 :=
  certified_prime (a:=2) (f:=[(2, 1), (1159981649, 1)]) (.cons p2 (.cons p1159981649 .nil)) (by decide +kernel)
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p2319963809 : Nat.Prime 2319963809 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (541, 1), (4621, 1)]) (.cons p2 (.cons p29 (.cons p541 (.cons p4621 .nil)))) (by decide +kernel)
private theorem row12040 : Covered 12040 12041 :=
  one (certified_pair (j:=12040) (d:=255) p2319963299 p2319963809 (by decide +kernel))
private theorem p444341 : Nat.Prime 444341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (1709, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1709 .nil)))) (by decide +kernel)
private theorem p2320348703 : Nat.Prime 2320348703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (373, 1), (444341, 1)]) (.cons p2 (.cons p7 (.cons p373 (.cons p444341 .nil)))) (by decide +kernel)
private theorem p118603 : Nat.Prime 118603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p599 .nil)))) (by decide +kernel)
private theorem p2320349093 : Nat.Prime 2320349093 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (73, 1), (118603, 1)]) (.cons p2 (.cons p67 (.cons p73 (.cons p118603 .nil)))) (by decide +kernel)
private theorem row12041 : Covered 12041 12042 :=
  one (certified_pair (j:=12041) (d:=195) p2320348703 p2320349093 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p18401 : Nat.Prime 18401 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p386789021 : Nat.Prime 386789021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1051, 1), (18401, 1)]) (.cons p2 (.cons p5 (.cons p1051 (.cons p18401 .nil)))) (by decide +kernel)
private theorem p2320734127 : Nat.Prime 2320734127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (386789021, 1)]) (.cons p2 (.cons p3 (.cons p386789021 .nil))) (by decide +kernel)
private theorem p12892969 : Nat.Prime 12892969 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 2), (11, 1), (73, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 (.cons p223 .nil))))) (by decide +kernel)
private theorem p2320734421 : Nat.Prime 2320734421 :=
  certified_prime (a:=21) (f:=[(2, 2), (3, 2), (5, 1), (12892969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12892969 .nil)))) (by decide +kernel)
private theorem row12042 : Covered 12042 12043 :=
  one (certified_pair (j:=12042) (d:=147) p2320734127 p2320734421 (by decide +kernel))
private theorem p5851 : Nat.Prime 5851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p514889 : Nat.Prime 514889 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (5851, 1)]) (.cons p2 (.cons p11 (.cons p5851 .nil))) (by decide +kernel)
private theorem p2321119613 : Nat.Prime 2321119613 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (23, 1), (514889, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p514889 .nil)))) (by decide +kernel)
private theorem p17551 : Nat.Prime 17551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2321119751 : Nat.Prime 2321119751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (23, 2), (17551, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p17551 .nil)))) (by decide +kernel)
private theorem row12043 : Covered 12043 12044 :=
  one (certified_pair (j:=12043) (d:=69) p2321119613 p2321119751 (by decide +kernel))
private theorem p232150483 : Nat.Prime 232150483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (233, 1), (18451, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p18451 .nil)))) (by decide +kernel)
private theorem p2321504831 : Nat.Prime 2321504831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (232150483, 1)]) (.cons p2 (.cons p5 (.cons p232150483 .nil))) (by decide +kernel)
private theorem p7950361 : Nat.Prime 7950361 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (19, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p317 .nil)))))) (by decide +kernel)
private theorem p2321505413 : Nat.Prime 2321505413 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (7950361, 1)]) (.cons p2 (.cons p73 (.cons p7950361 .nil))) (by decide +kernel)
private theorem row12044 : Covered 12044 12045 :=
  one (certified_pair (j:=12044) (d:=291) p2321504831 p2321505413 (by decide +kernel))
private theorem p156041 : Nat.Prime 156041 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (47, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p83 .nil)))) (by decide +kernel)
private theorem p9674543 : Nat.Prime 9674543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (156041, 1)]) (.cons p2 (.cons p31 (.cons p156041 .nil))) (by decide +kernel)
private theorem p2321890321 : Nat.Prime 2321890321 :=
  certified_prime (a:=31) (f:=[(2, 4), (3, 1), (5, 1), (9674543, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9674543 .nil)))) (by decide +kernel)
private theorem p62497 : Nat.Prime 62497 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p999953 : Nat.Prime 999953 :=
  certified_prime (a:=3) (f:=[(2, 4), (62497, 1)]) (.cons p2 (.cons p62497 .nil)) (by decide +kernel)
private theorem p2321890867 : Nat.Prime 2321890867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (43, 1), (999953, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p999953 .nil)))) (by decide +kernel)
private theorem row12045 : Covered 12045 12046 :=
  one (certified_pair (j:=12045) (d:=273) p2321890321 p2321890867 (by decide +kernel))
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p20019617 : Nat.Prime 20019617 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 2), (1733, 1)]) (.cons p2 (.cons p19 (.cons p1733 .nil))) (by decide +kernel)
private theorem p2322275573 : Nat.Prime 2322275573 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (20019617, 1)]) (.cons p2 (.cons p29 (.cons p20019617 .nil))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p1161138311 : Nat.Prime 1161138311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (53, 1), (1291, 1), (1697, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1291 (.cons p1697 .nil))))) (by decide +kernel)
private theorem p2322276623 : Nat.Prime 2322276623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1161138311, 1)]) (.cons p2 (.cons p1161138311 .nil)) (by decide +kernel)
private theorem row12046 : Covered 12046 12047 :=
  one (certified_pair (j:=12046) (d:=525) p2322275573 p2322276623 (by decide +kernel))
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p590407 : Nat.Prime 590407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (5179, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p5179 .nil)))) (by decide +kernel)
private theorem p2322661139 : Nat.Prime 2322661139 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (281, 1), (590407, 1)]) (.cons p2 (.cons p7 (.cons p281 (.cons p590407 .nil)))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p8539199 : Nat.Prime 8539199 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (43, 1), (3203, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p3203 .nil)))) (by decide +kernel)
private theorem p2322662129 : Nat.Prime 2322662129 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (8539199, 1)]) (.cons p2 (.cons p17 (.cons p8539199 .nil))) (by decide +kernel)
private theorem row12047 : Covered 12047 12048 :=
  one (certified_pair (j:=12047) (d:=495) p2322661139 p2322662129 (by decide +kernel))
private theorem p2323047193 : Nat.Prime 2323047193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (1321, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1321 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p7039537 : Nat.Prime 7039537 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 2), (41, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p73 .nil))))) (by decide +kernel)
private theorem p2323047211 : Nat.Prime 2323047211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (7039537, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p7039537 .nil))))) (by decide +kernel)
private theorem row12048 : Covered 12048 12049 :=
  one (certified_pair (j:=12048) (d:=9) p2323047193 p2323047211 (by decide +kernel))
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p227609 : Nat.Prime 227609 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (1237, 1)]) (.cons p2 (.cons p23 (.cons p1237 .nil))) (by decide +kernel)
private theorem p2323432673 : Nat.Prime 2323432673 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (29, 1), (227609, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p227609 .nil)))) (by decide +kernel)
private theorem p2553223 : Nat.Prime 2553223 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p37 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p2323432931 : Nat.Prime 2323432931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (2553223, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p2553223 .nil))))) (by decide +kernel)
private theorem row12049 : Covered 12049 12050 :=
  one (certified_pair (j:=12049) (d:=129) p2323432673 p2323432931 (by decide +kernel))
private theorem p1596029 : Nat.Prime 1596029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (17, 1), (479, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p479 .nil)))) (by decide +kernel)
private theorem p12768233 : Nat.Prime 12768233 :=
  certified_prime (a:=3) (f:=[(2, 3), (1596029, 1)]) (.cons p2 (.cons p1596029 .nil)) (by decide +kernel)
private theorem p2323818407 : Nat.Prime 2323818407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (12768233, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p12768233 .nil)))) (by decide +kernel)
private theorem p32693 : Nat.Prime 32693 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (743, 1)]) (.cons p2 (.cons p11 (.cons p743 .nil))) (by decide +kernel)
private theorem p116190923 : Nat.Prime 116190923 :=
  certified_prime (a:=2) (f:=[(2, 1), (1777, 1), (32693, 1)]) (.cons p2 (.cons p1777 (.cons p32693 .nil))) (by decide +kernel)
private theorem p2323818461 : Nat.Prime 2323818461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (116190923, 1)]) (.cons p2 (.cons p5 (.cons p116190923 .nil))) (by decide +kernel)
private theorem row12050 : Covered 12050 12051 :=
  one (certified_pair (j:=12050) (d:=27) p2323818407 p2323818461 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p2324202577 : Nat.Prime 2324202577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1), (293, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p293 (.cons p2801 .nil))))) (by decide +kernel)
private theorem p199777 : Nat.Prime 199777 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p2081 .nil))) (by decide +kernel)
private theorem p2324205619 : Nat.Prime 2324205619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (277, 1), (199777, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 (.cons p199777 .nil))))) (by decide +kernel)
private theorem row12051 : Covered 12051 12052 :=
  one (certified_pair (j:=12051) (d:=1521) p2324202577 p2324205619 (by decide +kernel))
private theorem p3469537 : Nat.Prime 3469537 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (7, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p2324589791 : Nat.Prime 2324589791 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (67, 1), (3469537, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p3469537 .nil)))) (by decide +kernel)
private theorem p24107 : Nat.Prime 24107 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (709, 1)]) (.cons p2 (.cons p17 (.cons p709 .nil))) (by decide +kernel)
private theorem p2324589797 : Nat.Prime 2324589797 :=
  certified_prime (a:=2) (f:=[(2, 2), (24107, 2)]) (.cons p2 (.cons p24107 .nil)) (by decide +kernel)
private theorem row12052 : Covered 12052 12053 :=
  one (certified_pair (j:=12052) (d:=3) p2324589791 p2324589797 (by decide +kernel))
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p2324975357 : Nat.Prime 2324975357 :=
  certified_prime (a:=7) (f:=[(2, 2), (11, 1), (19, 1), (29, 1), (41, 1), (2339, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p29 (.cons p41 (.cons p2339 .nil)))))) (by decide +kernel)
private theorem p2324975687 : Nat.Prime 2324975687 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (43, 1), (73, 1), (131, 1), (257, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p73 (.cons p131 (.cons p257 .nil)))))) (by decide +kernel)
private theorem row12053 : Covered 12053 12054 :=
  one (certified_pair (j:=12053) (d:=165) p2324975357 p2324975687 (by decide +kernel))
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2325360397 : Nat.Prime 2325360397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (937, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p937 (.cons p2833 .nil))))) (by decide +kernel)
private theorem p1928161 : Nat.Prime 1928161 :=
  certified_prime (a:=31) (f:=[(2, 5), (3, 2), (5, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p103 .nil))))) (by decide +kernel)
private theorem p2325362167 : Nat.Prime 2325362167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (67, 1), (1928161, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p1928161 .nil)))) (by decide +kernel)
private theorem row12054 : Covered 12054 12055 :=
  one (certified_pair (j:=12054) (d:=885) p2325360397 p2325362167 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p31891 : Nat.Prime 31891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p2325746849 : Nat.Prime 2325746849 :=
  certified_prime (a:=3) (f:=[(2, 5), (43, 1), (53, 1), (31891, 1)]) (.cons p2 (.cons p43 (.cons p53 (.cons p31891 .nil)))) (by decide +kernel)
private theorem p960259 : Nat.Prime 960259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (947, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p947 .nil)))) (by decide +kernel)
private theorem p2325747299 : Nat.Prime 2325747299 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (173, 1), (960259, 1)]) (.cons p2 (.cons p7 (.cons p173 (.cons p960259 .nil)))) (by decide +kernel)
private theorem row12055 : Covered 12055 12056 :=
  one (certified_pair (j:=12055) (d:=225) p2325746849 p2325747299 (by decide +kernel))
private theorem p92867 : Nat.Prime 92867 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (787, 1)]) (.cons p2 (.cons p59 (.cons p787 .nil))) (by decide +kernel)
private theorem p1163066309 : Nat.Prime 1163066309 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (101, 1), (92867, 1)]) (.cons p2 (.cons p31 (.cons p101 (.cons p92867 .nil)))) (by decide +kernel)
private theorem p2326132619 : Nat.Prime 2326132619 :=
  certified_prime (a:=2) (f:=[(2, 1), (1163066309, 1)]) (.cons p2 (.cons p1163066309 .nil)) (by decide +kernel)
private theorem p16421 : Nat.Prime 16421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p821 .nil))) (by decide +kernel)
private theorem p17707 : Nat.Prime 17707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p227 .nil)))) (by decide +kernel)
private theorem p2326133177 : Nat.Prime 2326133177 :=
  certified_prime (a:=3) (f:=[(2, 3), (16421, 1), (17707, 1)]) (.cons p2 (.cons p16421 (.cons p17707 .nil))) (by decide +kernel)
private theorem row12056 : Covered 12056 12057 :=
  one (certified_pair (j:=12056) (d:=279) p2326132619 p2326133177 (by decide +kernel))
private theorem p2326518559 : Nat.Prime 2326518559 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (7, 1), (13, 2), (79, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p79 (.cons p461 .nil)))))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p18121 : Nat.Prime 18121 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p2326518949 : Nat.Prime 2326518949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (823, 1), (18121, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p823 (.cons p18121 .nil))))) (by decide +kernel)
private theorem row12057 : Covered 12057 12058 :=
  one (certified_pair (j:=12057) (d:=195) p2326518559 p2326518949 (by decide +kernel))
private theorem p257287 : Nat.Prime 257287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (137, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p313 .nil)))) (by decide +kernel)
private theorem p166207403 : Nat.Prime 166207403 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (257287, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p257287 .nil)))) (by decide +kernel)
private theorem p2326903643 : Nat.Prime 2326903643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (166207403, 1)]) (.cons p2 (.cons p7 (.cons p166207403 .nil))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p2326905641 : Nat.Prime 2326905641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (229, 1), (4793, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p229 (.cons p4793 .nil))))) (by decide +kernel)
private theorem row12058 : Covered 12058 12059 :=
  one (certified_pair (j:=12058) (d:=999) p2326903643 p2326905641 (by decide +kernel))
private theorem p34871 : Nat.Prime 34871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p317 .nil)))) (by decide +kernel)
private theorem p2327290541 : Nat.Prime 2327290541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (71, 1), (34871, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p71 (.cons p34871 .nil))))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3602617 : Nat.Prime 3602617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (4057, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p4057 .nil)))) (by decide +kernel)
private theorem p2327290583 : Nat.Prime 2327290583 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (3602617, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p3602617 .nil)))) (by decide +kernel)
private theorem row12059 : Covered 12059 12060 :=
  one (certified_pair (j:=12059) (d:=21) p2327290541 p2327290583 (by decide +kernel))
private theorem p9929 : Nat.Prime 9929 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (73, 1)]) (.cons p2 (.cons p17 (.cons p73 .nil))) (by decide +kernel)
private theorem p2621257 : Nat.Prime 2621257 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (9929, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9929 .nil)))) (by decide +kernel)
private theorem p2327676217 : Nat.Prime 2327676217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (2621257, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p2621257 .nil)))) (by decide +kernel)
private theorem p321947 : Nat.Prime 321947 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (557, 1)]) (.cons p2 (.cons p17 (.cons p557 .nil))) (by decide +kernel)
private theorem p2327676811 : Nat.Prime 2327676811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (241, 1), (321947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 (.cons p321947 .nil))))) (by decide +kernel)
private theorem row12060 : Covered 12060 12061 :=
  one (certified_pair (j:=12060) (d:=297) p2327676217 p2327676811 (by decide +kernel))
private theorem p2328062417 : Nat.Prime 2328062417 :=
  certified_prime (a:=5) (f:=[(2, 4), (17, 1), (2473, 1), (3461, 1)]) (.cons p2 (.cons p17 (.cons p2473 (.cons p3461 .nil)))) (by decide +kernel)
private theorem p2151629 : Nat.Prime 2151629 :=
  certified_prime (a:=2) (f:=[(2, 2), (167, 1), (3221, 1)]) (.cons p2 (.cons p167 (.cons p3221 .nil))) (by decide +kernel)
private theorem p2328062579 : Nat.Prime 2328062579 :=
  certified_prime (a:=2) (f:=[(2, 1), (541, 1), (2151629, 1)]) (.cons p2 (.cons p541 (.cons p2151629 .nil))) (by decide +kernel)
private theorem row12061 : Covered 12061 12062 :=
  one (certified_pair (j:=12061) (d:=81) p2328062417 p2328062579 (by decide +kernel))
private theorem p111409 : Nat.Prime 111409 :=
  certified_prime (a:=31) (f:=[(2, 4), (3, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p211 .nil)))) (by decide +kernel)
private theorem p21167711 : Nat.Prime 21167711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (111409, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p111409 .nil)))) (by decide +kernel)
private theorem p2328448211 : Nat.Prime 2328448211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (21167711, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p21167711 .nil)))) (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p28429 : Nat.Prime 28429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p103 .nil)))) (by decide +kernel)
private theorem p2328448817 : Nat.Prime 2328448817 :=
  certified_prime (a:=3) (f:=[(2, 4), (5119, 1), (28429, 1)]) (.cons p2 (.cons p5119 (.cons p28429 .nil))) (by decide +kernel)
private theorem row12062 : Covered 12062 12063 :=
  one (certified_pair (j:=12062) (d:=303) p2328448211 p2328448817 (by decide +kernel))
private theorem p2328833137 : Nat.Prime 2328833137 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (151, 1), (197, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 (.cons p197 (.cons p233 .nil)))))) (by decide +kernel)
private theorem p15671 : Nat.Prime 15671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1567, 1)]) (.cons p2 (.cons p5 (.cons p1567 .nil))) (by decide +kernel)
private theorem p129379777 : Nat.Prime 129379777 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (43, 1), (15671, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p15671 .nil)))) (by decide +kernel)
private theorem p2328835987 : Nat.Prime 2328835987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (129379777, 1)]) (.cons p2 (.cons p3 (.cons p129379777 .nil))) (by decide +kernel)
private theorem row12063 : Covered 12063 12064 :=
  one (certified_pair (j:=12063) (d:=1425) p2328833137 p2328835987 (by decide +kernel))
private theorem p136531 : Nat.Prime 136531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1365311 : Nat.Prime 1365311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (136531, 1)]) (.cons p2 (.cons p5 (.cons p136531 .nil))) (by decide +kernel)
private theorem p2329220567 : Nat.Prime 2329220567 :=
  certified_prime (a:=5) (f:=[(2, 1), (853, 1), (1365311, 1)]) (.cons p2 (.cons p853 (.cons p1365311 .nil))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p30647641 : Nat.Prime 30647641 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (127, 1), (2011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p2011 .nil))))) (by decide +kernel)
private theorem p2329220717 : Nat.Prime 2329220717 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (30647641, 1)]) (.cons p2 (.cons p19 (.cons p30647641 .nil))) (by decide +kernel)
private theorem row12064 : Covered 12064 12065 :=
  one (certified_pair (j:=12064) (d:=75) p2329220567 p2329220717 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p13679 : Nat.Prime 13679 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (977, 1)]) (.cons p2 (.cons p7 (.cons p977 .nil))) (by decide +kernel)
private theorem p164149 : Nat.Prime 164149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13679, 1)]) (.cons p2 (.cons p3 (.cons p13679 .nil))) (by decide +kernel)
private theorem p656597 : Nat.Prime 656597 :=
  certified_prime (a:=2) (f:=[(2, 2), (164149, 1)]) (.cons p2 (.cons p164149 .nil)) (by decide +kernel)
private theorem p2329606157 : Nat.Prime 2329606157 :=
  certified_prime (a:=2) (f:=[(2, 2), (887, 1), (656597, 1)]) (.cons p2 (.cons p887 (.cons p656597 .nil))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2329607351 : Nat.Prime 2329607351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (1123, 1), (5927, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1123 (.cons p5927 .nil))))) (by decide +kernel)
private theorem row12065 : Covered 12065 12066 :=
  one (certified_pair (j:=12065) (d:=597) p2329606157 p2329607351 (by decide +kernel))
private theorem p2329992799 : Nat.Prime 2329992799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (419, 1), (4271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p419 (.cons p4271 .nil)))))) (by decide +kernel)
private theorem p13619 : Nat.Prime 13619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p11 (.cons p619 .nil))) (by decide +kernel)
private theorem p2329992997 : Nat.Prime 2329992997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (53, 1), (269, 1), (13619, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p269 (.cons p13619 .nil))))) (by decide +kernel)
private theorem row12066 : Covered 12066 12067 :=
  one (certified_pair (j:=12066) (d:=99) p2329992799 p2329992997 (by decide +kernel))
private theorem p6857 : Nat.Prime 6857 :=
  certified_prime (a:=3) (f:=[(2, 3), (857, 1)]) (.cons p2 (.cons p857 .nil)) (by decide +kernel)
private theorem p2330378879 : Nat.Prime 2330378879 :=
  certified_prime (a:=11) (f:=[(2, 1), (251, 1), (677, 1), (6857, 1)]) (.cons p2 (.cons p251 (.cons p677 (.cons p6857 .nil)))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p396323 : Nat.Prime 396323 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (2791, 1)]) (.cons p2 (.cons p71 (.cons p2791 .nil))) (by decide +kernel)
private theorem p83227831 : Nat.Prime 83227831 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (396323, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p396323 .nil))))) (by decide +kernel)
private theorem p2330379269 : Nat.Prime 2330379269 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (83227831, 1)]) (.cons p2 (.cons p7 (.cons p83227831 .nil))) (by decide +kernel)
private theorem row12067 : Covered 12067 12068 :=
  one (certified_pair (j:=12067) (d:=195) p2330378879 p2330379269 (by decide +kernel))
private theorem p5826913 : Nat.Prime 5826913 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (13, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p2330765201 : Nat.Prime 2330765201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (5826913, 1)]) (.cons p2 (.cons p5 (.cons p5826913 .nil))) (by decide +kernel)
private theorem p54577 : Nat.Prime 54577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p2330765363 : Nat.Prime 2330765363 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (163, 1), (54577, 1)]) (.cons p2 (.cons p131 (.cons p163 (.cons p54577 .nil)))) (by decide +kernel)
private theorem row12068 : Covered 12068 12069 :=
  one (certified_pair (j:=12068) (d:=81) p2330765201 p2330765363 (by decide +kernel))
private theorem p2331151447 : Nat.Prime 2331151447 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (83, 1), (397, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 (.cons p397 (.cons p907 .nil)))))) (by decide +kernel)
private theorem p8923 : Nat.Prime 8923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p1487 .nil))) (by decide +kernel)
private theorem p2331151597 : Nat.Prime 2331151597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (41, 1), (59, 1), (8923, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p59 (.cons p8923 .nil))))) (by decide +kernel)
private theorem row12069 : Covered 12069 12070 :=
  one (certified_pair (j:=12069) (d:=75) p2331151447 p2331151597 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p11681 : Nat.Prime 11681 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p233621 : Nat.Prime 233621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11681, 1)]) (.cons p2 (.cons p5 (.cons p11681 .nil))) (by decide +kernel)
private theorem p2331537581 : Nat.Prime 2331537581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (499, 1), (233621, 1)]) (.cons p2 (.cons p5 (.cons p499 (.cons p233621 .nil)))) (by decide +kernel)
private theorem p8389 : Nat.Prime 8389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p166538429 : Nat.Prime 166538429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (709, 1), (8389, 1)]) (.cons p2 (.cons p7 (.cons p709 (.cons p8389 .nil)))) (by decide +kernel)
private theorem p2331538007 : Nat.Prime 2331538007 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (166538429, 1)]) (.cons p2 (.cons p7 (.cons p166538429 .nil))) (by decide +kernel)
private theorem row12070 : Covered 12070 12071 :=
  one (certified_pair (j:=12070) (d:=213) p2331537581 p2331538007 (by decide +kernel))
private theorem p267791 : Nat.Prime 267791 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (61, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p439 .nil)))) (by decide +kernel)
private theorem p2331924029 : Nat.Prime 2331924029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (311, 1), (267791, 1)]) (.cons p2 (.cons p7 (.cons p311 (.cons p267791 .nil)))) (by decide +kernel)
private theorem p135893 : Nat.Prime 135893 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (641, 1)]) (.cons p2 (.cons p53 (.cons p641 .nil))) (by decide +kernel)
private theorem p8153581 : Nat.Prime 8153581 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (5, 1), (135893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p135893 .nil)))) (by decide +kernel)
private theorem p2331924167 : Nat.Prime 2331924167 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (8153581, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p8153581 .nil)))) (by decide +kernel)
private theorem row12071 : Covered 12071 12072 :=
  one (certified_pair (j:=12071) (d:=69) p2331924029 p2331924167 (by decide +kernel))
private theorem p163327 : Nat.Prime 163327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (163, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p167 .nil)))) (by decide +kernel)
private theorem p2332309561 : Nat.Prime 2332309561 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (17, 1), (163327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p163327 .nil)))))) (by decide +kernel)
private theorem p49261 : Nat.Prime 49261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p821 .nil)))) (by decide +kernel)
private theorem p2332311307 : Nat.Prime 2332311307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (607, 1), (49261, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p607 (.cons p49261 .nil))))) (by decide +kernel)
private theorem row12072 : Covered 12072 12073 :=
  one (certified_pair (j:=12072) (d:=873) p2332309561 p2332311307 (by decide +kernel))
private theorem p6299 : Nat.Prime 6299 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p47 (.cons p67 .nil))) (by decide +kernel)
private theorem p2332696073 : Nat.Prime 2332696073 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (389, 1), (6299, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p389 (.cons p6299 .nil))))) (by decide +kernel)
private theorem p2429893 : Nat.Prime 2429893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (149, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p151 .nil)))) (by decide +kernel)
private theorem p9719573 : Nat.Prime 9719573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2429893, 1)]) (.cons p2 (.cons p2429893 .nil)) (by decide +kernel)
private theorem p233269753 : Nat.Prime 233269753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (9719573, 1)]) (.cons p2 (.cons p3 (.cons p9719573 .nil))) (by decide +kernel)
private theorem p2332697531 : Nat.Prime 2332697531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (233269753, 1)]) (.cons p2 (.cons p5 (.cons p233269753 .nil))) (by decide +kernel)
private theorem row12073 : Covered 12073 12074 :=
  one (certified_pair (j:=12073) (d:=729) p2332696073 p2332697531 (by decide +kernel))
private theorem p405049 : Nat.Prime 405049 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (7, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2411 .nil)))) (by decide +kernel)
private theorem p48605881 : Nat.Prime 48605881 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 1), (5, 1), (405049, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p405049 .nil)))) (by decide +kernel)
private theorem p583270573 : Nat.Prime 583270573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (48605881, 1)]) (.cons p2 (.cons p3 (.cons p48605881 .nil))) (by decide +kernel)
private theorem p2333082293 : Nat.Prime 2333082293 :=
  certified_prime (a:=2) (f:=[(2, 2), (583270573, 1)]) (.cons p2 (.cons p583270573 .nil)) (by decide +kernel)
private theorem p2333084111 : Nat.Prime 2333084111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (43, 1), (653, 1), (1187, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p653 (.cons p1187 .nil)))))) (by decide +kernel)
private theorem row12074 : Covered 12074 12075 :=
  one (certified_pair (j:=12074) (d:=909) p2333082293 p2333084111 (by decide +kernel))
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1254553 : Nat.Prime 1254553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (4021, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4021 .nil)))) (by decide +kernel)
private theorem p2333468581 : Nat.Prime 2333468581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (1254553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1254553 .nil))))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p595577 : Nat.Prime 595577 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (683, 1)]) (.cons p2 (.cons p109 (.cons p683 .nil))) (by decide +kernel)
private theorem p2333470687 : Nat.Prime 2333470687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (653, 1), (595577, 1)]) (.cons p2 (.cons p3 (.cons p653 (.cons p595577 .nil)))) (by decide +kernel)
private theorem row12075 : Covered 12075 12076 :=
  one (certified_pair (j:=12075) (d:=1053) p2333468581 p2333470687 (by decide +kernel))
private theorem p747073 : Nat.Prime 747073 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (1297, 1)]) (.cons p2 (.cons p3 (.cons p1297 .nil))) (by decide +kernel)
private theorem p2333856053 : Nat.Prime 2333856053 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (71, 1), (747073, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p747073 .nil)))) (by decide +kernel)
private theorem p2333856143 : Nat.Prime 2333856143 :=
  certified_prime (a:=10) (f:=[(2, 1), (29, 1), (31, 1), (1031, 1), (1259, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p1031 (.cons p1259 .nil))))) (by decide +kernel)
private theorem row12076 : Covered 12076 12077 :=
  one (certified_pair (j:=12076) (d:=45) p2333856053 p2333856143 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p506563 : Nat.Prime 506563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (1723, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p36472537 : Nat.Prime 36472537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (506563, 1)]) (.cons p2 (.cons p3 (.cons p506563 .nil))) (by decide +kernel)
private theorem p2334242369 : Nat.Prime 2334242369 :=
  certified_prime (a:=3) (f:=[(2, 6), (36472537, 1)]) (.cons p2 (.cons p36472537 .nil)) (by decide +kernel)
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p1167121409 : Nat.Prime 1167121409 :=
  certified_prime (a:=3) (f:=[(2, 10), (227, 1), (5021, 1)]) (.cons p2 (.cons p227 (.cons p5021 .nil))) (by decide +kernel)
private theorem p2334242819 : Nat.Prime 2334242819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1167121409, 1)]) (.cons p2 (.cons p1167121409 .nil)) (by decide +kernel)
private theorem row12077 : Covered 12077 12078 :=
  one (certified_pair (j:=12077) (d:=225) p2334242369 p2334242819 (by decide +kernel))
private theorem p56663 : Nat.Prime 56663 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (691, 1)]) (.cons p2 (.cons p41 (.cons p691 .nil))) (by decide +kernel)
private theorem p2334628927 : Nat.Prime 2334628927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (109, 1), (56663, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p56663 .nil))))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p1531909 : Nat.Prime 1531909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (6079, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6079 .nil)))) (by decide +kernel)
private theorem p2334629317 : Nat.Prime 2334629317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (127, 1), (1531909, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p1531909 .nil)))) (by decide +kernel)
private theorem row12078 : Covered 12078 12079 :=
  one (certified_pair (j:=12078) (d:=195) p2334628927 p2334629317 (by decide +kernel))
private theorem p67993 : Nat.Prime 67993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p2833 .nil))) (by decide +kernel)
private theorem p2335015607 : Nat.Prime 2335015607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (223, 1), (67993, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p223 (.cons p67993 .nil))))) (by decide +kernel)
private theorem p798569 : Nat.Prime 798569 :=
  certified_prime (a:=3) (f:=[(2, 3), (173, 1), (577, 1)]) (.cons p2 (.cons p173 (.cons p577 .nil))) (by decide +kernel)
private theorem p2335015757 : Nat.Prime 2335015757 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (43, 1), (798569, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p798569 .nil)))) (by decide +kernel)
private theorem row12079 : Covered 12079 12080 :=
  one (certified_pair (j:=12079) (d:=75) p2335015607 p2335015757 (by decide +kernel))
private theorem p689723 : Nat.Prime 689723 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (107, 1), (293, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p293 .nil)))) (by decide +kernel)
private theorem p2335402079 : Nat.Prime 2335402079 :=
  certified_prime (a:=19) (f:=[(2, 1), (1693, 1), (689723, 1)]) (.cons p2 (.cons p1693 (.cons p689723 .nil))) (by decide +kernel)
private theorem p40627 : Nat.Prime 40627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2335402469 : Nat.Prime 2335402469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2053, 1), (40627, 1)]) (.cons p2 (.cons p7 (.cons p2053 (.cons p40627 .nil)))) (by decide +kernel)
private theorem row12080 : Covered 12080 12081 :=
  one (certified_pair (j:=12080) (d:=195) p2335402079 p2335402469 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4861 : Nat.Prime 4861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p389298047 : Nat.Prime 389298047 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (1741, 1), (4861, 1)]) (.cons p2 (.cons p23 (.cons p1741 (.cons p4861 .nil)))) (by decide +kernel)
private theorem p2335788283 : Nat.Prime 2335788283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (389298047, 1)]) (.cons p2 (.cons p3 (.cons p389298047 .nil))) (by decide +kernel)
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p4634503 : Nat.Prime 4634503 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (229, 1), (3373, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p3373 .nil)))) (by decide +kernel)
private theorem p2335789513 : Nat.Prime 2335789513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (4634503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4634503 .nil)))) (by decide +kernel)
private theorem row12081 : Covered 12081 12082 :=
  one (certified_pair (j:=12081) (d:=615) p2335788283 p2335789513 (by decide +kernel))
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p8123 : Nat.Prime 8123 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p31 (.cons p131 .nil))) (by decide +kernel)
private theorem p2336174801 : Nat.Prime 2336174801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (719, 1), (8123, 1)]) (.cons p2 (.cons p5 (.cons p719 (.cons p8123 .nil)))) (by decide +kernel)
private theorem p4637 : Nat.Prime 4637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p61 .nil))) (by decide +kernel)
private theorem p37680263 : Nat.Prime 37680263 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (239, 1), (4637, 1)]) (.cons p2 (.cons p17 (.cons p239 (.cons p4637 .nil)))) (by decide +kernel)
private theorem p2336176307 : Nat.Prime 2336176307 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (37680263, 1)]) (.cons p2 (.cons p31 (.cons p37680263 .nil))) (by decide +kernel)
private theorem row12082 : Covered 12082 12083 :=
  one (certified_pair (j:=12082) (d:=753) p2336174801 p2336176307 (by decide +kernel))
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p91673 : Nat.Prime 91673 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1637, 1)]) (.cons p2 (.cons p7 (.cons p1637 .nil))) (by decide +kernel)
private theorem p4950343 : Nat.Prime 4950343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (91673, 1)]) (.cons p2 (.cons p3 (.cons p91673 .nil))) (by decide +kernel)
private theorem p2336561897 : Nat.Prime 2336561897 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (4950343, 1)]) (.cons p2 (.cons p59 (.cons p4950343 .nil))) (by decide +kernel)
private theorem p630481 : Nat.Prime 630481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (37, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p71 .nil))))) (by decide +kernel)
private theorem p2336562587 : Nat.Prime 2336562587 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (109, 1), (630481, 1)]) (.cons p2 (.cons p17 (.cons p109 (.cons p630481 .nil)))) (by decide +kernel)
private theorem row12083 : Covered 12083 12084 :=
  one (certified_pair (j:=12083) (d:=345) p2336561897 p2336562587 (by decide +kernel))
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2336948623 : Nat.Prime 2336948623 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (17, 1), (2447, 1), (3121, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2447 (.cons p3121 .nil))))) (by decide +kernel)
private theorem p1112833 : Nat.Prime 1112833 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2336949301 : Nat.Prime 2336949301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (1112833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1112833 .nil))))) (by decide +kernel)
private theorem row12084 : Covered 12084 12085 :=
  one (certified_pair (j:=12084) (d:=339) p2336948623 p2336949301 (by decide +kernel))
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p2337334421 : Nat.Prime 2337334421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (1423, 1), (4831, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1423 (.cons p4831 .nil))))) (by decide +kernel)
private theorem p24151 : Nat.Prime 24151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p724531 : Nat.Prime 724531 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (24151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24151 .nil)))) (by decide +kernel)
private theorem p2337337007 : Nat.Prime 2337337007 :=
  certified_prime (a:=5) (f:=[(2, 1), (1613, 1), (724531, 1)]) (.cons p2 (.cons p1613 (.cons p724531 .nil))) (by decide +kernel)
private theorem row12085 : Covered 12085 12086 :=
  one (certified_pair (j:=12085) (d:=1293) p2337334421 p2337337007 (by decide +kernel))
private theorem p8531833 : Nat.Prime 8531833 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (433, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p433 (.cons p821 .nil)))) (by decide +kernel)
private theorem p2337722243 : Nat.Prime 2337722243 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (8531833, 1)]) (.cons p2 (.cons p137 (.cons p8531833 .nil))) (by decide +kernel)
private theorem p123401 : Nat.Prime 123401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (617, 1)]) (.cons p2 (.cons p5 (.cons p617 .nil))) (by decide +kernel)
private theorem p246803 : Nat.Prime 246803 :=
  certified_prime (a:=2) (f:=[(2, 1), (123401, 1)]) (.cons p2 (.cons p123401 .nil)) (by decide +kernel)
private theorem p493607 : Nat.Prime 493607 :=
  certified_prime (a:=5) (f:=[(2, 1), (246803, 1)]) (.cons p2 (.cons p246803 .nil)) (by decide +kernel)
private theorem p2337722753 : Nat.Prime 2337722753 :=
  certified_prime (a:=3) (f:=[(2, 7), (37, 1), (493607, 1)]) (.cons p2 (.cons p37 (.cons p493607 .nil))) (by decide +kernel)
private theorem row12086 : Covered 12086 12087 :=
  one (certified_pair (j:=12086) (d:=255) p2337722243 p2337722753 (by decide +kernel))
private theorem p497047 : Nat.Prime 497047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p443 .nil))))) (by decide +kernel)
private theorem p2338109089 : Nat.Prime 2338109089 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 2), (497047, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p497047 .nil)))) (by decide +kernel)
private theorem p34129 : Nat.Prime 34129 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p389684923 : Nat.Prime 389684923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (173, 1), (34129, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p173 (.cons p34129 .nil))))) (by decide +kernel)
private theorem p2338109539 : Nat.Prime 2338109539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (389684923, 1)]) (.cons p2 (.cons p3 (.cons p389684923 .nil))) (by decide +kernel)
private theorem row12087 : Covered 12087 12088 :=
  one (certified_pair (j:=12087) (d:=225) p2338109089 p2338109539 (by decide +kernel))
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p429397 : Nat.Prime 429397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (3253, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3253 .nil)))) (by decide +kernel)
private theorem p2338496063 : Nat.Prime 2338496063 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (389, 1), (429397, 1)]) (.cons p2 (.cons p7 (.cons p389 (.cons p429397 .nil)))) (by decide +kernel)
private theorem p253633 : Nat.Prime 253633 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p2338496261 : Nat.Prime 2338496261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (461, 1), (253633, 1)]) (.cons p2 (.cons p5 (.cons p461 (.cons p253633 .nil)))) (by decide +kernel)
private theorem row12088 : Covered 12088 12089 :=
  one (certified_pair (j:=12088) (d:=99) p2338496063 p2338496261 (by decide +kernel))
private theorem p62327 : Nat.Prime 62327 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (2833, 1)]) (.cons p2 (.cons p11 (.cons p2833 .nil))) (by decide +kernel)
private theorem p2338883003 : Nat.Prime 2338883003 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (647, 1), (62327, 1)]) (.cons p2 (.cons p29 (.cons p647 (.cons p62327 .nil)))) (by decide +kernel)
private theorem p58472077 : Nat.Prime 58472077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (31, 1), (107, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p107 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p2338883081 : Nat.Prime 2338883081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (58472077, 1)]) (.cons p2 (.cons p5 (.cons p58472077 .nil))) (by decide +kernel)
private theorem row12089 : Covered 12089 12090 :=
  one (certified_pair (j:=12089) (d:=39) p2338883003 p2338883081 (by decide +kernel))
private theorem p13249 : Nat.Prime 13249 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2339269939 : Nat.Prime 2339269939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (577, 1), (13249, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p577 (.cons p13249 .nil))))) (by decide +kernel)
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p2339269969 : Nat.Prime 2339269969 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (61, 1), (6007, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p61 (.cons p6007 .nil)))))) (by decide +kernel)
private theorem row12090 : Covered 12090 12091 :=
  one (certified_pair (j:=12090) (d:=15) p2339269939 p2339269969 (by decide +kernel))
private theorem p224449 : Nat.Prime 224449 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p167 .nil)))) (by decide +kernel)
private theorem p1169828189 : Nat.Prime 1169828189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1303, 1), (224449, 1)]) (.cons p2 (.cons p1303 (.cons p224449 .nil))) (by decide +kernel)
private theorem p2339656379 : Nat.Prime 2339656379 :=
  certified_prime (a:=2) (f:=[(2, 1), (1169828189, 1)]) (.cons p2 (.cons p1169828189 .nil)) (by decide +kernel)
private theorem p1099463 : Nat.Prime 1099463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (13, 1), (863, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p863 .nil)))) (by decide +kernel)
private theorem p15392483 : Nat.Prime 15392483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1099463, 1)]) (.cons p2 (.cons p7 (.cons p1099463 .nil))) (by decide +kernel)
private theorem p2339657417 : Nat.Prime 2339657417 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (15392483, 1)]) (.cons p2 (.cons p19 (.cons p15392483 .nil))) (by decide +kernel)
private theorem row12091 : Covered 12091 12092 :=
  one (certified_pair (j:=12091) (d:=519) p2339656379 p2339657417 (by decide +kernel))
private theorem p17417 : Nat.Prime 17417 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (311, 1)]) (.cons p2 (.cons p7 (.cons p311 .nil))) (by decide +kernel)
private theorem p2340043619 : Nat.Prime 2340043619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (197, 1), (17417, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p197 (.cons p17417 .nil))))) (by decide +kernel)
private theorem p19433 : Nat.Prime 19433 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p347 .nil))) (by decide +kernel)
private theorem p2340044129 : Nat.Prime 2340044129 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1), (71, 1), (19433, 1)]) (.cons p2 (.cons p53 (.cons p71 (.cons p19433 .nil)))) (by decide +kernel)
private theorem row12092 : Covered 12092 12093 :=
  one (certified_pair (j:=12092) (d:=255) p2340043619 p2340044129 (by decide +kernel))
private theorem p1368673 : Nat.Prime 1368673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (53, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p269 .nil)))) (by decide +kernel)
private theorem p2340430831 : Nat.Prime 2340430831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (1368673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1368673 .nil))))) (by decide +kernel)
private theorem p2340430933 : Nat.Prime 2340430933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (31, 2), (79, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p79 (.cons p367 .nil)))))) (by decide +kernel)
private theorem row12093 : Covered 12093 12094 :=
  one (certified_pair (j:=12093) (d:=51) p2340430831 p2340430933 (by decide +kernel))
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p23813 : Nat.Prime 23813 :=
  certified_prime (a:=2) (f:=[(2, 2), (5953, 1)]) (.cons p2 (.cons p5953 .nil)) (by decide +kernel)
private theorem p2340817901 : Nat.Prime 2340817901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (983, 1), (23813, 1)]) (.cons p2 (.cons p5 (.cons p983 (.cons p23813 .nil)))) (by decide +kernel)
private theorem p18097 : Nat.Prime 18097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p325747 : Nat.Prime 325747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (18097, 1)]) (.cons p2 (.cons p3 (.cons p18097 .nil))) (by decide +kernel)
private theorem p2340817943 : Nat.Prime 2340817943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3593, 1), (325747, 1)]) (.cons p2 (.cons p3593 (.cons p325747 .nil))) (by decide +kernel)
private theorem row12094 : Covered 12094 12095 :=
  one (certified_pair (j:=12094) (d:=21) p2340817901 p2340817943 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p29265059 : Nat.Prime 29265059 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (881, 1), (977, 1)]) (.cons p2 (.cons p17 (.cons p881 (.cons p977 .nil)))) (by decide +kernel)
private theorem p2341204721 : Nat.Prime 2341204721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (29265059, 1)]) (.cons p2 (.cons p5 (.cons p29265059 .nil))) (by decide +kernel)
private theorem p2341205267 : Nat.Prime 2341205267 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (47, 1), (617, 1), (1091, 1)]) (.cons p2 (.cons p37 (.cons p47 (.cons p617 (.cons p1091 .nil))))) (by decide +kernel)
private theorem row12095 : Covered 12095 12096 :=
  one (certified_pair (j:=12095) (d:=273) p2341204721 p2341205267 (by decide +kernel))
private theorem p25561 : Nat.Prime 25561 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2341592089 : Nat.Prime 2341592089 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (11, 1), (347, 1), (25561, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p347 (.cons p25561 .nil))))) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2341592107 : Nat.Prime 2341592107 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (2137, 1), (3727, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2137 (.cons p3727 .nil))))) (by decide +kernel)
private theorem row12096 : Covered 12096 12097 :=
  one (certified_pair (j:=12096) (d:=9) p2341592089 p2341592107 (by decide +kernel))
private theorem p41203 : Nat.Prime 41203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p20189471 : Nat.Prime 20189471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 2), (41203, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41203 .nil)))) (by decide +kernel)
private theorem p2341978637 : Nat.Prime 2341978637 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (20189471, 1)]) (.cons p2 (.cons p29 (.cons p20189471 .nil))) (by decide +kernel)
private theorem p10182521 : Nat.Prime 10182521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (277, 1), (919, 1)]) (.cons p2 (.cons p5 (.cons p277 (.cons p919 .nil)))) (by decide +kernel)
private theorem p2341979831 : Nat.Prime 2341979831 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (23, 1), (10182521, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p10182521 .nil)))) (by decide +kernel)
private theorem row12097 : Covered 12097 12098 :=
  one (certified_pair (j:=12097) (d:=597) p2341978637 p2341979831 (by decide +kernel))
private theorem p370159 : Nat.Prime 370159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p191 .nil))))) (by decide +kernel)
private theorem p2342366153 : Nat.Prime 2342366153 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1), (370159, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p370159 .nil)))) (by decide +kernel)
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p2342366651 : Nat.Prime 2342366651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (631, 1), (5711, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p631 (.cons p5711 .nil))))) (by decide +kernel)
private theorem row12098 : Covered 12098 12099 :=
  one (certified_pair (j:=12098) (d:=249) p2342366153 p2342366651 (by decide +kernel))
private theorem p227011 : Nat.Prime 227011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p2342753521 : Nat.Prime 2342753521 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (43, 1), (227011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p227011 .nil))))) (by decide +kernel)
private theorem p125107 : Nat.Prime 125107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p719 .nil)))) (by decide +kernel)
private theorem p2342753683 : Nat.Prime 2342753683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3121, 1), (125107, 1)]) (.cons p2 (.cons p3 (.cons p3121 (.cons p125107 .nil)))) (by decide +kernel)
private theorem row12099 : Covered 12099 12100 :=
  one (certified_pair (j:=12099) (d:=81) p2342753521 p2342753683 (by decide +kernel))
private theorem p549517 : Nat.Prime 549517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p181 .nil))))) (by decide +kernel)
private theorem p2343140489 : Nat.Prime 2343140489 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (41, 1), (549517, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p549517 .nil)))) (by decide +kernel)
private theorem p36599 : Nat.Prime 36599 :=
  certified_prime (a:=19) (f:=[(2, 1), (29, 1), (631, 1)]) (.cons p2 (.cons p29 (.cons p631 .nil))) (by decide +kernel)
private theorem p2343141179 : Nat.Prime 2343141179 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (269, 1), (36599, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p269 (.cons p36599 .nil))))) (by decide +kernel)
private theorem row12100 : Covered 12100 12101 :=
  one (certified_pair (j:=12100) (d:=345) p2343140489 p2343141179 (by decide +kernel))
private theorem p15559 : Nat.Prime 15559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p2593 .nil))) (by decide +kernel)
private theorem p2343527699 : Nat.Prime 2343527699 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (593, 1), (15559, 1)]) (.cons p2 (.cons p127 (.cons p593 (.cons p15559 .nil)))) (by decide +kernel)
private theorem p9403 : Nat.Prime 9403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p1567 .nil))) (by decide +kernel)
private theorem p2343528497 : Nat.Prime 2343528497 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (421, 1), (9403, 1)]) (.cons p2 (.cons p37 (.cons p421 (.cons p9403 .nil)))) (by decide +kernel)
private theorem row12101 : Covered 12101 12102 :=
  one (certified_pair (j:=12101) (d:=399) p2343527699 p2343528497 (by decide +kernel))
private theorem p6353 : Nat.Prime 6353 :=
  certified_prime (a:=3) (f:=[(2, 4), (397, 1)]) (.cons p2 (.cons p397 .nil)) (by decide +kernel)
private theorem p2343913939 : Nat.Prime 2343913939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (103, 1), (199, 1), (6353, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p199 (.cons p6353 .nil))))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p14503 : Nat.Prime 14503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p2343916849 : Nat.Prime 2343916849 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (37, 1), (14503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p37 (.cons p14503 .nil)))))) (by decide +kernel)
private theorem row12102 : Covered 12102 12103 :=
  one (certified_pair (j:=12102) (d:=1455) p2343913939 p2343916849 (by decide +kernel))
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2344302437 : Nat.Prime 2344302437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (73, 1), (241, 1), (4759, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p241 (.cons p4759 .nil))))) (by decide +kernel)
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p180331 : Nat.Prime 180331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (6011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6011 .nil)))) (by decide +kernel)
private theorem p586075751 : Nat.Prime 586075751 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 3), (13, 1), (180331, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p180331 .nil)))) (by decide +kernel)
private theorem p1172151503 : Nat.Prime 1172151503 :=
  certified_prime (a:=5) (f:=[(2, 1), (586075751, 1)]) (.cons p2 (.cons p586075751 .nil)) (by decide +kernel)
private theorem p2344303007 : Nat.Prime 2344303007 :=
  certified_prime (a:=5) (f:=[(2, 1), (1172151503, 1)]) (.cons p2 (.cons p1172151503 .nil)) (by decide +kernel)
private theorem row12103 : Covered 12103 12104 :=
  one (certified_pair (j:=12103) (d:=285) p2344302437 p2344303007 (by decide +kernel))
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p2344690067 : Nat.Prime 2344690067 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (3041, 1), (5281, 1)]) (.cons p2 (.cons p73 (.cons p3041 (.cons p5281 .nil)))) (by decide +kernel)
private theorem p20934733 : Nat.Prime 20934733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (19, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p1009 .nil)))))) (by decide +kernel)
private theorem p2344690097 : Nat.Prime 2344690097 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (20934733, 1)]) (.cons p2 (.cons p7 (.cons p20934733 .nil))) (by decide +kernel)
private theorem row12104 : Covered 12104 12105 :=
  one (certified_pair (j:=12104) (d:=15) p2344690067 p2344690097 (by decide +kernel))
private theorem p690541 : Nat.Prime 690541 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p677 .nil))))) (by decide +kernel)
private theorem p2345077237 : Nat.Prime 2345077237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (283, 1), (690541, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p690541 .nil)))) (by decide +kernel)
private theorem p8685473 : Nat.Prime 8685473 :=
  certified_prime (a:=3) (f:=[(2, 5), (269, 1), (1009, 1)]) (.cons p2 (.cons p269 (.cons p1009 .nil))) (by decide +kernel)
private theorem p2345077711 : Nat.Prime 2345077711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (8685473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8685473 .nil)))) (by decide +kernel)
private theorem row12105 : Covered 12105 12106 :=
  one (certified_pair (j:=12105) (d:=237) p2345077237 p2345077711 (by decide +kernel))
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p41669 : Nat.Prime 41669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (947, 1)]) (.cons p2 (.cons p11 (.cons p947 .nil))) (by decide +kernel)
private theorem p2345464673 : Nat.Prime 2345464673 :=
  certified_prime (a:=3) (f:=[(2, 5), (1759, 1), (41669, 1)]) (.cons p2 (.cons p1759 (.cons p41669 .nil))) (by decide +kernel)
private theorem p1171561 : Nat.Prime 1171561 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p751 .nil))))) (by decide +kernel)
private theorem p2345465123 : Nat.Prime 2345465123 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (1171561, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p1171561 .nil))))) (by decide +kernel)
private theorem row12106 : Covered 12106 12107 :=
  one (certified_pair (j:=12106) (d:=225) p2345464673 p2345465123 (by decide +kernel))
private theorem p47387 : Nat.Prime 47387 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p379097 : Nat.Prime 379097 :=
  certified_prime (a:=3) (f:=[(2, 3), (47387, 1)]) (.cons p2 (.cons p47387 .nil)) (by decide +kernel)
private theorem p2345852237 : Nat.Prime 2345852237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (17, 1), (379097, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p379097 .nil))))) (by decide +kernel)
private theorem p18045019 : Nat.Prime 18045019 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1), (29, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p167 .nil))))) (by decide +kernel)
private theorem p2345852471 : Nat.Prime 2345852471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (18045019, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p18045019 .nil)))) (by decide +kernel)
private theorem row12107 : Covered 12107 12108 :=
  one (certified_pair (j:=12107) (d:=117) p2345852237 p2345852471 (by decide +kernel))
private theorem p162527 : Nat.Prime 162527 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p47 .nil))))) (by decide +kernel)
private theorem p2346239773 : Nat.Prime 2346239773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (401, 1), (162527, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p162527 .nil)))) (by decide +kernel)
private theorem p7331 : Nat.Prime 7331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p733 .nil))) (by decide +kernel)
private theorem p87973 : Nat.Prime 87973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7331, 1)]) (.cons p2 (.cons p3 (.cons p7331 .nil))) (by decide +kernel)
private theorem p2346239911 : Nat.Prime 2346239911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (127, 1), (87973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p127 (.cons p87973 .nil)))))) (by decide +kernel)
private theorem row12108 : Covered 12108 12109 :=
  one (certified_pair (j:=12108) (d:=69) p2346239773 p2346239911 (by decide +kernel))
private theorem p4992821 : Nat.Prime 4992821 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (1877, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p1877 .nil))))) (by decide +kernel)
private theorem p2346625871 : Nat.Prime 2346625871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (47, 1), (4992821, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p4992821 .nil)))) (by decide +kernel)
private theorem p13781 : Nat.Prime 13781 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p13643191 : Nat.Prime 13643191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (13781, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13781 .nil))))) (by decide +kernel)
private theorem p2346628853 : Nat.Prime 2346628853 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (13643191, 1)]) (.cons p2 (.cons p43 (.cons p13643191 .nil))) (by decide +kernel)
private theorem row12109 : Covered 12109 12110 :=
  one (certified_pair (j:=12109) (d:=1491) p2346625871 p2346628853 (by decide +kernel))
private theorem p149969 : Nat.Prime 149969 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p2347014851 : Nat.Prime 2347014851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (313, 1), (149969, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p149969 .nil)))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p2347014977 : Nat.Prime 2347014977 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1), (467, 1), (4133, 1)]) (.cons p2 (.cons p19 (.cons p467 (.cons p4133 .nil)))) (by decide +kernel)
private theorem row12110 : Covered 12110 12111 :=
  one (certified_pair (j:=12110) (d:=63) p2347014851 p2347014977 (by decide +kernel))
private theorem p8783 : Nat.Prime 8783 :=
  certified_prime (a:=5) (f:=[(2, 1), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p105397 : Nat.Prime 105397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8783, 1)]) (.cons p2 (.cons p3 (.cons p8783 .nil))) (by decide +kernel)
private theorem p6113027 : Nat.Prime 6113027 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (105397, 1)]) (.cons p2 (.cons p29 (.cons p105397 .nil))) (by decide +kernel)
private theorem p48904217 : Nat.Prime 48904217 :=
  certified_prime (a:=3) (f:=[(2, 3), (6113027, 1)]) (.cons p2 (.cons p6113027 .nil)) (by decide +kernel)
private theorem p2347402417 : Nat.Prime 2347402417 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (48904217, 1)]) (.cons p2 (.cons p3 (.cons p48904217 .nil))) (by decide +kernel)
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p117877 : Nat.Prime 117877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p47 .nil))))) (by decide +kernel)
private theorem p2347402579 : Nat.Prime 2347402579 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (3319, 1), (117877, 1)]) (.cons p2 (.cons p3 (.cons p3319 (.cons p117877 .nil)))) (by decide +kernel)
private theorem row12111 : Covered 12111 12112 :=
  one (certified_pair (j:=12111) (d:=81) p2347402417 p2347402579 (by decide +kernel))
private theorem p10987 : Nat.Prime 10987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p1831 .nil))) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p26711 : Nat.Prime 26711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2671, 1)]) (.cons p2 (.cons p5 (.cons p2671 .nil))) (by decide +kernel)
private theorem p2347790057 : Nat.Prime 2347790057 :=
  certified_prime (a:=3) (f:=[(2, 3), (10987, 1), (26711, 1)]) (.cons p2 (.cons p10987 (.cons p26711 .nil))) (by decide +kernel)
private theorem p2347790171 : Nat.Prime 2347790171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (1777, 1), (12011, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1777 (.cons p12011 .nil))))) (by decide +kernel)
private theorem row12112 : Covered 12112 12113 :=
  one (certified_pair (j:=12112) (d:=57) p2347790057 p2347790171 (by decide +kernel))
private theorem p20023 : Nat.Prime 20023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2348177303 : Nat.Prime 2348177303 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1), (307, 1), (20023, 1)]) (.cons p2 (.cons p191 (.cons p307 (.cons p20023 .nil)))) (by decide +kernel)
private theorem p125303 : Nat.Prime 125303 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p47 .nil)))) (by decide +kernel)
private theorem p2348178221 : Nat.Prime 2348178221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (937, 1), (125303, 1)]) (.cons p2 (.cons p5 (.cons p937 (.cons p125303 .nil)))) (by decide +kernel)
private theorem row12113 : Covered 12113 12114 :=
  one (certified_pair (j:=12113) (d:=459) p2348177303 p2348178221 (by decide +kernel))
private theorem p2795911 : Nat.Prime 2795911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (67, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p67 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p27959111 : Nat.Prime 27959111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2795911, 1)]) (.cons p2 (.cons p5 (.cons p2795911 .nil))) (by decide +kernel)
private theorem p55918223 : Nat.Prime 55918223 :=
  certified_prime (a:=5) (f:=[(2, 1), (27959111, 1)]) (.cons p2 (.cons p27959111 .nil)) (by decide +kernel)
private theorem p2348565367 : Nat.Prime 2348565367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (55918223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p55918223 .nil)))) (by decide +kernel)
private theorem p27457 : Nat.Prime 27457 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p658969 : Nat.Prime 658969 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (27457, 1)]) (.cons p2 (.cons p3 (.cons p27457 .nil))) (by decide +kernel)
private theorem p2348565517 : Nat.Prime 2348565517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (11, 1), (658969, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p658969 .nil)))) (by decide +kernel)
private theorem row12114 : Covered 12114 12115 :=
  one (certified_pair (j:=12114) (d:=75) p2348565367 p2348565517 (by decide +kernel))
private theorem p1635761 : Nat.Prime 1635761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p127 .nil))))) (by decide +kernel)
private theorem p2348952797 : Nat.Prime 2348952797 :=
  certified_prime (a:=2) (f:=[(2, 2), (359, 1), (1635761, 1)]) (.cons p2 (.cons p359 (.cons p1635761 .nil))) (by decide +kernel)
private theorem p6348523 : Nat.Prime 6348523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (131, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p131 (.cons p197 .nil))))) (by decide +kernel)
private theorem p2348953511 : Nat.Prime 2348953511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (37, 1), (6348523, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p6348523 .nil)))) (by decide +kernel)
private theorem row12115 : Covered 12115 12116 :=
  one (certified_pair (j:=12115) (d:=357) p2348952797 p2348953511 (by decide +kernel))
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p15973 : Nat.Prime 15973 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 3)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2349340787 : Nat.Prime 2349340787 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (5657, 1), (15973, 1)]) (.cons p2 (.cons p13 (.cons p5657 (.cons p15973 .nil)))) (by decide +kernel)
private theorem p203653 : Nat.Prime 203653 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (5657, 1)]) (.cons p2 (.cons p3 (.cons p5657 .nil))) (by decide +kernel)
private theorem p2349341009 : Nat.Prime 2349341009 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (103, 1), (203653, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p203653 .nil)))) (by decide +kernel)
private theorem row12116 : Covered 12116 12117 :=
  one (certified_pair (j:=12116) (d:=111) p2349340787 p2349341009 (by decide +kernel))
private theorem p43513487 : Nat.Prime 43513487 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (181, 1), (1693, 1)]) (.cons p2 (.cons p71 (.cons p181 (.cons p1693 .nil)))) (by decide +kernel)
private theorem p2349728299 : Nat.Prime 2349728299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (43513487, 1)]) (.cons p2 (.cons p3 (.cons p43513487 .nil))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p12437 : Nat.Prime 12437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3109, 1)]) (.cons p2 (.cons p3109 .nil)) (by decide +kernel)
private theorem p74623 : Nat.Prime 74623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (12437, 1)]) (.cons p2 (.cons p3 (.cons p12437 .nil))) (by decide +kernel)
private theorem p97905377 : Nat.Prime 97905377 :=
  certified_prime (a:=3) (f:=[(2, 5), (41, 1), (74623, 1)]) (.cons p2 (.cons p41 (.cons p74623 .nil))) (by decide +kernel)
private theorem p2349729049 : Nat.Prime 2349729049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (97905377, 1)]) (.cons p2 (.cons p3 (.cons p97905377 .nil))) (by decide +kernel)
private theorem row12117 : Covered 12117 12118 :=
  one (certified_pair (j:=12117) (d:=375) p2349728299 p2349729049 (by decide +kernel))
private theorem p10141 : Nat.Prime 10141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p16550113 : Nat.Prime 16550113 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (17, 1), (10141, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p10141 .nil)))) (by decide +kernel)
private theorem p2350116047 : Nat.Prime 2350116047 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (16550113, 1)]) (.cons p2 (.cons p71 (.cons p16550113 .nil))) (by decide +kernel)
private theorem p4417513 : Nat.Prime 4417513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (29, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p577 .nil))))) (by decide +kernel)
private theorem p2350116917 : Nat.Prime 2350116917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (4417513, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p4417513 .nil)))) (by decide +kernel)
private theorem row12118 : Covered 12118 12119 :=
  one (certified_pair (j:=12118) (d:=435) p2350116047 p2350116917 (by decide +kernel))
private theorem p58762601 : Nat.Prime 58762601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (13, 1), (97, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 (.cons p233 .nil))))) (by decide +kernel)
private theorem p1175252021 : Nat.Prime 1175252021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (58762601, 1)]) (.cons p2 (.cons p5 (.cons p58762601 .nil))) (by decide +kernel)
private theorem p2350504043 : Nat.Prime 2350504043 :=
  certified_prime (a:=2) (f:=[(2, 1), (1175252021, 1)]) (.cons p2 (.cons p1175252021 .nil)) (by decide +kernel)
private theorem p40111 : Nat.Prime 40111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p191 .nil))))) (by decide +kernel)
private theorem p2350504601 : Nat.Prime 2350504601 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (293, 1), (40111, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p40111 .nil)))) (by decide +kernel)
private theorem row12119 : Covered 12119 12120 :=
  one (certified_pair (j:=12119) (d:=279) p2350504043 p2350504601 (by decide +kernel))
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p258283 : Nat.Prime 258283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (4783, 1)]) (.cons p2 (.cons p3 (.cons p4783 .nil))) (by decide +kernel)
private theorem p2350891867 : Nat.Prime 2350891867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (41, 1), (258283, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 (.cons p258283 .nil))))) (by decide +kernel)
private theorem p6530257 : Nat.Prime 6530257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (101, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p449 .nil)))) (by decide +kernel)
private theorem p2350892521 : Nat.Prime 2350892521 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (6530257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6530257 .nil)))) (by decide +kernel)
private theorem row12120 : Covered 12120 12121 :=
  one (certified_pair (j:=12120) (d:=327) p2350891867 p2350892521 (by decide +kernel))
private theorem p15661 : Nat.Prime 15661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p83974283 : Nat.Prime 83974283 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (383, 1), (15661, 1)]) (.cons p2 (.cons p7 (.cons p383 (.cons p15661 .nil)))) (by decide +kernel)
private theorem p167948567 : Nat.Prime 167948567 :=
  certified_prime (a:=5) (f:=[(2, 1), (83974283, 1)]) (.cons p2 (.cons p83974283 .nil)) (by decide +kernel)
private theorem p2351279939 : Nat.Prime 2351279939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167948567, 1)]) (.cons p2 (.cons p7 (.cons p167948567 .nil))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p15359 : Nat.Prime 15359 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (1097, 1)]) (.cons p2 (.cons p7 (.cons p1097 .nil))) (by decide +kernel)
private theorem p1413029 : Nat.Prime 1413029 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (15359, 1)]) (.cons p2 (.cons p23 (.cons p15359 .nil))) (by decide +kernel)
private theorem p2351280257 : Nat.Prime 2351280257 :=
  certified_prime (a:=3) (f:=[(2, 7), (13, 1), (1413029, 1)]) (.cons p2 (.cons p13 (.cons p1413029 .nil))) (by decide +kernel)
private theorem row12121 : Covered 12121 12122 :=
  one (certified_pair (j:=12121) (d:=159) p2351279939 p2351280257 (by decide +kernel))
private theorem p11701 : Nat.Prime 11701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2351666981 : Nat.Prime 2351666981 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (13, 1), (773, 1), (11701, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p773 (.cons p11701 .nil))))) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p26393 : Nat.Prime 26393 :=
  certified_prime (a:=3) (f:=[(2, 3), (3299, 1)]) (.cons p2 (.cons p3299 .nil)) (by decide +kernel)
private theorem p2351669087 : Nat.Prime 2351669087 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (149, 1), (26393, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p149 (.cons p26393 .nil))))) (by decide +kernel)
private theorem row12122 : Covered 12122 12123 :=
  one (certified_pair (j:=12122) (d:=1053) p2351666981 p2351669087 (by decide +kernel))
private theorem p56681 : Nat.Prime 56681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p109 .nil)))) (by decide +kernel)
private theorem p113363 : Nat.Prime 113363 :=
  certified_prime (a:=2) (f:=[(2, 1), (56681, 1)]) (.cons p2 (.cons p56681 .nil)) (by decide +kernel)
private theorem p30154559 : Nat.Prime 30154559 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (113363, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p113363 .nil)))) (by decide +kernel)
private theorem p2352055603 : Nat.Prime 2352055603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (30154559, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p30154559 .nil)))) (by decide +kernel)
private theorem p2352056401 : Nat.Prime 2352056401 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 3), (5, 2), (89, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p2447 .nil))))) (by decide +kernel)
private theorem row12123 : Covered 12123 12124 :=
  one (certified_pair (j:=12123) (d:=399) p2352055603 p2352056401 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p13463 : Nat.Prime 13463 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (127, 1)]) (.cons p2 (.cons p53 (.cons p127 .nil))) (by decide +kernel)
private theorem p2352443843 : Nat.Prime 2352443843 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (1783, 1), (13463, 1)]) (.cons p2 (.cons p7 (.cons p1783 (.cons p13463 .nil)))) (by decide +kernel)
private theorem p167077 : Nat.Prime 167077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p2352444161 : Nat.Prime 2352444161 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (11, 1), (167077, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p167077 .nil)))) (by decide +kernel)
private theorem row12124 : Covered 12124 12125 :=
  one (certified_pair (j:=12124) (d:=159) p2352443843 p2352444161 (by decide +kernel))
private theorem p22937 : Nat.Prime 22937 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (61, 1)]) (.cons p2 (.cons p47 (.cons p61 .nil))) (by decide +kernel)
private theorem p2352831587 : Nat.Prime 2352831587 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (431, 1), (22937, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p431 (.cons p22937 .nil))))) (by decide +kernel)
private theorem p2352832481 : Nat.Prime 2352832481 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (89, 1), (127, 1), (1301, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p127 (.cons p1301 .nil))))) (by decide +kernel)
private theorem row12125 : Covered 12125 12126 :=
  one (certified_pair (j:=12125) (d:=447) p2352831587 p2352832481 (by decide +kernel))
private theorem p4964599 : Nat.Prime 4964599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (89, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p2353219927 : Nat.Prime 2353219927 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (79, 1), (4964599, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p4964599 .nil)))) (by decide +kernel)
private theorem p38219 : Nat.Prime 38219 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (197, 1)]) (.cons p2 (.cons p97 (.cons p197 .nil))) (by decide +kernel)
private theorem p2353220269 : Nat.Prime 2353220269 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (733, 1), (38219, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p733 (.cons p38219 .nil))))) (by decide +kernel)
private theorem row12126 : Covered 12126 12127 :=
  one (certified_pair (j:=12126) (d:=171) p2353219927 p2353220269 (by decide +kernel))
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p205951 : Nat.Prime 205951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (1373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1373 .nil)))) (by decide +kernel)
private theorem p2353608029 : Nat.Prime 2353608029 :=
  certified_prime (a:=2) (f:=[(2, 2), (2857, 1), (205951, 1)]) (.cons p2 (.cons p2857 (.cons p205951 .nil))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p22859 : Nat.Prime 22859 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1039, 1)]) (.cons p2 (.cons p11 (.cons p1039 .nil))) (by decide +kernel)
private theorem p51481 : Nat.Prime 51481 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p2353608359 : Nat.Prime 2353608359 :=
  certified_prime (a:=7) (f:=[(2, 1), (22859, 1), (51481, 1)]) (.cons p2 (.cons p22859 (.cons p51481 .nil))) (by decide +kernel)
private theorem row12127 : Covered 12127 12128 :=
  one (certified_pair (j:=12127) (d:=165) p2353608029 p2353608359 (by decide +kernel))
private theorem p2711977 : Nat.Prime 2711977 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (17, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2353996037 : Nat.Prime 2353996037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (2711977, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p2711977 .nil)))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p12197 : Nat.Prime 12197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3049, 1)]) (.cons p2 (.cons p3049 .nil)) (by decide +kernel)
private theorem p2353996607 : Nat.Prime 2353996607 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (571, 1), (12197, 1)]) (.cons p2 (.cons p13 (.cons p571 (.cons p12197 .nil)))) (by decide +kernel)
private theorem row12128 : Covered 12128 12129 :=
  one (certified_pair (j:=12128) (d:=285) p2353996037 p2353996607 (by decide +kernel))
private theorem p435997 : Nat.Prime 435997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p367 .nil)))) (by decide +kernel)
private theorem p15695893 : Nat.Prime 15695893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (435997, 1)]) (.cons p2 (.cons p3 (.cons p435997 .nil))) (by decide +kernel)
private theorem p2354383951 : Nat.Prime 2354383951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (15695893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15695893 .nil)))) (by decide +kernel)
private theorem p9109 : Nat.Prime 9109 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2354385013 : Nat.Prime 2354385013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (181, 1), (9109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p181 (.cons p9109 .nil)))))) (by decide +kernel)
private theorem row12129 : Covered 12129 12130 :=
  one (certified_pair (j:=12129) (d:=531) p2354383951 p2354385013 (by decide +kernel))
private theorem p9067 : Nat.Prime 9067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p64927 : Nat.Prime 64927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3607, 1)]) (.cons p2 (.cons p3 (.cons p3607 .nil))) (by decide +kernel)
private theorem p2354772437 : Nat.Prime 2354772437 :=
  certified_prime (a:=2) (f:=[(2, 2), (9067, 1), (64927, 1)]) (.cons p2 (.cons p9067 (.cons p64927 .nil))) (by decide +kernel)
private theorem p4805659 : Nat.Prime 4805659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (13, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p1867 .nil))))) (by decide +kernel)
private theorem p2354772911 : Nat.Prime 2354772911 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 2), (4805659, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4805659 .nil)))) (by decide +kernel)
private theorem row12130 : Covered 12130 12131 :=
  one (certified_pair (j:=12130) (d:=237) p2354772437 p2354772911 (by decide +kernel))
private theorem p16699 : Nat.Prime 16699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7314163 : Nat.Prime 7314163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (16699, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p16699 .nil)))) (by decide +kernel)
private theorem p2355160487 : Nat.Prime 2355160487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (7314163, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p7314163 .nil)))) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p202403 : Nat.Prime 202403 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (5953, 1)]) (.cons p2 (.cons p17 (.cons p5953 .nil))) (by decide +kernel)
private theorem p2355161309 : Nat.Prime 2355161309 :=
  certified_prime (a:=2) (f:=[(2, 2), (2909, 1), (202403, 1)]) (.cons p2 (.cons p2909 (.cons p202403 .nil))) (by decide +kernel)
private theorem row12131 : Covered 12131 12132 :=
  one (certified_pair (j:=12131) (d:=411) p2355160487 p2355161309 (by decide +kernel))
private theorem p15099673 : Nat.Prime 15099673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (17, 2), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p311 .nil))))) (by decide +kernel)
private theorem p2355548989 : Nat.Prime 2355548989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (15099673, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p15099673 .nil)))) (by decide +kernel)
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p29401 : Nat.Prime 29401 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2355549319 : Nat.Prime 2355549319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4451, 1), (29401, 1)]) (.cons p2 (.cons p3 (.cons p4451 (.cons p29401 .nil)))) (by decide +kernel)
private theorem row12132 : Covered 12132 12133 :=
  one (certified_pair (j:=12132) (d:=165) p2355548989 p2355549319 (by decide +kernel))
private theorem p51216031 : Nat.Prime 51216031 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (29, 1), (31, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p31 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p2355937427 : Nat.Prime 2355937427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (51216031, 1)]) (.cons p2 (.cons p23 (.cons p51216031 .nil))) (by decide +kernel)
private theorem p147246091 : Nat.Prime 147246091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (809, 1), (6067, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p809 (.cons p6067 .nil))))) (by decide +kernel)
private theorem p2355937457 : Nat.Prime 2355937457 :=
  certified_prime (a:=3) (f:=[(2, 4), (147246091, 1)]) (.cons p2 (.cons p147246091 .nil)) (by decide +kernel)
private theorem row12133 : Covered 12133 12134 :=
  one (certified_pair (j:=12133) (d:=15) p2355937427 p2355937457 (by decide +kernel))
private theorem p2356325687 : Nat.Prime 2356325687 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (13, 1), (31, 1), (37, 1), (653, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p31 (.cons p37 (.cons p653 .nil)))))) (by decide +kernel)
private theorem p39733 : Nat.Prime 39733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p589081459 : Nat.Prime 589081459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (353, 1), (39733, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 (.cons p39733 .nil))))) (by decide +kernel)
private theorem p2356325837 : Nat.Prime 2356325837 :=
  certified_prime (a:=2) (f:=[(2, 2), (589081459, 1)]) (.cons p2 (.cons p589081459 .nil)) (by decide +kernel)
private theorem row12134 : Covered 12134 12135 :=
  one (certified_pair (j:=12134) (d:=75) p2356325687 p2356325837 (by decide +kernel))
private theorem p29173 : Nat.Prime 29173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p1050229 : Nat.Prime 1050229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29173, 1)]) (.cons p2 (.cons p3 (.cons p29173 .nil))) (by decide +kernel)
private theorem p23105039 : Nat.Prime 23105039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (1050229, 1)]) (.cons p2 (.cons p11 (.cons p1050229 .nil))) (by decide +kernel)
private theorem p2356713979 : Nat.Prime 2356713979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (23105039, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23105039 .nil)))) (by decide +kernel)
private theorem p17579 : Nat.Prime 17579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p738319 : Nat.Prime 738319 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (17579, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17579 .nil)))) (by decide +kernel)
private theorem p2356714249 : Nat.Prime 2356714249 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (738319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p738319 .nil))))) (by decide +kernel)
private theorem row12135 : Covered 12135 12136 :=
  one (certified_pair (j:=12135) (d:=135) p2356713979 p2356714249 (by decide +kernel))
private theorem p294637781 : Nat.Prime 294637781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1069, 1), (13781, 1)]) (.cons p2 (.cons p5 (.cons p1069 (.cons p13781 .nil)))) (by decide +kernel)
private theorem p2357102249 : Nat.Prime 2357102249 :=
  certified_prime (a:=3) (f:=[(2, 3), (294637781, 1)]) (.cons p2 (.cons p294637781 .nil)) (by decide +kernel)
private theorem p2357102747 : Nat.Prime 2357102747 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (67, 1), (281, 1), (1061, 1)]) (.cons p2 (.cons p59 (.cons p67 (.cons p281 (.cons p1061 .nil))))) (by decide +kernel)
private theorem row12136 : Covered 12136 12137 :=
  one (certified_pair (j:=12136) (d:=249) p2357102249 p2357102747 (by decide +kernel))
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p77017 : Nat.Prime 77017 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (3209, 1)]) (.cons p2 (.cons p3 (.cons p3209 .nil))) (by decide +kernel)
private theorem p2357490371 : Nat.Prime 2357490371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3061, 1), (77017, 1)]) (.cons p2 (.cons p5 (.cons p3061 (.cons p77017 .nil)))) (by decide +kernel)
private theorem p2357491457 : Nat.Prime 2357491457 :=
  certified_prime (a:=3) (f:=[(2, 8), (17, 1), (79, 1), (6857, 1)]) (.cons p2 (.cons p17 (.cons p79 (.cons p6857 .nil)))) (by decide +kernel)
private theorem row12137 : Covered 12137 12138 :=
  one (certified_pair (j:=12137) (d:=543) p2357490371 p2357491457 (by decide +kernel))
private theorem p16374161 : Nat.Prime 16374161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (23, 1), (809, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p809 .nil))))) (by decide +kernel)
private theorem p196489933 : Nat.Prime 196489933 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (16374161, 1)]) (.cons p2 (.cons p3 (.cons p16374161 .nil))) (by decide +kernel)
private theorem p2357879197 : Nat.Prime 2357879197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (196489933, 1)]) (.cons p2 (.cons p3 (.cons p196489933 .nil))) (by decide +kernel)
private theorem p152851 : Nat.Prime 152851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (1019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p2357879527 : Nat.Prime 2357879527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (857, 1), (152851, 1)]) (.cons p2 (.cons p3 (.cons p857 (.cons p152851 .nil)))) (by decide +kernel)
private theorem row12138 : Covered 12138 12139 :=
  one (certified_pair (j:=12138) (d:=165) p2357879197 p2357879527 (by decide +kernel))
private theorem p20887 : Nat.Prime 20887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 2)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p56453 : Nat.Prime 56453 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1283, 1)]) (.cons p2 (.cons p11 (.cons p1283 .nil))) (by decide +kernel)
private theorem p2358267623 : Nat.Prime 2358267623 :=
  certified_prime (a:=5) (f:=[(2, 1), (20887, 1), (56453, 1)]) (.cons p2 (.cons p20887 (.cons p56453 .nil))) (by decide +kernel)
private theorem p49921 : Nat.Prime 49921 :=
  certified_prime (a:=23) (f:=[(2, 8), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p117913403 : Nat.Prime 117913403 :=
  certified_prime (a:=2) (f:=[(2, 1), (1181, 1), (49921, 1)]) (.cons p2 (.cons p1181 (.cons p49921 .nil))) (by decide +kernel)
private theorem p2358268061 : Nat.Prime 2358268061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (117913403, 1)]) (.cons p2 (.cons p5 (.cons p117913403 .nil))) (by decide +kernel)
private theorem row12139 : Covered 12139 12140 :=
  one (certified_pair (j:=12139) (d:=219) p2358267623 p2358268061 (by decide +kernel))
private theorem p2358656117 : Nat.Prime 2358656117 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (967, 1), (4451, 1)]) (.cons p2 (.cons p137 (.cons p967 (.cons p4451 .nil)))) (by decide +kernel)
private theorem p1582991 : Nat.Prime 1582991 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (311, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p311 (.cons p509 .nil)))) (by decide +kernel)
private theorem p2358656591 : Nat.Prime 2358656591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (149, 1), (1582991, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p1582991 .nil)))) (by decide +kernel)
private theorem row12140 : Covered 12140 12141 :=
  one (certified_pair (j:=12140) (d:=237) p2358656117 p2358656591 (by decide +kernel))
private theorem p407857 : Nat.Prime 407857 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (29, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p293 .nil)))) (by decide +kernel)
private theorem p2359044889 : Nat.Prime 2359044889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (241, 1), (407857, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p407857 .nil)))) (by decide +kernel)
private theorem p393174151 : Nat.Prime 393174151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (1619, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1619 .nil)))) (by decide +kernel)
private theorem p2359044907 : Nat.Prime 2359044907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (393174151, 1)]) (.cons p2 (.cons p3 (.cons p393174151 .nil))) (by decide +kernel)
private theorem row12141 : Covered 12141 12142 :=
  one (certified_pair (j:=12141) (d:=9) p2359044889 p2359044907 (by decide +kernel))
private theorem p180247 : Nat.Prime 180247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (2731, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2731 .nil)))) (by decide +kernel)
private theorem p2359433231 : Nat.Prime 2359433231 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (17, 1), (180247, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p180247 .nil)))))) (by decide +kernel)
private theorem p2575801 : Nat.Prime 2575801 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 5), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2359433717 : Nat.Prime 2359433717 :=
  certified_prime (a:=2) (f:=[(2, 2), (229, 1), (2575801, 1)]) (.cons p2 (.cons p229 (.cons p2575801 .nil))) (by decide +kernel)
private theorem row12142 : Covered 12142 12143 :=
  one (certified_pair (j:=12142) (d:=243) p2359433231 p2359433717 (by decide +kernel))
private theorem p13110121 : Nat.Prime 13110121 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (61, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p199 .nil))))) (by decide +kernel)
private theorem p235982179 : Nat.Prime 235982179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13110121, 1)]) (.cons p2 (.cons p3 (.cons p13110121 .nil))) (by decide +kernel)
private theorem p2359821791 : Nat.Prime 2359821791 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (235982179, 1)]) (.cons p2 (.cons p5 (.cons p235982179 .nil))) (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p863771 : Nat.Prime 863771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (5081, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p5081 .nil)))) (by decide +kernel)
private theorem p2359822373 : Nat.Prime 2359822373 :=
  certified_prime (a:=2) (f:=[(2, 2), (683, 1), (863771, 1)]) (.cons p2 (.cons p683 (.cons p863771 .nil))) (by decide +kernel)
private theorem row12143 : Covered 12143 12144 :=
  one (certified_pair (j:=12143) (d:=291) p2359821791 p2359822373 (by decide +kernel))
private theorem p5881 : Nat.Prime 5881 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p43707593 : Nat.Prime 43707593 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1), (5881, 1)]) (.cons p2 (.cons p929 (.cons p5881 .nil))) (by decide +kernel)
private theorem p2360210023 : Nat.Prime 2360210023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (43707593, 1)]) (.cons p2 (.cons p3 (.cons p43707593 .nil))) (by decide +kernel)
private theorem p802793 : Nat.Prime 802793 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (4363, 1)]) (.cons p2 (.cons p23 (.cons p4363 .nil))) (by decide +kernel)
private theorem p2360211421 : Nat.Prime 2360211421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (802793, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p802793 .nil))))) (by decide +kernel)
private theorem row12144 : Covered 12144 12145 :=
  one (certified_pair (j:=12144) (d:=699) p2360210023 p2360211421 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p19483 : Nat.Prime 19483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p191 .nil)))) (by decide +kernel)
private theorem p2360599247 : Nat.Prime 2360599247 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (2089, 1), (19483, 1)]) (.cons p2 (.cons p29 (.cons p2089 (.cons p19483 .nil)))) (by decide +kernel)
private theorem p2360599541 : Nat.Prime 2360599541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (73, 1), (277, 1), (449, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p73 (.cons p277 (.cons p449 .nil)))))) (by decide +kernel)
private theorem row12145 : Covered 12145 12146 :=
  one (certified_pair (j:=12145) (d:=147) p2360599247 p2360599541 (by decide +kernel))
private theorem p14639 : Nat.Prime 14639 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (563, 1)]) (.cons p2 (.cons p13 (.cons p563 .nil))) (by decide +kernel)
private theorem p263503 : Nat.Prime 263503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (14639, 1)]) (.cons p2 (.cons p3 (.cons p14639 .nil))) (by decide +kernel)
private theorem p73780841 : Nat.Prime 73780841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (263503, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p263503 .nil)))) (by decide +kernel)
private theorem p2360986913 : Nat.Prime 2360986913 :=
  certified_prime (a:=3) (f:=[(2, 5), (73780841, 1)]) (.cons p2 (.cons p73780841 .nil)) (by decide +kernel)
private theorem p212281 : Nat.Prime 212281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p61 .nil))))) (by decide +kernel)
private theorem p2360989283 : Nat.Prime 2360989283 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (83, 1), (212281, 1)]) (.cons p2 (.cons p67 (.cons p83 (.cons p212281 .nil)))) (by decide +kernel)
private theorem row12146 : Covered 12146 12147 :=
  one (certified_pair (j:=12146) (d:=1185) p2360986913 p2360989283 (by decide +kernel))
private theorem p2361376579 : Nat.Prime 2361376579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (349, 1), (3307, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p349 (.cons p3307 .nil)))))) (by decide +kernel)
private theorem p2361377089 : Nat.Prime 2361377089 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (7, 1), (163, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 (.cons p3593 .nil))))) (by decide +kernel)
private theorem row12147 : Covered 12147 12148 :=
  one (certified_pair (j:=12147) (d:=255) p2361376579 p2361377089 (by decide +kernel))
private theorem p15439 : Nat.Prime 15439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 .nil)))) (by decide +kernel)
private theorem p76487 : Nat.Prime 76487 :=
  certified_prime (a:=5) (f:=[(2, 1), (167, 1), (229, 1)]) (.cons p2 (.cons p167 (.cons p229 .nil))) (by decide +kernel)
private theorem p2361765587 : Nat.Prime 2361765587 :=
  certified_prime (a:=2) (f:=[(2, 1), (15439, 1), (76487, 1)]) (.cons p2 (.cons p15439 (.cons p76487 .nil))) (by decide +kernel)
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p21087193 : Nat.Prime 21087193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (31, 1), (4049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p4049 .nil))))) (by decide +kernel)
private theorem p2361765617 : Nat.Prime 2361765617 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (21087193, 1)]) (.cons p2 (.cons p7 (.cons p21087193 .nil))) (by decide +kernel)
private theorem row12148 : Covered 12148 12149 :=
  one (certified_pair (j:=12148) (d:=15) p2361765587 p2361765617 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p178951 : Nat.Prime 178951 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 2), (1193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p3936923 : Nat.Prime 3936923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (178951, 1)]) (.cons p2 (.cons p11 (.cons p178951 .nil))) (by decide +kernel)
private theorem p23621539 : Nat.Prime 23621539 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (3936923, 1)]) (.cons p2 (.cons p3 (.cons p3936923 .nil))) (by decide +kernel)
private theorem p2362153901 : Nat.Prime 2362153901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (23621539, 1)]) (.cons p2 (.cons p5 (.cons p23621539 .nil))) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p571673 : Nat.Prime 571673 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (3761, 1)]) (.cons p2 (.cons p19 (.cons p3761 .nil))) (by decide +kernel)
private theorem p1143347 : Nat.Prime 1143347 :=
  certified_prime (a:=2) (f:=[(2, 1), (571673, 1)]) (.cons p2 (.cons p571673 .nil)) (by decide +kernel)
private theorem p2362154903 : Nat.Prime 2362154903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1033, 1), (1143347, 1)]) (.cons p2 (.cons p1033 (.cons p1143347 .nil))) (by decide +kernel)
private theorem row12149 : Covered 12149 12150 :=
  one (certified_pair (j:=12149) (d:=501) p2362153901 p2362154903 (by decide +kernel))
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p2362542667 : Nat.Prime 2362542667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (17, 1), (107, 1), (1789, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p107 (.cons p1789 .nil)))))) (by decide +kernel)
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3937573 : Nat.Prime 3937573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (4051, 1)]) (.cons p2 (.cons p3 (.cons p4051 .nil))) (by decide +kernel)
private theorem p2362543801 : Nat.Prime 2362543801 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (3937573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3937573 .nil)))) (by decide +kernel)
private theorem row12150 : Covered 12150 12151 :=
  one (certified_pair (j:=12150) (d:=567) p2362542667 p2362543801 (by decide +kernel))
private theorem p12161 : Nat.Prime 12161 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p2140337 : Nat.Prime 2140337 :=
  certified_prime (a:=5) (f:=[(2, 4), (11, 1), (12161, 1)]) (.cons p2 (.cons p11 (.cons p12161 .nil))) (by decide +kernel)
private theorem p295366507 : Nat.Prime 295366507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (2140337, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2140337 .nil)))) (by decide +kernel)
private theorem p1181466029 : Nat.Prime 1181466029 :=
  certified_prime (a:=2) (f:=[(2, 2), (295366507, 1)]) (.cons p2 (.cons p295366507 .nil)) (by decide +kernel)
private theorem p2362932059 : Nat.Prime 2362932059 :=
  certified_prime (a:=2) (f:=[(2, 1), (1181466029, 1)]) (.cons p2 (.cons p1181466029 .nil)) (by decide +kernel)
private theorem p31193 : Nat.Prime 31193 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (557, 1)]) (.cons p2 (.cons p7 (.cons p557 .nil))) (by decide +kernel)
private theorem p2362932137 : Nat.Prime 2362932137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (557, 1), (31193, 1)]) (.cons p2 (.cons p17 (.cons p557 (.cons p31193 .nil)))) (by decide +kernel)
private theorem row12151 : Covered 12151 12152 :=
  one (certified_pair (j:=12151) (d:=39) p2362932059 p2362932137 (by decide +kernel))
private theorem p2363320961 : Nat.Prime 2363320961 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p17 (.cons p31 .nil))))))) (by decide +kernel)
private theorem p2363321027 : Nat.Prime 2363321027 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (163, 1), (743, 1), (887, 1)]) (.cons p2 (.cons p11 (.cons p163 (.cons p743 (.cons p887 .nil))))) (by decide +kernel)
private theorem row12152 : Covered 12152 12153 :=
  one (certified_pair (j:=12152) (d:=33) p2363320961 p2363321027 (by decide +kernel))
private theorem p9848791 : Nat.Prime 9848791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 6), (5, 1), (7, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p193 .nil))))) (by decide +kernel)
private theorem p2363709841 : Nat.Prime 2363709841 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (9848791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9848791 .nil)))) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p17321 : Nat.Prime 17321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p433 .nil))) (by decide +kernel)
private theorem p138569 : Nat.Prime 138569 :=
  certified_prime (a:=3) (f:=[(2, 3), (17321, 1)]) (.cons p2 (.cons p17321 .nil)) (by decide +kernel)
private theorem p2363710003 : Nat.Prime 2363710003 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2843, 1), (138569, 1)]) (.cons p2 (.cons p3 (.cons p2843 (.cons p138569 .nil)))) (by decide +kernel)
private theorem row12153 : Covered 12153 12154 :=
  one (certified_pair (j:=12153) (d:=81) p2363709841 p2363710003 (by decide +kernel))
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p1182049283 : Nat.Prime 1182049283 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (1439, 1), (13249, 1)]) (.cons p2 (.cons p31 (.cons p1439 (.cons p13249 .nil)))) (by decide +kernel)
private theorem p2364098567 : Nat.Prime 2364098567 :=
  certified_prime (a:=5) (f:=[(2, 1), (1182049283, 1)]) (.cons p2 (.cons p1182049283 .nil)) (by decide +kernel)
private theorem p327619 : Nat.Prime 327619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (6067, 1)]) (.cons p2 (.cons p3 (.cons p6067 .nil))) (by decide +kernel)
private theorem p7207619 : Nat.Prime 7207619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (327619, 1)]) (.cons p2 (.cons p11 (.cons p327619 .nil))) (by decide +kernel)
private theorem p14415239 : Nat.Prime 14415239 :=
  certified_prime (a:=11) (f:=[(2, 1), (7207619, 1)]) (.cons p2 (.cons p7207619 .nil)) (by decide +kernel)
private theorem p2364099197 : Nat.Prime 2364099197 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (14415239, 1)]) (.cons p2 (.cons p41 (.cons p14415239 .nil))) (by decide +kernel)
private theorem row12154 : Covered 12154 12155 :=
  one (certified_pair (j:=12154) (d:=315) p2364098567 p2364099197 (by decide +kernel))
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p147780463 : Nat.Prime 147780463 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (419, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p419 (.cons p2027 .nil))))) (by decide +kernel)
private theorem p2364487409 : Nat.Prime 2364487409 :=
  certified_prime (a:=3) (f:=[(2, 4), (147780463, 1)]) (.cons p2 (.cons p147780463 .nil)) (by decide +kernel)
private theorem p430847 : Nat.Prime 430847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (73, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p227 .nil)))) (by decide +kernel)
private theorem p1182244169 : Nat.Prime 1182244169 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 3), (430847, 1)]) (.cons p2 (.cons p7 (.cons p430847 .nil))) (by decide +kernel)
private theorem p2364488339 : Nat.Prime 2364488339 :=
  certified_prime (a:=2) (f:=[(2, 1), (1182244169, 1)]) (.cons p2 (.cons p1182244169 .nil)) (by decide +kernel)
private theorem row12155 : Covered 12155 12156 :=
  one (certified_pair (j:=12155) (d:=465) p2364487409 p2364488339 (by decide +kernel))
private theorem p8053 : Nat.Prime 8053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p28153289 : Nat.Prime 28153289 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (23, 1), (8053, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p8053 .nil)))) (by decide +kernel)
private theorem p2364876277 : Nat.Prime 2364876277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (28153289, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p28153289 .nil)))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p188677 : Nat.Prime 188677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1747, 1)]) (.cons p2 (.cons p3 (.cons p1747 .nil))) (by decide +kernel)
private theorem p2364877519 : Nat.Prime 2364877519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2089, 1), (188677, 1)]) (.cons p2 (.cons p3 (.cons p2089 (.cons p188677 .nil)))) (by decide +kernel)
private theorem row12156 : Covered 12156 12157 :=
  one (certified_pair (j:=12156) (d:=621) p2364876277 p2364877519 (by decide +kernel))
private theorem p172849 : Nat.Prime 172849 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (13, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p277 .nil)))) (by decide +kernel)
private theorem p2365265717 : Nat.Prime 2365265717 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (311, 1), (172849, 1)]) (.cons p2 (.cons p11 (.cons p311 (.cons p172849 .nil)))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2815793 : Nat.Prime 2815793 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (31, 1), (811, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p811 .nil)))) (by decide +kernel)
private theorem p33789517 : Nat.Prime 33789517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2815793, 1)]) (.cons p2 (.cons p3 (.cons p2815793 .nil))) (by decide +kernel)
private theorem p2365266191 : Nat.Prime 2365266191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (33789517, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p33789517 .nil)))) (by decide +kernel)
private theorem row12157 : Covered 12157 12158 :=
  one (certified_pair (j:=12157) (d:=237) p2365265717 p2365266191 (by decide +kernel))
private theorem p58027 : Nat.Prime 58027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p509 .nil)))) (by decide +kernel)
private theorem p232109 : Nat.Prime 232109 :=
  certified_prime (a:=2) (f:=[(2, 2), (58027, 1)]) (.cons p2 (.cons p58027 .nil)) (by decide +kernel)
private theorem p168975353 : Nat.Prime 168975353 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (232109, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p232109 .nil)))) (by decide +kernel)
private theorem p2365654943 : Nat.Prime 2365654943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (168975353, 1)]) (.cons p2 (.cons p7 (.cons p168975353 .nil))) (by decide +kernel)
private theorem p9923 : Nat.Prime 9923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (41, 1)]) (.cons p2 (.cons p11 (.cons p41 .nil))) (by decide +kernel)
private theorem p198461 : Nat.Prime 198461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (9923, 1)]) (.cons p2 (.cons p5 (.cons p9923 .nil))) (by decide +kernel)
private theorem p118282757 : Nat.Prime 118282757 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (198461, 1)]) (.cons p2 (.cons p149 (.cons p198461 .nil))) (by decide +kernel)
private theorem p2365655141 : Nat.Prime 2365655141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (118282757, 1)]) (.cons p2 (.cons p5 (.cons p118282757 .nil))) (by decide +kernel)
private theorem row12158 : Covered 12158 12159 :=
  one (certified_pair (j:=12158) (d:=99) p2365654943 p2365655141 (by decide +kernel))
private theorem p9858517 : Nat.Prime 9858517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (811, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p811 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p2366044081 : Nat.Prime 2366044081 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (5, 1), (9858517, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9858517 .nil)))) (by decide +kernel)
private theorem p28123 : Nat.Prime 28123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p109 .nil)))) (by decide +kernel)
private theorem p394340707 : Nat.Prime 394340707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (41, 1), (28123, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p28123 .nil))))) (by decide +kernel)
private theorem p2366044243 : Nat.Prime 2366044243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (394340707, 1)]) (.cons p2 (.cons p3 (.cons p394340707 .nil))) (by decide +kernel)
private theorem row12159 : Covered 12159 12160 :=
  one (certified_pair (j:=12159) (d:=81) p2366044081 p2366044243 (by decide +kernel))
private theorem p41141 : Nat.Prime 41141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p822821 : Nat.Prime 822821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41141, 1)]) (.cons p2 (.cons p5 (.cons p41141 .nil))) (by decide +kernel)
private theorem p2366433197 : Nat.Prime 2366433197 :=
  certified_prime (a:=2) (f:=[(2, 2), (719, 1), (822821, 1)]) (.cons p2 (.cons p719 (.cons p822821 .nil))) (by decide +kernel)
private theorem p257221 : Nat.Prime 257221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p10288841 : Nat.Prime 10288841 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (257221, 1)]) (.cons p2 (.cons p5 (.cons p257221 .nil))) (by decide +kernel)
private theorem p2366433431 : Nat.Prime 2366433431 :=
  certified_prime (a:=26) (f:=[(2, 1), (5, 1), (23, 1), (10288841, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p10288841 .nil)))) (by decide +kernel)
private theorem row12160 : Covered 12160 12161 :=
  one (certified_pair (j:=12160) (d:=117) p2366433197 p2366433431 (by decide +kernel))
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p2366822303 : Nat.Prime 2366822303 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (67, 1), (443, 1), (3067, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p443 (.cons p3067 .nil))))) (by decide +kernel)
private theorem p57397 : Nat.Prime 57397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4783, 1)]) (.cons p2 (.cons p3 (.cons p4783 .nil))) (by decide +kernel)
private theorem p2366822693 : Nat.Prime 2366822693 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (61, 1), (57397, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p57397 .nil)))) (by decide +kernel)
private theorem row12161 : Covered 12161 12162 :=
  one (certified_pair (j:=12161) (d:=195) p2366822303 p2366822693 (by decide +kernel))
private theorem p31159 : Nat.Prime 31159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p2367211549 : Nat.Prime 2367211549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (487, 1), (31159, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p487 (.cons p31159 .nil))))) (by decide +kernel)
private theorem p14612419 : Nat.Prime 14612419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 2), (53, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2367211879 : Nat.Prime 2367211879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (14612419, 1)]) (.cons p2 (.cons p3 (.cons p14612419 .nil))) (by decide +kernel)
private theorem row12162 : Covered 12162 12163 :=
  one (certified_pair (j:=12162) (d:=165) p2367211549 p2367211879 (by decide +kernel))
private theorem p37189 : Nat.Prime 37189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p2367600497 : Nat.Prime 2367600497 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (173, 1), (37189, 1)]) (.cons p2 (.cons p23 (.cons p173 (.cons p37189 .nil)))) (by decide +kernel)
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p55411 : Nat.Prime 55411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1847 .nil)))) (by decide +kernel)
private theorem p10860557 : Nat.Prime 10860557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (55411, 1)]) (.cons p2 (.cons p7 (.cons p55411 .nil))) (by decide +kernel)
private theorem p2367601427 : Nat.Prime 2367601427 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (10860557, 1)]) (.cons p2 (.cons p109 (.cons p10860557 .nil))) (by decide +kernel)
private theorem row12163 : Covered 12163 12164 :=
  one (certified_pair (j:=12163) (d:=465) p2367600497 p2367601427 (by decide +kernel))
private theorem p84571079 : Nat.Prime 84571079 :=
  certified_prime (a:=13) (f:=[(2, 1), (127, 1), (233, 1), (1429, 1)]) (.cons p2 (.cons p127 (.cons p233 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p169142159 : Nat.Prime 169142159 :=
  certified_prime (a:=7) (f:=[(2, 1), (84571079, 1)]) (.cons p2 (.cons p84571079 .nil)) (by decide +kernel)
private theorem p2367990227 : Nat.Prime 2367990227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (169142159, 1)]) (.cons p2 (.cons p7 (.cons p169142159 .nil))) (by decide +kernel)
private theorem p147999391 : Nat.Prime 147999391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (79, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p79 (.cons p811 .nil))))))) (by decide +kernel)
private theorem p2367990257 : Nat.Prime 2367990257 :=
  certified_prime (a:=3) (f:=[(2, 4), (147999391, 1)]) (.cons p2 (.cons p147999391 .nil)) (by decide +kernel)
private theorem row12164 : Covered 12164 12165 :=
  one (certified_pair (j:=12164) (d:=15) p2367990227 p2367990257 (by decide +kernel))
private theorem p57709 : Nat.Prime 57709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p1385017 : Nat.Prime 1385017 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (57709, 1)]) (.cons p2 (.cons p3 (.cons p57709 .nil))) (by decide +kernel)
private theorem p2368379071 : Nat.Prime 2368379071 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (1385017, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1385017 .nil))))) (by decide +kernel)
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p2368380037 : Nat.Prime 2368380037 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (11, 1), (31, 1), (151, 1), (3833, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p151 (.cons p3833 .nil)))))) (by decide +kernel)
private theorem row12165 : Covered 12165 12166 :=
  one (certified_pair (j:=12165) (d:=483) p2368379071 p2368380037 (by decide +kernel))
private theorem p453961 : Nat.Prime 453961 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p97 .nil))))) (by decide +kernel)
private theorem p2368768499 : Nat.Prime 2368768499 :=
  certified_prime (a:=2) (f:=[(2, 1), (2609, 1), (453961, 1)]) (.cons p2 (.cons p2609 (.cons p453961 .nil))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p53777 : Nat.Prime 53777 :=
  certified_prime (a:=3) (f:=[(2, 4), (3361, 1)]) (.cons p2 (.cons p3361 .nil)) (by decide +kernel)
private theorem p2368769297 : Nat.Prime 2368769297 :=
  certified_prime (a:=3) (f:=[(2, 4), (2753, 1), (53777, 1)]) (.cons p2 (.cons p2753 (.cons p53777 .nil))) (by decide +kernel)
private theorem row12166 : Covered 12166 12167 :=
  one (certified_pair (j:=12166) (d:=399) p2368768499 p2368769297 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p29717 : Nat.Prime 29717 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2369158109 : Nat.Prime 2369158109 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1049, 1), (29717, 1)]) (.cons p2 (.cons p19 (.cons p1049 (.cons p29717 .nil)))) (by decide +kernel)
private theorem p6617761 : Nat.Prime 6617761 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (17, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p811 .nil))))) (by decide +kernel)
private theorem p2369158439 : Nat.Prime 2369158439 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1), (6617761, 1)]) (.cons p2 (.cons p179 (.cons p6617761 .nil))) (by decide +kernel)
private theorem row12167 : Covered 12167 12168 :=
  one (certified_pair (j:=12167) (d:=165) p2369158109 p2369158439 (by decide +kernel))
private theorem p2991853 : Nat.Prime 2991853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (41, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2027 .nil)))) (by decide +kernel)
private theorem p2369547577 : Nat.Prime 2369547577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (2991853, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2991853 .nil)))) (by decide +kernel)
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p53411 : Nat.Prime 53411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p106823 : Nat.Prime 106823 :=
  certified_prime (a:=5) (f:=[(2, 1), (53411, 1)]) (.cons p2 (.cons p53411 .nil)) (by decide +kernel)
private theorem p2369547787 : Nat.Prime 2369547787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3697, 1), (106823, 1)]) (.cons p2 (.cons p3 (.cons p3697 (.cons p106823 .nil)))) (by decide +kernel)
private theorem row12168 : Covered 12168 12169 :=
  one (certified_pair (j:=12168) (d:=105) p2369547577 p2369547787 (by decide +kernel))
private theorem p470599 : Nat.Prime 470599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1913 .nil)))) (by decide +kernel)
private theorem p1184968283 : Nat.Prime 1184968283 :=
  certified_prime (a:=2) (f:=[(2, 1), (1259, 1), (470599, 1)]) (.cons p2 (.cons p1259 (.cons p470599 .nil))) (by decide +kernel)
private theorem p2369936567 : Nat.Prime 2369936567 :=
  certified_prime (a:=5) (f:=[(2, 1), (1184968283, 1)]) (.cons p2 (.cons p1184968283 .nil)) (by decide +kernel)
private theorem p97673 : Nat.Prime 97673 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (421, 1)]) (.cons p2 (.cons p29 (.cons p421 .nil))) (by decide +kernel)
private theorem p592484419 : Nat.Prime 592484419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (337, 1), (97673, 1)]) (.cons p2 (.cons p3 (.cons p337 (.cons p97673 .nil)))) (by decide +kernel)
private theorem p2369937677 : Nat.Prime 2369937677 :=
  certified_prime (a:=2) (f:=[(2, 2), (592484419, 1)]) (.cons p2 (.cons p592484419 .nil)) (by decide +kernel)
private theorem row12169 : Covered 12169 12170 :=
  one (certified_pair (j:=12169) (d:=555) p2369936567 p2369937677 (by decide +kernel))
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1657571 : Nat.Prime 1657571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (5347, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p5347 .nil)))) (by decide +kernel)
private theorem p2370326531 : Nat.Prime 2370326531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (1657571, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p1657571 .nil))))) (by decide +kernel)
private theorem p18353 : Nat.Prime 18353 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (37, 1)]) (.cons p2 (.cons p31 (.cons p37 .nil))) (by decide +kernel)
private theorem p2370326657 : Nat.Prime 2370326657 :=
  certified_prime (a:=3) (f:=[(2, 7), (1009, 1), (18353, 1)]) (.cons p2 (.cons p1009 (.cons p18353 .nil))) (by decide +kernel)
private theorem row12170 : Covered 12170 12171 :=
  one (certified_pair (j:=12170) (d:=63) p2370326531 p2370326657 (by decide +kernel))
private theorem p15196897 : Nat.Prime 15196897 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (11, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p2370715933 : Nat.Prime 2370715933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (15196897, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p15196897 .nil)))) (by decide +kernel)
private theorem p2370716263 : Nat.Prime 2370716263 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (1297, 1), (3761, 1)]) (.cons p2 (.cons p3 (.cons p1297 (.cons p3761 .nil)))) (by decide +kernel)
private theorem row12171 : Covered 12171 12172 :=
  one (certified_pair (j:=12171) (d:=165) p2370715933 p2370716263 (by decide +kernel))
private theorem p154873 : Nat.Prime 154873 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p2371105631 : Nat.Prime 2371105631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1531, 1), (154873, 1)]) (.cons p2 (.cons p5 (.cons p1531 (.cons p154873 .nil)))) (by decide +kernel)
private theorem p2371105637 : Nat.Prime 2371105637 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 2), (251, 2)]) (.cons p2 (.cons p97 (.cons p251 .nil))) (by decide +kernel)
private theorem row12172 : Covered 12172 12173 :=
  one (certified_pair (j:=12172) (d:=3) p2371105631 p2371105637 (by decide +kernel))
private theorem p61121 : Nat.Prime 61121 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p1185747401 : Nat.Prime 1185747401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (97, 1), (61121, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p61121 .nil)))) (by decide +kernel)
private theorem p2371494803 : Nat.Prime 2371494803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1185747401, 1)]) (.cons p2 (.cons p1185747401 .nil)) (by decide +kernel)
private theorem p55931 : Nat.Prime 55931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p47 .nil))))) (by decide +kernel)
private theorem p111863 : Nat.Prime 111863 :=
  certified_prime (a:=5) (f:=[(2, 1), (55931, 1)]) (.cons p2 (.cons p55931 .nil)) (by decide +kernel)
private theorem p2371495601 : Nat.Prime 2371495601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (53, 1), (111863, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p111863 .nil)))) (by decide +kernel)
private theorem row12173 : Covered 12173 12174 :=
  one (certified_pair (j:=12173) (d:=399) p2371494803 p2371495601 (by decide +kernel))
private theorem p9412241 : Nat.Prime 9412241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (29, 1), (4057, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p4057 .nil)))) (by decide +kernel)
private theorem p2371884733 : Nat.Prime 2371884733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (9412241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9412241 .nil)))) (by decide +kernel)
private theorem p8419 : Nat.Prime 8419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p9391 : Nat.Prime 9391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 .nil)))) (by decide +kernel)
private theorem p2371884871 : Nat.Prime 2371884871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (8419, 1), (9391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8419 (.cons p9391 .nil))))) (by decide +kernel)
private theorem row12174 : Covered 12174 12175 :=
  one (certified_pair (j:=12174) (d:=69) p2371884733 p2371884871 (by decide +kernel))
private theorem p300821 : Nat.Prime 300821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2372274407 : Nat.Prime 2372274407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3943, 1), (300821, 1)]) (.cons p2 (.cons p3943 (.cons p300821 .nil))) (by decide +kernel)
private theorem p1429081 : Nat.Prime 1429081 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (11909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11909 .nil)))) (by decide +kernel)
private theorem p2372274461 : Nat.Prime 2372274461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (83, 1), (1429081, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p1429081 .nil)))) (by decide +kernel)
private theorem row12175 : Covered 12175 12176 :=
  one (certified_pair (j:=12175) (d:=27) p2372274407 p2372274461 (by decide +kernel))
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p40759 : Nat.Prime 40759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6793, 1)]) (.cons p2 (.cons p3 (.cons p6793 .nil))) (by decide +kernel)
private theorem p2200987 : Nat.Prime 2200987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (40759, 1)]) (.cons p2 (.cons p3 (.cons p40759 .nil))) (by decide +kernel)
private theorem p2372663987 : Nat.Prime 2372663987 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (2200987, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2200987 .nil)))) (by decide +kernel)
private theorem p54559 : Nat.Prime 54559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p433 .nil)))) (by decide +kernel)
private theorem p982063 : Nat.Prime 982063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (54559, 1)]) (.cons p2 (.cons p3 (.cons p54559 .nil))) (by decide +kernel)
private theorem p2372664209 : Nat.Prime 2372664209 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1), (982063, 1)]) (.cons p2 (.cons p151 (.cons p982063 .nil))) (by decide +kernel)
private theorem row12176 : Covered 12176 12177 :=
  one (certified_pair (j:=12176) (d:=111) p2372663987 p2372664209 (by decide +kernel))
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p43391 : Nat.Prime 43391 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (4339, 1)]) (.cons p2 (.cons p5 (.cons p4339 .nil))) (by decide +kernel)
private theorem p2373053791 : Nat.Prime 2373053791 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (1823, 1), (43391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1823 (.cons p43391 .nil))))) (by decide +kernel)
private theorem p2373053797 : Nat.Prime 2373053797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 2), (353, 2)]) (.cons p2 (.cons p3 (.cons p23 (.cons p353 .nil)))) (by decide +kernel)
private theorem row12177 : Covered 12177 12178 :=
  one (certified_pair (j:=12177) (d:=3) p2373053791 p2373053797 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p87977 : Nat.Prime 87977 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1571, 1)]) (.cons p2 (.cons p7 (.cons p1571 .nil))) (by decide +kernel)
private theorem p2373443507 : Nat.Prime 2373443507 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (47, 1), (87977, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p47 (.cons p87977 .nil))))) (by decide +kernel)
private theorem p9319 : Nat.Prime 9319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p391399 : Nat.Prime 391399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (9319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9319 .nil)))) (by decide +kernel)
private theorem p2373443537 : Nat.Prime 2373443537 :=
  certified_prime (a:=3) (f:=[(2, 4), (379, 1), (391399, 1)]) (.cons p2 (.cons p379 (.cons p391399 .nil))) (by decide +kernel)
private theorem row12178 : Covered 12178 12179 :=
  one (certified_pair (j:=12178) (d:=15) p2373443507 p2373443537 (by decide +kernel))
private theorem p13591 : Nat.Prime 13591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p81547 : Nat.Prime 81547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13591, 1)]) (.cons p2 (.cons p3 (.cons p13591 .nil))) (by decide +kernel)
private theorem p2373833171 : Nat.Prime 2373833171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (71, 1), (81547, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p71 (.cons p81547 .nil))))) (by decide +kernel)
private theorem p2373833393 : Nat.Prime 2373833393 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (109, 1), (337, 1), (577, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p337 (.cons p577 .nil))))) (by decide +kernel)
private theorem row12179 : Covered 12179 12180 :=
  one (certified_pair (j:=12179) (d:=111) p2373833171 p2373833393 (by decide +kernel))
private theorem p131901277 : Nat.Prime 131901277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (61, 1), (83, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p83 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p2374222987 : Nat.Prime 2374222987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (131901277, 1)]) (.cons p2 (.cons p3 (.cons p131901277 .nil))) (by decide +kernel)
private theorem p48973 : Nat.Prime 48973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p195893 : Nat.Prime 195893 :=
  certified_prime (a:=2) (f:=[(2, 2), (48973, 1)]) (.cons p2 (.cons p48973 .nil)) (by decide +kernel)
private theorem p2374223161 : Nat.Prime 2374223161 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (101, 1), (195893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p195893 .nil))))) (by decide +kernel)
private theorem row12180 : Covered 12180 12181 :=
  one (certified_pair (j:=12180) (d:=87) p2374222987 p2374223161 (by decide +kernel))
private theorem p19577 : Nat.Prime 19577 :=
  certified_prime (a:=3) (f:=[(2, 3), (2447, 1)]) (.cons p2 (.cons p2447 .nil)) (by decide +kernel)
private theorem p593652949 : Nat.Prime 593652949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 2), (19577, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p19577 .nil))))) (by decide +kernel)
private theorem p2374611797 : Nat.Prime 2374611797 :=
  certified_prime (a:=2) (f:=[(2, 2), (593652949, 1)]) (.cons p2 (.cons p593652949 .nil)) (by decide +kernel)
private theorem p1187306999 : Nat.Prime 1187306999 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (127, 1), (347, 1), (709, 1)]) (.cons p2 (.cons p19 (.cons p127 (.cons p347 (.cons p709 .nil))))) (by decide +kernel)
private theorem p2374613999 : Nat.Prime 2374613999 :=
  certified_prime (a:=7) (f:=[(2, 1), (1187306999, 1)]) (.cons p2 (.cons p1187306999 .nil)) (by decide +kernel)
private theorem row12181 : Covered 12181 12182 :=
  one (certified_pair (j:=12181) (d:=1101) p2374611797 p2374613999 (by decide +kernel))
private theorem p124021 : Nat.Prime 124021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2375002151 : Nat.Prime 2375002151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (383, 1), (124021, 1)]) (.cons p2 (.cons p5 (.cons p383 (.cons p124021 .nil)))) (by decide +kernel)
private theorem p13063 : Nat.Prime 13063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p311 .nil)))) (by decide +kernel)
private theorem p52253 : Nat.Prime 52253 :=
  certified_prime (a:=2) (f:=[(2, 2), (13063, 1)]) (.cons p2 (.cons p13063 .nil)) (by decide +kernel)
private theorem p2375003357 : Nat.Prime 2375003357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1033, 1), (52253, 1)]) (.cons p2 (.cons p11 (.cons p1033 (.cons p52253 .nil)))) (by decide +kernel)
private theorem row12182 : Covered 12182 12183 :=
  one (certified_pair (j:=12182) (d:=603) p2375002151 p2375003357 (by decide +kernel))
private theorem p3843677 : Nat.Prime 3843677 :=
  certified_prime (a:=2) (f:=[(2, 2), (587, 1), (1637, 1)]) (.cons p2 (.cons p587 (.cons p1637 .nil))) (by decide +kernel)
private theorem p2375392387 : Nat.Prime 2375392387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (3843677, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p3843677 .nil)))) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p2375392897 : Nat.Prime 2375392897 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (23, 1), (37, 1), (2423, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p2423 .nil))))) (by decide +kernel)
private theorem row12183 : Covered 12183 12184 :=
  one (certified_pair (j:=12183) (d:=255) p2375392387 p2375392897 (by decide +kernel))
private theorem p27673 : Nat.Prime 27673 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p1153 .nil))) (by decide +kernel)
private theorem p2375782397 : Nat.Prime 2375782397 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (127, 1), (27673, 1)]) (.cons p2 (.cons p13 (.cons p127 (.cons p27673 .nil)))) (by decide +kernel)
private theorem p9067873 : Nat.Prime 9067873 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (31, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p277 .nil))))) (by decide +kernel)
private theorem p2375782727 : Nat.Prime 2375782727 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1), (9067873, 1)]) (.cons p2 (.cons p131 (.cons p9067873 .nil))) (by decide +kernel)
private theorem row12184 : Covered 12184 12185 :=
  one (certified_pair (j:=12184) (d:=165) p2375782397 p2375782727 (by decide +kernel))
private theorem p282407 : Nat.Prime 282407 :=
  certified_prime (a:=5) (f:=[(2, 1), (337, 1), (419, 1)]) (.cons p2 (.cons p337 (.cons p419 .nil))) (by decide +kernel)
private theorem p2376172499 : Nat.Prime 2376172499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (601, 1), (282407, 1)]) (.cons p2 (.cons p7 (.cons p601 (.cons p282407 .nil)))) (by decide +kernel)
private theorem p2376172529 : Nat.Prime 2376172529 :=
  certified_prime (a:=6) (f:=[(2, 4), (19, 1), (61, 1), (97, 1), (1321, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p97 (.cons p1321 .nil))))) (by decide +kernel)
private theorem row12185 : Covered 12185 12186 :=
  one (certified_pair (j:=12185) (d:=15) p2376172499 p2376172529 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p45247 : Nat.Prime 45247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7541, 1)]) (.cons p2 (.cons p3 (.cons p7541 .nil))) (by decide +kernel)
private theorem p271483 : Nat.Prime 271483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (45247, 1)]) (.cons p2 (.cons p3 (.cons p45247 .nil))) (by decide +kernel)
private theorem p2376562183 : Nat.Prime 2376562183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1459, 1), (271483, 1)]) (.cons p2 (.cons p3 (.cons p1459 (.cons p271483 .nil)))) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p2376562813 : Nat.Prime 2376562813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (2347, 1), (6491, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2347 (.cons p6491 .nil))))) (by decide +kernel)
private theorem row12186 : Covered 12186 12187 :=
  one (certified_pair (j:=12186) (d:=315) p2376562183 p2376562813 (by decide +kernel))
private theorem p846493 : Nat.Prime 846493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (3067, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3067 .nil)))) (by decide +kernel)
private theorem p594238087 : Nat.Prime 594238087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (846493, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p846493 .nil)))) (by decide +kernel)
private theorem p2376952349 : Nat.Prime 2376952349 :=
  certified_prime (a:=2) (f:=[(2, 2), (594238087, 1)]) (.cons p2 (.cons p594238087 .nil)) (by decide +kernel)
private theorem p13763 : Nat.Prime 13763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (983, 1)]) (.cons p2 (.cons p7 (.cons p983 .nil))) (by decide +kernel)
private theorem p86353 : Nat.Prime 86353 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 .nil)))) (by decide +kernel)
private theorem p2376952679 : Nat.Prime 2376952679 :=
  certified_prime (a:=17) (f:=[(2, 1), (13763, 1), (86353, 1)]) (.cons p2 (.cons p13763 (.cons p86353 .nil))) (by decide +kernel)
private theorem row12187 : Covered 12187 12188 :=
  one (certified_pair (j:=12187) (d:=165) p2376952349 p2376952679 (by decide +kernel))
private theorem p4994417 : Nat.Prime 4994417 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (2347, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p2347 .nil)))) (by decide +kernel)
private theorem p2377342493 : Nat.Prime 2377342493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (4994417, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p4994417 .nil)))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2377342631 : Nat.Prime 2377342631 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (13, 1), (61, 1), (349, 1), (859, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p61 (.cons p349 (.cons p859 .nil)))))) (by decide +kernel)
private theorem row12188 : Covered 12188 12189 :=
  one (certified_pair (j:=12188) (d:=69) p2377342493 p2377342631 (by decide +kernel))
private theorem p2377732321 : Nat.Prime 2377732321 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4), (5, 1), (271, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 (.cons p677 .nil))))) (by decide +kernel)
private theorem p1566359 : Nat.Prime 1566359 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (61, 1), (347, 1)]) (.cons p2 (.cons p37 (.cons p61 (.cons p347 .nil)))) (by decide +kernel)
private theorem p2377732963 : Nat.Prime 2377732963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (1566359, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p1566359 .nil))))) (by decide +kernel)
private theorem row12189 : Covered 12189 12190 :=
  one (certified_pair (j:=12189) (d:=321) p2377732321 p2377732963 (by decide +kernel))
private theorem p1985077 : Nat.Prime 1985077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (67, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p823 .nil)))) (by decide +kernel)
private theorem p2378122247 : Nat.Prime 2378122247 :=
  certified_prime (a:=5) (f:=[(2, 1), (599, 1), (1985077, 1)]) (.cons p2 (.cons p599 (.cons p1985077 .nil))) (by decide +kernel)
private theorem p2378123261 : Nat.Prime 2378123261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (127, 1), (563, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p563 (.cons p1663 .nil))))) (by decide +kernel)
private theorem row12190 : Covered 12190 12191 :=
  one (certified_pair (j:=12190) (d:=507) p2378122247 p2378123261 (by decide +kernel))
private theorem p92219 : Nat.Prime 92219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (941, 1)]) (.cons p2 (.cons p7 (.cons p941 .nil))) (by decide +kernel)
private theorem p22870313 : Nat.Prime 22870313 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (92219, 1)]) (.cons p2 (.cons p31 (.cons p92219 .nil))) (by decide +kernel)
private theorem p2378512553 : Nat.Prime 2378512553 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (22870313, 1)]) (.cons p2 (.cons p13 (.cons p22870313 .nil))) (by decide +kernel)
private theorem p5858407 : Nat.Prime 5858407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (29, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2378513243 : Nat.Prime 2378513243 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (29, 1), (5858407, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p5858407 .nil)))) (by decide +kernel)
private theorem row12191 : Covered 12191 12192 :=
  one (certified_pair (j:=12191) (d:=345) p2378512553 p2378513243 (by decide +kernel))
private theorem p871393 : Nat.Prime 871393 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (29, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p313 .nil)))) (by decide +kernel)
private theorem p2378902891 : Nat.Prime 2378902891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (871393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p871393 .nil)))))) (by decide +kernel)
private theorem p1835573 : Nat.Prime 1835573 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (113, 1), (131, 1)]) (.cons p2 (.cons p31 (.cons p113 (.cons p131 .nil)))) (by decide +kernel)
private theorem p3671147 : Nat.Prime 3671147 :=
  certified_prime (a:=2) (f:=[(2, 1), (1835573, 1)]) (.cons p2 (.cons p1835573 .nil)) (by decide +kernel)
private theorem p2378903257 : Nat.Prime 2378903257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (3671147, 1)]) (.cons p2 (.cons p3 (.cons p3671147 .nil))) (by decide +kernel)
private theorem row12192 : Covered 12192 12193 :=
  one (certified_pair (j:=12192) (d:=183) p2378902891 p2378903257 (by decide +kernel))
private theorem p74149 : Nat.Prime 74149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p167 .nil)))) (by decide +kernel)
private theorem p594823279 : Nat.Prime 594823279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (191, 1), (74149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p191 (.cons p74149 .nil))))) (by decide +kernel)
private theorem p2379293117 : Nat.Prime 2379293117 :=
  certified_prime (a:=2) (f:=[(2, 2), (594823279, 1)]) (.cons p2 (.cons p594823279 .nil)) (by decide +kernel)
private theorem p18691 : Nat.Prime 18691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 .nil))))) (by decide +kernel)
private theorem p971933 : Nat.Prime 971933 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (18691, 1)]) (.cons p2 (.cons p13 (.cons p18691 .nil))) (by decide +kernel)
private theorem p1943867 : Nat.Prime 1943867 :=
  certified_prime (a:=2) (f:=[(2, 1), (971933, 1)]) (.cons p2 (.cons p971933 .nil)) (by decide +kernel)
private theorem p11663203 : Nat.Prime 11663203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1943867, 1)]) (.cons p2 (.cons p3 (.cons p1943867 .nil))) (by decide +kernel)
private theorem p69979219 : Nat.Prime 69979219 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11663203, 1)]) (.cons p2 (.cons p3 (.cons p11663203 .nil))) (by decide +kernel)
private theorem p2379293447 : Nat.Prime 2379293447 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (69979219, 1)]) (.cons p2 (.cons p17 (.cons p69979219 .nil))) (by decide +kernel)
private theorem row12193 : Covered 12193 12194 :=
  one (certified_pair (j:=12193) (d:=165) p2379293117 p2379293447 (by decide +kernel))
private theorem p4326697 : Nat.Prime 4326697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (11, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p607 .nil)))) (by decide +kernel)
private theorem p2379683351 : Nat.Prime 2379683351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (11, 1), (4326697, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4326697 .nil)))) (by decide +kernel)
private theorem p594920923 : Nat.Prime 594920923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 2), (26647, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p26647 .nil)))) (by decide +kernel)
private theorem p2379683693 : Nat.Prime 2379683693 :=
  certified_prime (a:=2) (f:=[(2, 2), (594920923, 1)]) (.cons p2 (.cons p594920923 .nil)) (by decide +kernel)
private theorem row12194 : Covered 12194 12195 :=
  one (certified_pair (j:=12194) (d:=171) p2379683351 p2379683693 (by decide +kernel))
private theorem p15679 : Nat.Prime 15679 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1567901 : Nat.Prime 1567901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (15679, 1)]) (.cons p2 (.cons p5 (.cons p15679 .nil))) (by decide +kernel)
private theorem p2380073719 : Nat.Prime 2380073719 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (1567901, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p1567901 .nil))))) (by decide +kernel)
private theorem p7573 : Nat.Prime 7573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p631 .nil))) (by decide +kernel)
private theorem p75731 : Nat.Prime 75731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7573, 1)]) (.cons p2 (.cons p5 (.cons p7573 .nil))) (by decide +kernel)
private theorem p2380073869 : Nat.Prime 2380073869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (97, 1), (75731, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p75731 .nil)))) (by decide +kernel)
private theorem row12195 : Covered 12195 12196 :=
  one (certified_pair (j:=12195) (d:=75) p2380073719 p2380073869 (by decide +kernel))
private theorem p1124983 : Nat.Prime 1124983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (83, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p251 .nil)))) (by decide +kernel)
private theorem p2380464029 : Nat.Prime 2380464029 :=
  certified_prime (a:=3) (f:=[(2, 2), (23, 2), (1124983, 1)]) (.cons p2 (.cons p23 (.cons p1124983 .nil))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p48409 : Nat.Prime 48409 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p2017 .nil))) (by decide +kernel)
private theorem p2380464167 : Nat.Prime 2380464167 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (1069, 1), (48409, 1)]) (.cons p2 (.cons p23 (.cons p1069 (.cons p48409 .nil)))) (by decide +kernel)
private theorem row12196 : Covered 12196 12197 :=
  one (certified_pair (j:=12196) (d:=69) p2380464029 p2380464167 (by decide +kernel))
private theorem p49597 : Nat.Prime 49597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (4133, 1)]) (.cons p2 (.cons p3 (.cons p4133 .nil))) (by decide +kernel)
private theorem p2380854389 : Nat.Prime 2380854389 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1091, 1), (49597, 1)]) (.cons p2 (.cons p11 (.cons p1091 (.cons p49597 .nil)))) (by decide +kernel)
private theorem p10781 : Nat.Prime 10781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p110419 : Nat.Prime 110419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p239 .nil))))) (by decide +kernel)
private theorem p2380854479 : Nat.Prime 2380854479 :=
  certified_prime (a:=11) (f:=[(2, 1), (10781, 1), (110419, 1)]) (.cons p2 (.cons p10781 (.cons p110419 .nil))) (by decide +kernel)
private theorem row12197 : Covered 12197 12198 :=
  one (certified_pair (j:=12197) (d:=45) p2380854389 p2380854479 (by decide +kernel))
private theorem p53923 : Nat.Prime 53923 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p43 .nil))))) (by decide +kernel)
private theorem p862769 : Nat.Prime 862769 :=
  certified_prime (a:=3) (f:=[(2, 4), (53923, 1)]) (.cons p2 (.cons p53923 .nil)) (by decide +kernel)
private theorem p1725539 : Nat.Prime 1725539 :=
  certified_prime (a:=2) (f:=[(2, 1), (862769, 1)]) (.cons p2 (.cons p862769 .nil)) (by decide +kernel)
private theorem p3451079 : Nat.Prime 3451079 :=
  certified_prime (a:=7) (f:=[(2, 1), (1725539, 1)]) (.cons p2 (.cons p1725539 .nil)) (by decide +kernel)
private theorem p2381244511 : Nat.Prime 2381244511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (3451079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p3451079 .nil))))) (by decide +kernel)
private theorem p66145697 : Nat.Prime 66145697 :=
  certified_prime (a:=3) (f:=[(2, 5), (43, 1), (53, 1), (907, 1)]) (.cons p2 (.cons p43 (.cons p53 (.cons p907 .nil)))) (by decide +kernel)
private theorem p2381245093 : Nat.Prime 2381245093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (66145697, 1)]) (.cons p2 (.cons p3 (.cons p66145697 .nil))) (by decide +kernel)
private theorem row12198 : Covered 12198 12199 :=
  one (certified_pair (j:=12198) (d:=291) p2381244511 p2381245093 (by decide +kernel))
private theorem p2381634557 : Nat.Prime 2381634557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (113, 1), (127, 1), (5927, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p127 (.cons p5927 .nil))))) (by decide +kernel)
private theorem p41062687 : Nat.Prime 41062687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (19, 1), (7351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p7351 .nil))))) (by decide +kernel)
private theorem p2381635847 : Nat.Prime 2381635847 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (41062687, 1)]) (.cons p2 (.cons p29 (.cons p41062687 .nil))) (by decide +kernel)
private theorem row12199 : Covered 12199 12200 :=
  one (certified_pair (j:=12199) (d:=645) p2381634557 p2381635847 (by decide +kernel))
private theorem p10429 : Nat.Prime 10429 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1191012659 : Nat.Prime 1191012659 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (179, 1), (10429, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p179 (.cons p10429 .nil))))) (by decide +kernel)
private theorem p2382025319 : Nat.Prime 2382025319 :=
  certified_prime (a:=7) (f:=[(2, 1), (1191012659, 1)]) (.cons p2 (.cons p1191012659 .nil)) (by decide +kernel)
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p107999 : Nat.Prime 107999 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (4909, 1)]) (.cons p2 (.cons p11 (.cons p4909 .nil))) (by decide +kernel)
private theorem p595506487 : Nat.Prime 595506487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (919, 1), (107999, 1)]) (.cons p2 (.cons p3 (.cons p919 (.cons p107999 .nil)))) (by decide +kernel)
private theorem p2382025949 : Nat.Prime 2382025949 :=
  certified_prime (a:=2) (f:=[(2, 2), (595506487, 1)]) (.cons p2 (.cons p595506487 .nil)) (by decide +kernel)
private theorem row12200 : Covered 12200 12201 :=
  one (certified_pair (j:=12200) (d:=315) p2382025319 p2382025949 (by decide +kernel))
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p7057 : Nat.Prime 7057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2382414973 : Nat.Prime 2382414973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (4019, 1), (7057, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4019 (.cons p7057 .nil))))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p204359 : Nat.Prime 204359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (1327, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p2382417223 : Nat.Prime 2382417223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (67, 1), (204359, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p67 (.cons p204359 .nil))))) (by decide +kernel)
private theorem row12201 : Covered 12201 12202 :=
  one (certified_pair (j:=12201) (d:=1125) p2382414973 p2382417223 (by decide +kernel))
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2382806477 : Nat.Prime 2382806477 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (727, 1), (5981, 1)]) (.cons p2 (.cons p137 (.cons p727 (.cons p5981 .nil)))) (by decide +kernel)
private theorem p51913 : Nat.Prime 51913 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p238280671 : Nat.Prime 238280671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (17, 1), (51913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p51913 .nil))))) (by decide +kernel)
private theorem p2382806711 : Nat.Prime 2382806711 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (238280671, 1)]) (.cons p2 (.cons p5 (.cons p238280671 .nil))) (by decide +kernel)
private theorem row12202 : Covered 12202 12203 :=
  one (certified_pair (j:=12202) (d:=117) p2382806477 p2382806711 (by decide +kernel))
private theorem p12503 : Nat.Prime 12503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p2383196831 : Nat.Prime 2383196831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 2), (389, 1), (12503, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p389 (.cons p12503 .nil))))) (by decide +kernel)
private theorem p46229 : Nat.Prime 46229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p595799353 : Nat.Prime 595799353 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (179, 1), (46229, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p46229 .nil)))) (by decide +kernel)
private theorem p2383197413 : Nat.Prime 2383197413 :=
  certified_prime (a:=2) (f:=[(2, 2), (595799353, 1)]) (.cons p2 (.cons p595799353 .nil)) (by decide +kernel)
private theorem row12203 : Covered 12203 12204 :=
  one (certified_pair (j:=12203) (d:=291) p2383196831 p2383197413 (by decide +kernel))
private theorem p1986323 : Nat.Prime 1986323 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (241, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p241 (.cons p317 .nil)))) (by decide +kernel)
private theorem p397264601 : Nat.Prime 397264601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (1986323, 1)]) (.cons p2 (.cons p5 (.cons p1986323 .nil))) (by decide +kernel)
private theorem p2383587607 : Nat.Prime 2383587607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (397264601, 1)]) (.cons p2 (.cons p3 (.cons p397264601 .nil))) (by decide +kernel)
private theorem p125399 : Nat.Prime 125399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 2), (53, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1003193 : Nat.Prime 1003193 :=
  certified_prime (a:=3) (f:=[(2, 3), (125399, 1)]) (.cons p2 (.cons p125399 .nil)) (by decide +kernel)
private theorem p2006387 : Nat.Prime 2006387 :=
  certified_prime (a:=2) (f:=[(2, 1), (1003193, 1)]) (.cons p2 (.cons p1003193 .nil)) (by decide +kernel)
private theorem p2383587757 : Nat.Prime 2383587757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (2006387, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2006387 .nil)))) (by decide +kernel)
private theorem row12204 : Covered 12204 12205 :=
  one (certified_pair (j:=12204) (d:=75) p2383587607 p2383587757 (by decide +kernel))
private theorem p47679551 : Nat.Prime 47679551 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (19, 1), (31, 1), (1619, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 (.cons p1619 .nil))))) (by decide +kernel)
private theorem p2383977551 : Nat.Prime 2383977551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (47679551, 1)]) (.cons p2 (.cons p5 (.cons p47679551 .nil))) (by decide +kernel)
private theorem p3089 : Nat.Prime 3089 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p2383978997 : Nat.Prime 2383978997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (641, 1), (3089, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p641 (.cons p3089 .nil))))) (by decide +kernel)
private theorem row12205 : Covered 12205 12206 :=
  one (certified_pair (j:=12205) (d:=723) p2383977551 p2383978997 (by decide +kernel))
private theorem p170312003 : Nat.Prime 170312003 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (89, 1), (2579, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p89 (.cons p2579 .nil))))) (by decide +kernel)
private theorem p2384368043 : Nat.Prime 2384368043 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (170312003, 1)]) (.cons p2 (.cons p7 (.cons p170312003 .nil))) (by decide +kernel)
private theorem p18979 : Nat.Prime 18979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p3163 .nil))) (by decide +kernel)
private theorem p149023109 : Nat.Prime 149023109 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1), (18979, 1)]) (.cons p2 (.cons p13 (.cons p151 (.cons p18979 .nil)))) (by decide +kernel)
private theorem p298046219 : Nat.Prime 298046219 :=
  certified_prime (a:=2) (f:=[(2, 1), (149023109, 1)]) (.cons p2 (.cons p149023109 .nil)) (by decide +kernel)
private theorem p2384369753 : Nat.Prime 2384369753 :=
  certified_prime (a:=3) (f:=[(2, 3), (298046219, 1)]) (.cons p2 (.cons p298046219 .nil)) (by decide +kernel)
private theorem row12206 : Covered 12206 12207 :=
  one (certified_pair (j:=12206) (d:=855) p2384368043 p2384369753 (by decide +kernel))
private theorem p8329 : Nat.Prime 8329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p2384759281 : Nat.Prime 2384759281 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 1), (5, 1), (1193, 1), (8329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1193 (.cons p8329 .nil))))) (by decide +kernel)
private theorem p11071 : Nat.Prime 11071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2384759827 : Nat.Prime 2384759827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (3989, 1), (11071, 1)]) (.cons p2 (.cons p3 (.cons p3989 (.cons p11071 .nil)))) (by decide +kernel)
private theorem row12207 : Covered 12207 12208 :=
  one (certified_pair (j:=12207) (d:=273) p2384759281 p2384759827 (by decide +kernel))
private theorem p32497 : Nat.Prime 32497 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p2385149813 : Nat.Prime 2385149813 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (311, 1), (32497, 1)]) (.cons p2 (.cons p59 (.cons p311 (.cons p32497 .nil)))) (by decide +kernel)
private theorem p59053 : Nat.Prime 59053 :=
  certified_prime (a:=15) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p2385150671 : Nat.Prime 2385150671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (577, 1), (59053, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p577 (.cons p59053 .nil))))) (by decide +kernel)
private theorem row12208 : Covered 12208 12209 :=
  one (certified_pair (j:=12208) (d:=429) p2385149813 p2385150671 (by decide +kernel))
private theorem p16963 : Nat.Prime 16963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p257 .nil)))) (by decide +kernel)
private theorem p2385540617 : Nat.Prime 2385540617 :=
  certified_prime (a:=3) (f:=[(2, 3), (16963, 1), (17579, 1)]) (.cons p2 (.cons p16963 (.cons p17579 .nil))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p25378099 : Nat.Prime 25378099 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (41, 1), (71, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p71 (.cons p1453 .nil))))) (by decide +kernel)
private theorem p2385541307 : Nat.Prime 2385541307 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (25378099, 1)]) (.cons p2 (.cons p47 (.cons p25378099 .nil))) (by decide +kernel)
private theorem row12209 : Covered 12209 12210 :=
  one (certified_pair (j:=12209) (d:=345) p2385540617 p2385541307 (by decide +kernel))
private theorem p2385931549 : Nat.Prime 2385931549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (13, 1), (307, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p307 (.cons p647 .nil))))))) (by decide +kernel)
private theorem p37307 : Nat.Prime 37307 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (811, 1)]) (.cons p2 (.cons p23 (.cons p811 .nil))) (by decide +kernel)
private theorem p2385931879 : Nat.Prime 2385931879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (19, 1), (37307, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 (.cons p37307 .nil)))))) (by decide +kernel)
private theorem row12210 : Covered 12210 12211 :=
  one (certified_pair (j:=12210) (d:=165) p2385931549 p2385931879 (by decide +kernel))
private theorem p491417 : Nat.Prime 491417 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2386320953 : Nat.Prime 2386320953 :=
  certified_prime (a:=3) (f:=[(2, 3), (607, 1), (491417, 1)]) (.cons p2 (.cons p607 (.cons p491417 .nil))) (by decide +kernel)
private theorem p302833 : Nat.Prime 302833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (701, 1)]) (.cons p2 (.cons p3 (.cons p701 .nil))) (by decide +kernel)
private theorem p1193162021 : Nat.Prime 1193162021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (197, 1), (302833, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p302833 .nil)))) (by decide +kernel)
private theorem p2386324043 : Nat.Prime 2386324043 :=
  certified_prime (a:=2) (f:=[(2, 1), (1193162021, 1)]) (.cons p2 (.cons p1193162021 .nil)) (by decide +kernel)
private theorem row12211 : Covered 12211 12212 :=
  one (certified_pair (j:=12211) (d:=1545) p2386320953 p2386324043 (by decide +kernel))
private theorem p2507051 : Nat.Prime 2507051 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (13, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p5014103 : Nat.Prime 5014103 :=
  certified_prime (a:=5) (f:=[(2, 1), (2507051, 1)]) (.cons p2 (.cons p2507051 .nil)) (by decide +kernel)
private theorem p2386713029 : Nat.Prime 2386713029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (5014103, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p5014103 .nil)))) (by decide +kernel)
private theorem p284539 : Nat.Prime 284539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p5121703 : Nat.Prime 5121703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (284539, 1)]) (.cons p2 (.cons p3 (.cons p284539 .nil))) (by decide +kernel)
private theorem p2386713599 : Nat.Prime 2386713599 :=
  certified_prime (a:=7) (f:=[(2, 1), (233, 1), (5121703, 1)]) (.cons p2 (.cons p233 (.cons p5121703 .nil))) (by decide +kernel)
private theorem row12212 : Covered 12212 12213 :=
  one (certified_pair (j:=12212) (d:=285) p2386713029 p2386713599 (by decide +kernel))
private theorem p25841 : Nat.Prime 25841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p155047 : Nat.Prime 155047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (25841, 1)]) (.cons p2 (.cons p3 (.cons p25841 .nil))) (by decide +kernel)
private theorem p2387103613 : Nat.Prime 2387103613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1283, 1), (155047, 1)]) (.cons p2 (.cons p3 (.cons p1283 (.cons p155047 .nil)))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p2387104711 : Nat.Prime 2387104711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (1901, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1901 (.cons p2203 .nil)))))) (by decide +kernel)
private theorem row12213 : Covered 12213 12214 :=
  one (certified_pair (j:=12213) (d:=549) p2387103613 p2387104711 (by decide +kernel))
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2387494871 : Nat.Prime 2387494871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2143, 1), (111409, 1)]) (.cons p2 (.cons p5 (.cons p2143 (.cons p111409 .nil)))) (by decide +kernel)
private theorem p19141 : Nat.Prime 19141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p31183 : Nat.Prime 31183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5197, 1)]) (.cons p2 (.cons p3 (.cons p5197 .nil))) (by decide +kernel)
private theorem p2387495213 : Nat.Prime 2387495213 :=
  certified_prime (a:=2) (f:=[(2, 2), (19141, 1), (31183, 1)]) (.cons p2 (.cons p19141 (.cons p31183 .nil))) (by decide +kernel)
private theorem row12214 : Covered 12214 12215 :=
  one (certified_pair (j:=12214) (d:=171) p2387494871 p2387495213 (by decide +kernel))
private theorem p596971447 : Nat.Prime 596971447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1), (223, 1), (2579, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p223 (.cons p2579 .nil))))) (by decide +kernel)
private theorem p2387885789 : Nat.Prime 2387885789 :=
  certified_prime (a:=2) (f:=[(2, 2), (596971447, 1)]) (.cons p2 (.cons p596971447 .nil)) (by decide +kernel)
private theorem p176201 : Nat.Prime 176201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (881, 1)]) (.cons p2 (.cons p5 (.cons p881 .nil))) (by decide +kernel)
private theorem p352403 : Nat.Prime 352403 :=
  certified_prime (a:=2) (f:=[(2, 1), (176201, 1)]) (.cons p2 (.cons p176201 .nil)) (by decide +kernel)
private theorem p704807 : Nat.Prime 704807 :=
  certified_prime (a:=5) (f:=[(2, 1), (352403, 1)]) (.cons p2 (.cons p352403 .nil)) (by decide +kernel)
private theorem p1193943059 : Nat.Prime 1193943059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 2), (704807, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p704807 .nil)))) (by decide +kernel)
private theorem p2387886119 : Nat.Prime 2387886119 :=
  certified_prime (a:=11) (f:=[(2, 1), (1193943059, 1)]) (.cons p2 (.cons p1193943059 .nil)) (by decide +kernel)
private theorem row12215 : Covered 12215 12216 :=
  one (certified_pair (j:=12215) (d:=165) p2387885789 p2387886119 (by decide +kernel))
private theorem p9277 : Nat.Prime 9277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p55663 : Nat.Prime 55663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9277, 1)]) (.cons p2 (.cons p3 (.cons p9277 .nil))) (by decide +kernel)
private theorem p2388276679 : Nat.Prime 2388276679 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (7151, 1), (55663, 1)]) (.cons p2 (.cons p3 (.cons p7151 (.cons p55663 .nil)))) (by decide +kernel)
private theorem p22113677 : Nat.Prime 22113677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (199, 1), (2137, 1)]) (.cons p2 (.cons p13 (.cons p199 (.cons p2137 .nil)))) (by decide +kernel)
private theorem p2388277117 : Nat.Prime 2388277117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (22113677, 1)]) (.cons p2 (.cons p3 (.cons p22113677 .nil))) (by decide +kernel)
private theorem row12216 : Covered 12216 12217 :=
  one (certified_pair (j:=12216) (d:=219) p2388276679 p2388277117 (by decide +kernel))
private theorem p25657 : Nat.Prime 25657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p1069 .nil))) (by decide +kernel)
private theorem p2388666701 : Nat.Prime 2388666701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 2), (19, 1), (25657, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p25657 .nil))))) (by decide +kernel)
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p2388669047 : Nat.Prime 2388669047 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (3989, 1), (4217, 1)]) (.cons p2 (.cons p71 (.cons p3989 (.cons p4217 .nil)))) (by decide +kernel)
private theorem row12217 : Covered 12217 12218 :=
  one (certified_pair (j:=12217) (d:=1173) p2388666701 p2388669047 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p1194529313 : Nat.Prime 1194529313 :=
  certified_prime (a:=3) (f:=[(2, 5), (37, 1), (829, 1), (1217, 1)]) (.cons p2 (.cons p37 (.cons p829 (.cons p1217 .nil)))) (by decide +kernel)
private theorem p2389058627 : Nat.Prime 2389058627 :=
  certified_prime (a:=2) (f:=[(2, 1), (1194529313, 1)]) (.cons p2 (.cons p1194529313 .nil)) (by decide +kernel)
private theorem p37329049 : Nat.Prime 37329049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (439, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p439 (.cons p1181 .nil)))) (by decide +kernel)
private theorem p2389059137 : Nat.Prime 2389059137 :=
  certified_prime (a:=3) (f:=[(2, 6), (37329049, 1)]) (.cons p2 (.cons p37329049 .nil)) (by decide +kernel)
private theorem row12218 : Covered 12218 12219 :=
  one (certified_pair (j:=12218) (d:=255) p2389058627 p2389059137 (by decide +kernel))
private theorem p113621 : Nat.Prime 113621 :=
  certified_prime (a:=11) (f:=[(2, 2), (5, 1), (13, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p2389449631 : Nat.Prime 2389449631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (701, 1), (113621, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p701 (.cons p113621 .nil))))) (by decide +kernel)
private theorem p13759 : Nat.Prime 13759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p2293 .nil))) (by decide +kernel)
private theorem p330217 : Nat.Prime 330217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13759, 1)]) (.cons p2 (.cons p3 (.cons p13759 .nil))) (by decide +kernel)
private theorem p2389450213 : Nat.Prime 2389450213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1), (330217, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p330217 .nil)))) (by decide +kernel)
private theorem row12219 : Covered 12219 12220 :=
  one (certified_pair (j:=12219) (d:=291) p2389449631 p2389450213 (by decide +kernel))
private theorem p1614757 : Nat.Prime 1614757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p941 .nil))))) (by decide +kernel)
private theorem p597460091 : Nat.Prime 597460091 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (37, 1), (1614757, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1614757 .nil)))) (by decide +kernel)
private theorem p1194920183 : Nat.Prime 1194920183 :=
  certified_prime (a:=5) (f:=[(2, 1), (597460091, 1)]) (.cons p2 (.cons p597460091 .nil)) (by decide +kernel)
private theorem p2389840367 : Nat.Prime 2389840367 :=
  certified_prime (a:=5) (f:=[(2, 1), (1194920183, 1)]) (.cons p2 (.cons p1194920183 .nil)) (by decide +kernel)
private theorem p2914441 : Nat.Prime 2914441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (149, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p163 .nil))))) (by decide +kernel)
private theorem p2389841621 : Nat.Prime 2389841621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (41, 1), (2914441, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p2914441 .nil)))) (by decide +kernel)
private theorem row12220 : Covered 12220 12221 :=
  one (certified_pair (j:=12220) (d:=627) p2389840367 p2389841621 (by decide +kernel))
private theorem p421409 : Nat.Prime 421409 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (1013, 1)]) (.cons p2 (.cons p13 (.cons p1013 .nil))) (by decide +kernel)
private theorem p2390231849 : Nat.Prime 2390231849 :=
  certified_prime (a:=3) (f:=[(2, 3), (709, 1), (421409, 1)]) (.cons p2 (.cons p709 (.cons p421409 .nil))) (by decide +kernel)
private theorem p93281 : Nat.Prime 93281 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1195116173 : Nat.Prime 1195116173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3203, 1), (93281, 1)]) (.cons p2 (.cons p3203 (.cons p93281 .nil))) (by decide +kernel)
private theorem p2390232347 : Nat.Prime 2390232347 :=
  certified_prime (a:=2) (f:=[(2, 1), (1195116173, 1)]) (.cons p2 (.cons p1195116173 .nil)) (by decide +kernel)
private theorem row12221 : Covered 12221 12222 :=
  one (certified_pair (j:=12221) (d:=249) p2390231849 p2390232347 (by decide +kernel))
private theorem p2390623201 : Nat.Prime 2390623201 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 3), (5, 2), (7, 1), (97, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p97 (.cons p163 .nil)))))) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p12899 : Nat.Prime 12899 :=
  certified_prime (a:=2) (f:=[(2, 1), (6449, 1)]) (.cons p2 (.cons p6449 .nil)) (by decide +kernel)
private theorem p2390623267 : Nat.Prime 2390623267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (79, 1), (12899, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p79 (.cons p12899 .nil)))))) (by decide +kernel)
private theorem row12222 : Covered 12222 12223 :=
  one (certified_pair (j:=12222) (d:=33) p2390623201 p2390623267 (by decide +kernel))
private theorem p1712761 : Nat.Prime 1712761 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2039 .nil))))) (by decide +kernel)
private theorem p2391014357 : Nat.Prime 2391014357 :=
  certified_prime (a:=2) (f:=[(2, 2), (349, 1), (1712761, 1)]) (.cons p2 (.cons p349 (.cons p1712761 .nil))) (by decide +kernel)
private theorem p12157 : Nat.Prime 12157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p2391014447 : Nat.Prime 2391014447 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (3391, 1), (12157, 1)]) (.cons p2 (.cons p29 (.cons p3391 (.cons p12157 .nil)))) (by decide +kernel)
private theorem row12223 : Covered 12223 12224 :=
  one (certified_pair (j:=12223) (d:=45) p2391014357 p2391014447 (by decide +kernel))
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p25373 : Nat.Prime 25373 :=
  certified_prime (a:=2) (f:=[(2, 2), (6343, 1)]) (.cons p2 (.cons p6343 .nil)) (by decide +kernel)
private theorem p2391405251 : Nat.Prime 2391405251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1), (29, 1), (25373, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p25373 .nil))))) (by decide +kernel)
private theorem p2391405953 : Nat.Prime 2391405953 :=
  certified_prime (a:=3) (f:=[(2, 7), (13, 1), (709, 1), (2027, 1)]) (.cons p2 (.cons p13 (.cons p709 (.cons p2027 .nil)))) (by decide +kernel)
private theorem row12224 : Covered 12224 12225 :=
  one (certified_pair (j:=12224) (d:=351) p2391405251 p2391405953 (by decide +kernel))
private theorem p16609699 : Nat.Prime 16609699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (97, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p151 .nil))))) (by decide +kernel)
private theorem p199316389 : Nat.Prime 199316389 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (16609699, 1)]) (.cons p2 (.cons p3 (.cons p16609699 .nil))) (by decide +kernel)
private theorem p2391796669 : Nat.Prime 2391796669 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (199316389, 1)]) (.cons p2 (.cons p3 (.cons p199316389 .nil))) (by decide +kernel)
private theorem p114451 : Nat.Prime 114451 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p109 .nil))))) (by decide +kernel)
private theorem p2391796999 : Nat.Prime 2391796999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (43, 1), (114451, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p114451 .nil)))) (by decide +kernel)
private theorem row12225 : Covered 12225 12226 :=
  one (certified_pair (j:=12225) (d:=165) p2391796669 p2391796999 (by decide +kernel))
private theorem p15467 : Nat.Prime 15467 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p19333 : Nat.Prime 19333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p2392188089 : Nat.Prime 2392188089 :=
  certified_prime (a:=3) (f:=[(2, 3), (15467, 1), (19333, 1)]) (.cons p2 (.cons p15467 (.cons p19333 .nil))) (by decide +kernel)
private theorem p15533689 : Nat.Prime 15533689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (47, 2), (293, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p293 .nil)))) (by decide +kernel)
private theorem p2392188107 : Nat.Prime 2392188107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (15533689, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p15533689 .nil)))) (by decide +kernel)
private theorem row12226 : Covered 12226 12227 :=
  one (certified_pair (j:=12226) (d:=9) p2392188089 p2392188107 (by decide +kernel))
private theorem p14657 : Nat.Prime 14657 :=
  certified_prime (a:=3) (f:=[(2, 6), (229, 1)]) (.cons p2 (.cons p229 .nil)) (by decide +kernel)
private theorem p81619 : Nat.Prime 81619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p223 .nil)))) (by decide +kernel)
private theorem p2392579367 : Nat.Prime 2392579367 :=
  certified_prime (a:=5) (f:=[(2, 1), (14657, 1), (81619, 1)]) (.cons p2 (.cons p14657 (.cons p81619 .nil))) (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p2392579421 : Nat.Prime 2392579421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (149, 1), (10427, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p149 (.cons p10427 .nil)))))) (by decide +kernel)
private theorem row12227 : Covered 12227 12228 :=
  one (certified_pair (j:=12227) (d:=27) p2392579367 p2392579421 (by decide +kernel))
private theorem p2392970491 : Nat.Prime 2392970491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (113, 1), (13841, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p113 (.cons p13841 .nil)))))) (by decide +kernel)
private theorem p22391 : Nat.Prime 22391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2239, 1)]) (.cons p2 (.cons p5 (.cons p2239 .nil))) (by decide +kernel)
private theorem p2392970953 : Nat.Prime 2392970953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (61, 1), (73, 1), (22391, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p73 (.cons p22391 .nil))))) (by decide +kernel)
private theorem row12228 : Covered 12228 12229 :=
  one (certified_pair (j:=12228) (d:=231) p2392970491 p2392970953 (by decide +kernel))
private theorem p4999 : Nat.Prime 4999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2393361233 : Nat.Prime 2393361233 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (1301, 1), (4999, 1)]) (.cons p2 (.cons p23 (.cons p1301 (.cons p4999 .nil)))) (by decide +kernel)
private theorem p1799521 : Nat.Prime 1799521 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p163 .nil))))) (by decide +kernel)
private theorem p2393362931 : Nat.Prime 2393362931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (1799521, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p1799521 .nil))))) (by decide +kernel)
private theorem row12229 : Covered 12229 12230 :=
  one (certified_pair (j:=12229) (d:=849) p2393361233 p2393362931 (by decide +kernel))
private theorem p2393753441 : Nat.Prime 2393753441 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1), (941, 1), (1223, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p941 (.cons p1223 .nil))))) (by decide +kernel)
private theorem p15749 : Nat.Prime 15749 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (127, 1)]) (.cons p2 (.cons p31 (.cons p127 .nil))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p75997 : Nat.Prime 75997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2111, 1)]) (.cons p2 (.cons p3 (.cons p2111 .nil))) (by decide +kernel)
private theorem p2393753507 : Nat.Prime 2393753507 :=
  certified_prime (a:=2) (f:=[(2, 1), (15749, 1), (75997, 1)]) (.cons p2 (.cons p15749 (.cons p75997 .nil))) (by decide +kernel)
private theorem row12230 : Covered 12230 12231 :=
  one (certified_pair (j:=12230) (d:=33) p2393753441 p2393753507 (by decide +kernel))
private theorem p1012751 : Nat.Prime 1012751 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 3), (4051, 1)]) (.cons p2 (.cons p5 (.cons p4051 .nil))) (by decide +kernel)
private theorem p2025503 : Nat.Prime 2025503 :=
  certified_prime (a:=5) (f:=[(2, 1), (1012751, 1)]) (.cons p2 (.cons p1012751 .nil)) (by decide +kernel)
private theorem p2394144547 : Nat.Prime 2394144547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (197, 1), (2025503, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p2025503 .nil)))) (by decide +kernel)
private theorem p2394145249 : Nat.Prime 2394145249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (11, 1), (631, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p631 (.cons p3593 .nil))))) (by decide +kernel)
private theorem row12231 : Covered 12231 12232 :=
  one (certified_pair (j:=12231) (d:=351) p2394144547 p2394145249 (by decide +kernel))
private theorem p2394536321 : Nat.Prime 2394536321 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (11, 1), (139, 1), (2447, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p139 (.cons p2447 .nil))))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p730487 : Nat.Prime 730487 :=
  certified_prime (a:=5) (f:=[(2, 1), (227, 1), (1609, 1)]) (.cons p2 (.cons p227 (.cons p1609 .nil))) (by decide +kernel)
private theorem p2394536387 : Nat.Prime 2394536387 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (149, 1), (730487, 1)]) (.cons p2 (.cons p11 (.cons p149 (.cons p730487 .nil)))) (by decide +kernel)
private theorem row12232 : Covered 12232 12233 :=
  one (certified_pair (j:=12232) (d:=33) p2394536321 p2394536387 (by decide +kernel))
private theorem p148091 : Nat.Prime 148091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p251 .nil)))) (by decide +kernel)
private theorem p2394927653 : Nat.Prime 2394927653 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (311, 1), (148091, 1)]) (.cons p2 (.cons p13 (.cons p311 (.cons p148091 .nil)))) (by decide +kernel)
private theorem p133571 : Nat.Prime 133571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p2394928031 : Nat.Prime 2394928031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (163, 1), (133571, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p163 (.cons p133571 .nil))))) (by decide +kernel)
private theorem row12233 : Covered 12233 12234 :=
  one (certified_pair (j:=12233) (d:=189) p2394927653 p2394928031 (by decide +kernel))
private theorem p2395319221 : Nat.Prime 2395319221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (41, 1), (199, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p199 (.cons p233 .nil))))))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p399219917 : Nat.Prime 399219917 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (787, 1), (4373, 1)]) (.cons p2 (.cons p29 (.cons p787 (.cons p4373 .nil)))) (by decide +kernel)
private theorem p2395319503 : Nat.Prime 2395319503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (399219917, 1)]) (.cons p2 (.cons p3 (.cons p399219917 .nil))) (by decide +kernel)
private theorem row12234 : Covered 12234 12235 :=
  one (certified_pair (j:=12234) (d:=141) p2395319221 p2395319503 (by decide +kernel))
private theorem p463387 : Nat.Prime 463387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p2395710791 : Nat.Prime 2395710791 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (47, 1), (463387, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 (.cons p463387 .nil))))) (by decide +kernel)
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3966409 : Nat.Prime 3966409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (6121, 1)]) (.cons p2 (.cons p3 (.cons p6121 .nil))) (by decide +kernel)
private theorem p2395711037 : Nat.Prime 2395711037 :=
  certified_prime (a:=2) (f:=[(2, 2), (151, 1), (3966409, 1)]) (.cons p2 (.cons p151 (.cons p3966409 .nil))) (by decide +kernel)
private theorem row12235 : Covered 12235 12236 :=
  one (certified_pair (j:=12235) (d:=123) p2395710791 p2395711037 (by decide +kernel))
private theorem p2866151 : Nat.Prime 2866151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (19, 1), (431, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p431 .nil))))) (by decide +kernel)
private theorem p2396102237 : Nat.Prime 2396102237 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (2866151, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p2866151 .nil)))) (by decide +kernel)
private theorem p87277 : Nat.Prime 87277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p2396102759 : Nat.Prime 2396102759 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (53, 1), (87277, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p53 (.cons p87277 .nil))))) (by decide +kernel)
private theorem row12236 : Covered 12236 12237 :=
  one (certified_pair (j:=12236) (d:=261) p2396102237 p2396102759 (by decide +kernel))
private theorem p99853909 : Nat.Prime 99853909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (53, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p53 (.cons p2039 .nil)))))) (by decide +kernel)
private theorem p2396493817 : Nat.Prime 2396493817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (99853909, 1)]) (.cons p2 (.cons p3 (.cons p99853909 .nil))) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p23041 : Nat.Prime 23041 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2396494411 : Nat.Prime 2396494411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3467, 1), (23041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3467 (.cons p23041 .nil))))) (by decide +kernel)
private theorem row12237 : Covered 12237 12238 :=
  one (certified_pair (j:=12237) (d:=297) p2396493817 p2396494411 (by decide +kernel))
private theorem p38047 : Nat.Prime 38047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p373 .nil)))) (by decide +kernel)
private theorem p2396884907 : Nat.Prime 2396884907 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (2423, 1), (38047, 1)]) (.cons p2 (.cons p13 (.cons p2423 (.cons p38047 .nil)))) (by decide +kernel)
private theorem p150407 : Nat.Prime 150407 :=
  certified_prime (a:=5) (f:=[(2, 1), (157, 1), (479, 1)]) (.cons p2 (.cons p157 (.cons p479 .nil))) (by decide +kernel)
private theorem p3609769 : Nat.Prime 3609769 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (150407, 1)]) (.cons p2 (.cons p3 (.cons p150407 .nil))) (by decide +kernel)
private theorem p2396886617 : Nat.Prime 2396886617 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (3609769, 1)]) (.cons p2 (.cons p83 (.cons p3609769 .nil))) (by decide +kernel)
private theorem row12238 : Covered 12238 12239 :=
  one (certified_pair (j:=12238) (d:=855) p2396884907 p2396886617 (by decide +kernel))
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p589591 : Nat.Prime 589591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (6551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6551 .nil)))) (by decide +kernel)
private theorem p2397277007 : Nat.Prime 2397277007 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (107, 1), (589591, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p589591 .nil)))) (by decide +kernel)
private theorem p85617067 : Nat.Prime 85617067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (761, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p761 (.cons p1103 .nil))))) (by decide +kernel)
private theorem p2397277877 : Nat.Prime 2397277877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (85617067, 1)]) (.cons p2 (.cons p7 (.cons p85617067 .nil))) (by decide +kernel)
private theorem row12239 : Covered 12239 12240 :=
  one (certified_pair (j:=12239) (d:=435) p2397277007 p2397277877 (by decide +kernel))
private theorem p57087353 : Nat.Prime 57087353 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 2), (137, 1), (1063, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p2397668827 : Nat.Prime 2397668827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (57087353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p57087353 .nil)))) (by decide +kernel)
private theorem p6660193 : Nat.Prime 6660193 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p2397669481 : Nat.Prime 2397669481 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 2), (5, 1), (6660193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6660193 .nil)))) (by decide +kernel)
private theorem row12240 : Covered 12240 12241 :=
  one (certified_pair (j:=12240) (d:=327) p2397668827 p2397669481 (by decide +kernel))
private theorem p6930811 : Nat.Prime 6930811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (53, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p1453 .nil))))) (by decide +kernel)
private theorem p2398060607 : Nat.Prime 2398060607 :=
  certified_prime (a:=5) (f:=[(2, 1), (173, 1), (6930811, 1)]) (.cons p2 (.cons p173 (.cons p6930811 .nil))) (by decide +kernel)
private theorem p6244951 : Nat.Prime 6244951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (31, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p599515297 : Nat.Prime 599515297 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (6244951, 1)]) (.cons p2 (.cons p3 (.cons p6244951 .nil))) (by decide +kernel)
private theorem p2398061189 : Nat.Prime 2398061189 :=
  certified_prime (a:=2) (f:=[(2, 2), (599515297, 1)]) (.cons p2 (.cons p599515297 .nil)) (by decide +kernel)
private theorem row12241 : Covered 12241 12242 :=
  one (certified_pair (j:=12241) (d:=291) p2398060607 p2398061189 (by decide +kernel))
private theorem p199207 : Nat.Prime 199207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p2398452281 : Nat.Prime 2398452281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1), (199207, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p199207 .nil))))) (by decide +kernel)
private theorem p157627 : Nat.Prime 157627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p3783049 : Nat.Prime 3783049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (157627, 1)]) (.cons p2 (.cons p3 (.cons p157627 .nil))) (by decide +kernel)
private theorem p2398453067 : Nat.Prime 2398453067 :=
  certified_prime (a:=2) (f:=[(2, 1), (317, 1), (3783049, 1)]) (.cons p2 (.cons p317 (.cons p3783049 .nil))) (by decide +kernel)
private theorem row12242 : Covered 12242 12243 :=
  one (certified_pair (j:=12242) (d:=393) p2398452281 p2398453067 (by decide +kernel))
private theorem p40093 : Nat.Prime 40093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p2398844377 : Nat.Prime 2398844377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (277, 1), (40093, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p40093 .nil)))) (by decide +kernel)
private theorem p4816957 : Nat.Prime 4816957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (37, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p571 .nil))))) (by decide +kernel)
private theorem p2398844587 : Nat.Prime 2398844587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (4816957, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p4816957 .nil)))) (by decide +kernel)
private theorem row12243 : Covered 12243 12244 :=
  one (certified_pair (j:=12243) (d:=105) p2398844377 p2398844587 (by decide +kernel))
private theorem p23977 : Nat.Prime 23977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p2541563 : Nat.Prime 2541563 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (23977, 1)]) (.cons p2 (.cons p53 (.cons p23977 .nil))) (by decide +kernel)
private theorem p2399235473 : Nat.Prime 2399235473 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 1), (2541563, 1)]) (.cons p2 (.cons p59 (.cons p2541563 .nil))) (by decide +kernel)
private theorem p325541 : Nat.Prime 325541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p397 .nil)))) (by decide +kernel)
private theorem p2399237171 : Nat.Prime 2399237171 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (67, 1), (325541, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 (.cons p325541 .nil))))) (by decide +kernel)
private theorem row12244 : Covered 12244 12245 :=
  one (certified_pair (j:=12244) (d:=849) p2399235473 p2399237171 (by decide +kernel))
private theorem p2399627969 : Nat.Prime 2399627969 :=
  certified_prime (a:=3) (f:=[(2, 6), (29, 1), (73, 1), (89, 1), (199, 1)]) (.cons p2 (.cons p29 (.cons p73 (.cons p89 (.cons p199 .nil))))) (by decide +kernel)
private theorem p169633 : Nat.Prime 169633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2399628419 : Nat.Prime 2399628419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (643, 1), (169633, 1)]) (.cons p2 (.cons p11 (.cons p643 (.cons p169633 .nil)))) (by decide +kernel)
private theorem row12245 : Covered 12245 12246 :=
  one (certified_pair (j:=12245) (d:=225) p2399627969 p2399628419 (by decide +kernel))
private theorem p2247209 : Nat.Prime 2247209 :=
  certified_prime (a:=3) (f:=[(2, 3), (257, 1), (1093, 1)]) (.cons p2 (.cons p257 (.cons p1093 .nil))) (by decide +kernel)
private theorem p2400019213 : Nat.Prime 2400019213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (2247209, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p2247209 .nil)))) (by decide +kernel)
private theorem p319747 : Nat.Prime 319747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p331 .nil))))) (by decide +kernel)
private theorem p2400020983 : Nat.Prime 2400020983 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 3), (139, 1), (319747, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p319747 .nil)))) (by decide +kernel)
private theorem row12246 : Covered 12246 12247 :=
  one (certified_pair (j:=12246) (d:=885) p2400019213 p2400020983 (by decide +kernel))
private theorem p13335617 : Nat.Prime 13335617 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (17, 2), (103, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p103 .nil)))) (by decide +kernel)
private theorem p240041107 : Nat.Prime 240041107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13335617, 1)]) (.cons p2 (.cons p3 (.cons p13335617 .nil))) (by decide +kernel)
private theorem p2400411071 : Nat.Prime 2400411071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (240041107, 1)]) (.cons p2 (.cons p5 (.cons p240041107 .nil))) (by decide +kernel)
private theorem p250043 : Nat.Prime 250043 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (59, 1), (163, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p163 .nil)))) (by decide +kernel)
private theorem p12502151 : Nat.Prime 12502151 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 2), (250043, 1)]) (.cons p2 (.cons p5 (.cons p250043 .nil))) (by decide +kernel)
private theorem p600103249 : Nat.Prime 600103249 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (12502151, 1)]) (.cons p2 (.cons p3 (.cons p12502151 .nil))) (by decide +kernel)
private theorem p2400412997 : Nat.Prime 2400412997 :=
  certified_prime (a:=2) (f:=[(2, 2), (600103249, 1)]) (.cons p2 (.cons p600103249 .nil)) (by decide +kernel)
private theorem row12247 : Covered 12247 12248 :=
  one (certified_pair (j:=12247) (d:=963) p2400411071 p2400412997 (by decide +kernel))
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2400803861 : Nat.Prime 2400803861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 2), (29, 1), (3499, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p29 (.cons p3499 .nil)))))) (by decide +kernel)
private theorem p94811 : Nat.Prime 94811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (499, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p499 .nil)))) (by decide +kernel)
private theorem p2400804143 : Nat.Prime 2400804143 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1151, 1), (94811, 1)]) (.cons p2 (.cons p11 (.cons p1151 (.cons p94811 .nil)))) (by decide +kernel)
private theorem row12248 : Covered 12248 12249 :=
  one (certified_pair (j:=12248) (d:=141) p2400803861 p2400804143 (by decide +kernel))
private theorem p4513 : Nat.Prime 4513 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p2401195807 : Nat.Prime 2401195807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (59, 1), (167, 1), (4513, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p167 (.cons p4513 .nil))))) (by decide +kernel)
private theorem p13567 : Nat.Prime 13567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p2401196197 : Nat.Prime 2401196197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 3), (43, 1), (13567, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p13567 .nil))))) (by decide +kernel)
private theorem row12249 : Covered 12249 12250 :=
  one (certified_pair (j:=12249) (d:=195) p2401195807 p2401196197 (by decide +kernel))
private theorem p29327 : Nat.Prime 29327 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2401588031 : Nat.Prime 2401588031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (431, 1), (29327, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p431 (.cons p29327 .nil))))) (by decide +kernel)
private theorem p2401588037 : Nat.Prime 2401588037 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 2), (229, 2)]) (.cons p2 (.cons p107 (.cons p229 .nil))) (by decide +kernel)
private theorem row12250 : Covered 12250 12251 :=
  one (certified_pair (j:=12250) (d:=3) p2401588031 p2401588037 (by decide +kernel))
private theorem p10069 : Nat.Prime 10069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p839 .nil))) (by decide +kernel)
private theorem p29819 : Nat.Prime 29819 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (877, 1)]) (.cons p2 (.cons p17 (.cons p877 .nil))) (by decide +kernel)
private theorem p2401980089 : Nat.Prime 2401980089 :=
  certified_prime (a:=3) (f:=[(2, 3), (10069, 1), (29819, 1)]) (.cons p2 (.cons p10069 (.cons p29819 .nil))) (by decide +kernel)
private theorem p19801 : Nat.Prime 19801 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2401980107 : Nat.Prime 2401980107 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1), (463, 1), (19801, 1)]) (.cons p2 (.cons p131 (.cons p463 (.cons p19801 .nil)))) (by decide +kernel)
private theorem row12251 : Covered 12251 12252 :=
  one (certified_pair (j:=12251) (d:=9) p2401980089 p2401980107 (by decide +kernel))
private theorem p27127 : Nat.Prime 27127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 .nil)))) (by decide +kernel)
private theorem p488287 : Nat.Prime 488287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (27127, 1)]) (.cons p2 (.cons p3 (.cons p27127 .nil))) (by decide +kernel)
private theorem p2402372041 : Nat.Prime 2402372041 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (41, 1), (488287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p488287 .nil))))) (by decide +kernel)
private theorem p18899 : Nat.Prime 18899 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (859, 1)]) (.cons p2 (.cons p11 (.cons p859 .nil))) (by decide +kernel)
private theorem p340183 : Nat.Prime 340183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (18899, 1)]) (.cons p2 (.cons p3 (.cons p18899 .nil))) (by decide +kernel)
private theorem p2402372347 : Nat.Prime 2402372347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (107, 1), (340183, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 (.cons p340183 .nil))))) (by decide +kernel)
private theorem row12252 : Covered 12252 12253 :=
  one (certified_pair (j:=12252) (d:=153) p2402372041 p2402372347 (by decide +kernel))
private theorem p46819 : Nat.Prime 46819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p187277 : Nat.Prime 187277 :=
  certified_prime (a:=2) (f:=[(2, 2), (46819, 1)]) (.cons p2 (.cons p46819 .nil)) (by decide +kernel)
private theorem p2402763911 : Nat.Prime 2402763911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1283, 1), (187277, 1)]) (.cons p2 (.cons p5 (.cons p1283 (.cons p187277 .nil)))) (by decide +kernel)
private theorem p1497983 : Nat.Prime 1497983 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (37, 1), (653, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p653 .nil)))) (by decide +kernel)
private theorem p2402764733 : Nat.Prime 2402764733 :=
  certified_prime (a:=2) (f:=[(2, 2), (401, 1), (1497983, 1)]) (.cons p2 (.cons p401 (.cons p1497983 .nil))) (by decide +kernel)
private theorem row12253 : Covered 12253 12254 :=
  one (certified_pair (j:=12253) (d:=411) p2402763911 p2402764733 (by decide +kernel))
private theorem p2403156443 : Nat.Prime 2403156443 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (107, 1), (751, 1), (787, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p751 (.cons p787 .nil))))) (by decide +kernel)
private theorem p60078913 : Nat.Prime 60078913 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (19, 1), (43, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p383 .nil))))) (by decide +kernel)
private theorem p2403156521 : Nat.Prime 2403156521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (60078913, 1)]) (.cons p2 (.cons p5 (.cons p60078913 .nil))) (by decide +kernel)
private theorem row12254 : Covered 12254 12255 :=
  one (certified_pair (j:=12254) (d:=39) p2403156443 p2403156521 (by decide +kernel))
private theorem p2403548491 : Nat.Prime 2403548491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 3), (37, 1), (59, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p59 (.cons p107 .nil))))))) (by decide +kernel)
private theorem p11127541 : Nat.Prime 11127541 :=
  certified_prime (a:=21) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (43, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p43 (.cons p227 .nil)))))) (by decide +kernel)
private theorem p2403548857 : Nat.Prime 2403548857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (11127541, 1)]) (.cons p2 (.cons p3 (.cons p11127541 .nil))) (by decide +kernel)
private theorem row12255 : Covered 12255 12256 :=
  one (certified_pair (j:=12255) (d:=183) p2403548491 p2403548857 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p140351 : Nat.Prime 140351 :=
  certified_prime (a:=28) (f:=[(2, 1), (5, 2), (7, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p401 .nil)))) (by decide +kernel)
private theorem p280703 : Nat.Prime 280703 :=
  certified_prime (a:=5) (f:=[(2, 1), (140351, 1)]) (.cons p2 (.cons p140351 .nil)) (by decide +kernel)
private theorem p2403940493 : Nat.Prime 2403940493 :=
  certified_prime (a:=2) (f:=[(2, 2), (2141, 1), (280703, 1)]) (.cons p2 (.cons p2141 (.cons p280703 .nil))) (by decide +kernel)
private theorem p151153 : Nat.Prime 151153 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p67 .nil)))) (by decide +kernel)
private theorem p604613 : Nat.Prime 604613 :=
  certified_prime (a:=2) (f:=[(2, 2), (151153, 1)]) (.cons p2 (.cons p151153 .nil)) (by decide +kernel)
private theorem p171710093 : Nat.Prime 171710093 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (604613, 1)]) (.cons p2 (.cons p71 (.cons p604613 .nil))) (by decide +kernel)
private theorem p2403941303 : Nat.Prime 2403941303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (171710093, 1)]) (.cons p2 (.cons p7 (.cons p171710093 .nil))) (by decide +kernel)
private theorem row12256 : Covered 12256 12257 :=
  one (certified_pair (j:=12256) (d:=405) p2403940493 p2403941303 (by decide +kernel))
private theorem p44657 : Nat.Prime 44657 :=
  certified_prime (a:=3) (f:=[(2, 4), (2791, 1)]) (.cons p2 (.cons p2791 .nil)) (by decide +kernel)
private theorem p2404332881 : Nat.Prime 2404332881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (673, 1), (44657, 1)]) (.cons p2 (.cons p5 (.cons p673 (.cons p44657 .nil)))) (by decide +kernel)
private theorem p108961 : Nat.Prime 108961 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p2404333427 : Nat.Prime 2404333427 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (59, 1), (108961, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p59 (.cons p108961 .nil))))) (by decide +kernel)
private theorem row12257 : Covered 12257 12258 :=
  one (certified_pair (j:=12257) (d:=273) p2404332881 p2404333427 (by decide +kernel))
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p2404725277 : Nat.Prime 2404725277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (41, 1), (107, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p107 (.cons p2687 .nil)))))) (by decide +kernel)
private theorem p193337 : Nat.Prime 193337 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 3)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p2404725607 : Nat.Prime 2404725607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (691, 1), (193337, 1)]) (.cons p2 (.cons p3 (.cons p691 (.cons p193337 .nil)))) (by decide +kernel)
private theorem row12258 : Covered 12258 12259 :=
  one (certified_pair (j:=12258) (d:=165) p2404725277 p2404725607 (by decide +kernel))
private theorem p171794099 : Nat.Prime 171794099 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (1033, 1), (1697, 1)]) (.cons p2 (.cons p7 (.cons p1033 (.cons p1697 .nil)))) (by decide +kernel)
private theorem p2405117387 : Nat.Prime 2405117387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (171794099, 1)]) (.cons p2 (.cons p7 (.cons p171794099 .nil))) (by decide +kernel)
private theorem p2405118137 : Nat.Prime 2405118137 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (109, 1), (193, 1), (461, 1)]) (.cons p2 (.cons p31 (.cons p109 (.cons p193 (.cons p461 .nil))))) (by decide +kernel)
private theorem row12259 : Covered 12259 12260 :=
  one (certified_pair (j:=12259) (d:=375) p2405117387 p2405118137 (by decide +kernel))
private theorem p240551011 : Nat.Prime 240551011 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (31, 1), (109, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p109 (.cons p113 .nil))))))) (by decide +kernel)
private theorem p2405510111 : Nat.Prime 2405510111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (240551011, 1)]) (.cons p2 (.cons p5 (.cons p240551011 .nil))) (by decide +kernel)
private theorem p2405510117 : Nat.Prime 2405510117 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 2), (179, 2)]) (.cons p2 (.cons p137 (.cons p179 .nil))) (by decide +kernel)
private theorem row12260 : Covered 12260 12261 :=
  one (certified_pair (j:=12260) (d:=3) p2405510111 p2405510117 (by decide +kernel))
private theorem p33617 : Nat.Prime 33617 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (191, 1)]) (.cons p2 (.cons p11 (.cons p191 .nil))) (by decide +kernel)
private theorem p2823829 : Nat.Prime 2823829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (33617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p33617 .nil)))) (by decide +kernel)
private theorem p2405902309 : Nat.Prime 2405902309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (2823829, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p2823829 .nil)))) (by decide +kernel)
private theorem p3645307 : Nat.Prime 3645307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (4133, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4133 .nil)))) (by decide +kernel)
private theorem p36453071 : Nat.Prime 36453071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3645307, 1)]) (.cons p2 (.cons p5 (.cons p3645307 .nil))) (by decide +kernel)
private theorem p2405902687 : Nat.Prime 2405902687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (36453071, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p36453071 .nil)))) (by decide +kernel)
private theorem row12261 : Covered 12261 12262 :=
  one (certified_pair (j:=12261) (d:=189) p2405902309 p2405902687 (by decide +kernel))
private theorem p2406294899 : Nat.Prime 2406294899 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1609, 1), (106823, 1)]) (.cons p2 (.cons p7 (.cons p1609 (.cons p106823 .nil)))) (by decide +kernel)
private theorem p995983 : Nat.Prime 995983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (113, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p113 .nil)))) (by decide +kernel)
private theorem p2406294929 : Nat.Prime 2406294929 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1), (995983, 1)]) (.cons p2 (.cons p151 (.cons p995983 .nil))) (by decide +kernel)
private theorem row12262 : Covered 12262 12263 :=
  one (certified_pair (j:=12262) (d:=15) p2406294899 p2406294929 (by decide +kernel))
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p12347 : Nat.Prime 12347 :=
  certified_prime (a:=2) (f:=[(2, 1), (6173, 1)]) (.cons p2 (.cons p6173 .nil)) (by decide +kernel)
private theorem p246941 : Nat.Prime 246941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (12347, 1)]) (.cons p2 (.cons p5 (.cons p12347 .nil))) (by decide +kernel)
private theorem p2406686987 : Nat.Prime 2406686987 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (443, 1), (246941, 1)]) (.cons p2 (.cons p11 (.cons p443 (.cons p246941 .nil)))) (by decide +kernel)
private theorem p1379981 : Nat.Prime 1379981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (9857, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9857 .nil)))) (by decide +kernel)
private theorem p2759963 : Nat.Prime 2759963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1379981, 1)]) (.cons p2 (.cons p1379981 .nil)) (by decide +kernel)
private theorem p2406687737 : Nat.Prime 2406687737 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (2759963, 1)]) (.cons p2 (.cons p109 (.cons p2759963 .nil))) (by decide +kernel)
private theorem row12263 : Covered 12263 12264 :=
  one (certified_pair (j:=12263) (d:=375) p2406686987 p2406687737 (by decide +kernel))
private theorem p514333 : Nat.Prime 514333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p157 .nil))))) (by decide +kernel)
private theorem p2057333 : Nat.Prime 2057333 :=
  certified_prime (a:=2) (f:=[(2, 2), (514333, 1)]) (.cons p2 (.cons p514333 .nil)) (by decide +kernel)
private theorem p2407079611 : Nat.Prime 2407079611 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (2057333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2057333 .nil))))) (by decide +kernel)
private theorem p2407080073 : Nat.Prime 2407080073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (79, 1), (1033, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1033 (.cons p1229 .nil))))) (by decide +kernel)
private theorem row12264 : Covered 12264 12265 :=
  one (certified_pair (j:=12264) (d:=231) p2407079611 p2407080073 (by decide +kernel))
private theorem p15061 : Nat.Prime 15061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 .nil)))) (by decide +kernel)
private theorem p1596467 : Nat.Prime 1596467 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (15061, 1)]) (.cons p2 (.cons p53 (.cons p15061 .nil))) (by decide +kernel)
private theorem p2407472237 : Nat.Prime 2407472237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (1596467, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p1596467 .nil)))) (by decide +kernel)
private theorem p18519019 : Nat.Prime 18519019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (37, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p37 (.cons p701 .nil)))))) (by decide +kernel)
private theorem p2407472471 : Nat.Prime 2407472471 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (18519019, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p18519019 .nil)))) (by decide +kernel)
private theorem row12265 : Covered 12265 12266 :=
  one (certified_pair (j:=12265) (d:=117) p2407472237 p2407472471 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p12807791 : Nat.Prime 12807791 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (797, 1), (1607, 1)]) (.cons p2 (.cons p5 (.cons p797 (.cons p1607 .nil)))) (by decide +kernel)
private theorem p2407864709 : Nat.Prime 2407864709 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (12807791, 1)]) (.cons p2 (.cons p47 (.cons p12807791 .nil))) (by decide +kernel)
private theorem p9120701 : Nat.Prime 9120701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (223, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p223 (.cons p409 .nil)))) (by decide +kernel)
private theorem p109448413 : Nat.Prime 109448413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (9120701, 1)]) (.cons p2 (.cons p3 (.cons p9120701 .nil))) (by decide +kernel)
private theorem p2407865087 : Nat.Prime 2407865087 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (109448413, 1)]) (.cons p2 (.cons p11 (.cons p109448413 .nil))) (by decide +kernel)
private theorem row12266 : Covered 12266 12267 :=
  one (certified_pair (j:=12266) (d:=189) p2407864709 p2407865087 (by decide +kernel))
private theorem p5813 : Nat.Prime 5813 :=
  certified_prime (a:=2) (f:=[(2, 2), (1453, 1)]) (.cons p2 (.cons p1453 .nil)) (by decide +kernel)
private theorem p2929753 : Nat.Prime 2929753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (5813, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5813 .nil)))) (by decide +kernel)
private theorem p2408256967 : Nat.Prime 2408256967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (137, 1), (2929753, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p2929753 .nil)))) (by decide +kernel)
private theorem p78241 : Nat.Prime 78241 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p2408257981 : Nat.Prime 2408257981 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 1), (19, 1), (78241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p78241 .nil))))) (by decide +kernel)
private theorem row12267 : Covered 12267 12268 :=
  one (certified_pair (j:=12267) (d:=507) p2408256967 p2408257981 (by decide +kernel))
private theorem p84437 : Nat.Prime 84437 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (101, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p101 .nil)))) (by decide +kernel)
private theorem p2408649863 : Nat.Prime 2408649863 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (839, 1), (84437, 1)]) (.cons p2 (.cons p17 (.cons p839 (.cons p84437 .nil)))) (by decide +kernel)
private theorem p3440929 : Nat.Prime 3440929 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (73, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p491 .nil)))) (by decide +kernel)
private theorem p2408650301 : Nat.Prime 2408650301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (3440929, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3440929 .nil)))) (by decide +kernel)
private theorem row12268 : Covered 12268 12269 :=
  one (certified_pair (j:=12268) (d:=219) p2408649863 p2408650301 (by decide +kernel))
private theorem p2409041993 : Nat.Prime 2409041993 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (31, 1), (937, 1), (1481, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p937 (.cons p1481 .nil))))) (by decide +kernel)
private theorem p2409043451 : Nat.Prime 2409043451 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (11, 3), (53, 1), (683, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p683 .nil))))) (by decide +kernel)
private theorem row12269 : Covered 12269 12270 :=
  one (certified_pair (j:=12269) (d:=729) p2409041993 p2409043451 (by decide +kernel))
private theorem p689987 : Nat.Prime 689987 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (79, 1), (397, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p397 .nil)))) (by decide +kernel)
private theorem p4139923 : Nat.Prime 4139923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (689987, 1)]) (.cons p2 (.cons p3 (.cons p689987 .nil))) (by decide +kernel)
private theorem p2409435187 : Nat.Prime 2409435187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (4139923, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p4139923 .nil)))) (by decide +kernel)
private theorem p2409435601 : Nat.Prime 2409435601 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (13, 1), (19, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p19 (.cons p739 .nil))))))) (by decide +kernel)
private theorem row12270 : Covered 12270 12271 :=
  one (certified_pair (j:=12270) (d:=207) p2409435187 p2409435601 (by decide +kernel))
private theorem p215857 : Nat.Prime 215857 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (1499, 1)]) (.cons p2 (.cons p3 (.cons p1499 .nil))) (by decide +kernel)
private theorem p2409827549 : Nat.Prime 2409827549 :=
  certified_prime (a:=2) (f:=[(2, 2), (2791, 1), (215857, 1)]) (.cons p2 (.cons p2791 (.cons p215857 .nil))) (by decide +kernel)
private theorem p18149 : Nat.Prime 18149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (349, 1)]) (.cons p2 (.cons p13 (.cons p349 .nil))) (by decide +kernel)
private theorem p544471 : Nat.Prime 544471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (18149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18149 .nil)))) (by decide +kernel)
private theorem p2409828647 : Nat.Prime 2409828647 :=
  certified_prime (a:=5) (f:=[(2, 1), (2213, 1), (544471, 1)]) (.cons p2 (.cons p2213 (.cons p544471 .nil))) (by decide +kernel)
private theorem row12271 : Covered 12271 12272 :=
  one (certified_pair (j:=12271) (d:=549) p2409827549 p2409828647 (by decide +kernel))
private theorem p173647 : Nat.Prime 173647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p877 .nil)))) (by decide +kernel)
private theorem p120511019 : Nat.Prime 120511019 :=
  certified_prime (a:=2) (f:=[(2, 1), (347, 1), (173647, 1)]) (.cons p2 (.cons p347 (.cons p173647 .nil))) (by decide +kernel)
private theorem p2410220381 : Nat.Prime 2410220381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (120511019, 1)]) (.cons p2 (.cons p5 (.cons p120511019 .nil))) (by decide +kernel)
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p39113 : Nat.Prime 39113 :=
  certified_prime (a:=3) (f:=[(2, 3), (4889, 1)]) (.cons p2 (.cons p4889 .nil)) (by decide +kernel)
private theorem p2410221287 : Nat.Prime 2410221287 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (2801, 1), (39113, 1)]) (.cons p2 (.cons p11 (.cons p2801 (.cons p39113 .nil)))) (by decide +kernel)
private theorem row12272 : Covered 12272 12273 :=
  one (certified_pair (j:=12272) (d:=453) p2410220381 p2410221287 (by decide +kernel))
private theorem p22271 : Nat.Prime 22271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p131 .nil)))) (by decide +kernel)
private theorem p80353769 : Nat.Prime 80353769 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (41, 1), (22271, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p22271 .nil)))) (by decide +kernel)
private theorem p2410613071 : Nat.Prime 2410613071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (80353769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p80353769 .nil)))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p70019 : Nat.Prime 70019 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (2693, 1)]) (.cons p2 (.cons p13 (.cons p2693 .nil))) (by decide +kernel)
private theorem p2410614133 : Nat.Prime 2410614133 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (19, 1), (151, 1), (70019, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p151 (.cons p70019 .nil))))) (by decide +kernel)
private theorem row12273 : Covered 12273 12274 :=
  one (certified_pair (j:=12273) (d:=531) p2410613071 p2410614133 (by decide +kernel))
private theorem p69941 : Nat.Prime 69941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p269 .nil)))) (by decide +kernel)
private theorem p2411006153 : Nat.Prime 2411006153 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (139, 1), (69941, 1)]) (.cons p2 (.cons p31 (.cons p139 (.cons p69941 .nil)))) (by decide +kernel)
private theorem p13789 : Nat.Prime 13789 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p2411006651 : Nat.Prime 2411006651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (269, 1), (13789, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p269 (.cons p13789 .nil))))) (by decide +kernel)
private theorem row12274 : Covered 12274 12275 :=
  one (certified_pair (j:=12274) (d:=249) p2411006153 p2411006651 (by decide +kernel))
private theorem p24113989 : Nat.Prime 24113989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (461, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p1453 .nil)))) (by decide +kernel)
private theorem p2411398901 : Nat.Prime 2411398901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (24113989, 1)]) (.cons p2 (.cons p5 (.cons p24113989 .nil))) (by decide +kernel)
private theorem p38447 : Nat.Prime 38447 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (409, 1)]) (.cons p2 (.cons p47 (.cons p409 .nil))) (by decide +kernel)
private theorem p768941 : Nat.Prime 768941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (38447, 1)]) (.cons p2 (.cons p5 (.cons p38447 .nil))) (by decide +kernel)
private theorem p6151529 : Nat.Prime 6151529 :=
  certified_prime (a:=3) (f:=[(2, 3), (768941, 1)]) (.cons p2 (.cons p768941 .nil)) (by decide +kernel)
private theorem p12303059 : Nat.Prime 12303059 :=
  certified_prime (a:=2) (f:=[(2, 1), (6151529, 1)]) (.cons p2 (.cons p6151529 .nil)) (by decide +kernel)
private theorem p1205699783 : Nat.Prime 1205699783 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (12303059, 1)]) (.cons p2 (.cons p7 (.cons p12303059 .nil))) (by decide +kernel)
private theorem p2411399567 : Nat.Prime 2411399567 :=
  certified_prime (a:=5) (f:=[(2, 1), (1205699783, 1)]) (.cons p2 (.cons p1205699783 .nil)) (by decide +kernel)
private theorem row12275 : Covered 12275 12276 :=
  one (certified_pair (j:=12275) (d:=333) p2411398901 p2411399567 (by decide +kernel))
private theorem p2411790937 : Nat.Prime 2411790937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (73, 1), (977, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p977 (.cons p1409 .nil))))) (by decide +kernel)
private theorem p57423649 : Nat.Prime 57423649 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (598163, 1)]) (.cons p2 (.cons p3 (.cons p598163 .nil))) (by decide +kernel)
private theorem p2411793259 : Nat.Prime 2411793259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (57423649, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p57423649 .nil)))) (by decide +kernel)
private theorem row12276 : Covered 12276 12277 :=
  one (certified_pair (j:=12276) (d:=1161) p2411790937 p2411793259 (by decide +kernel))
private theorem p896723 : Nat.Prime 896723 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (10427, 1)]) (.cons p2 (.cons p43 (.cons p10427 .nil))) (by decide +kernel)
private theorem p2412184871 : Nat.Prime 2412184871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (269, 1), (896723, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p896723 .nil)))) (by decide +kernel)
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p10061 : Nat.Prime 10061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p2412185117 : Nat.Prime 2412185117 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (5449, 1), (10061, 1)]) (.cons p2 (.cons p11 (.cons p5449 (.cons p10061 .nil)))) (by decide +kernel)
private theorem row12277 : Covered 12277 12278 :=
  one (certified_pair (j:=12277) (d:=123) p2412184871 p2412185117 (by decide +kernel))
private theorem p7180291 : Nat.Prime 7180291 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (17, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p301572223 : Nat.Prime 301572223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (7180291, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7180291 .nil)))) (by decide +kernel)
private theorem p1206288893 : Nat.Prime 1206288893 :=
  certified_prime (a:=2) (f:=[(2, 2), (301572223, 1)]) (.cons p2 (.cons p301572223 .nil)) (by decide +kernel)
private theorem p2412577787 : Nat.Prime 2412577787 :=
  certified_prime (a:=2) (f:=[(2, 1), (1206288893, 1)]) (.cons p2 (.cons p1206288893 .nil)) (by decide +kernel)
private theorem p916633 : Nat.Prime 916633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (29, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p439 .nil)))) (by decide +kernel)
private theorem p2412578057 : Nat.Prime 2412578057 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1), (916633, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p916633 .nil)))) (by decide +kernel)
private theorem row12278 : Covered 12278 12279 :=
  one (certified_pair (j:=12278) (d:=135) p2412577787 p2412578057 (by decide +kernel))
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p2412970513 : Nat.Prime 2412970513 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (19, 1), (919, 1), (2879, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p919 (.cons p2879 .nil))))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p2412971251 : Nat.Prime 2412971251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 4), (311, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 (.cons p2069 .nil))))) (by decide +kernel)
private theorem row12279 : Covered 12279 12280 :=
  one (certified_pair (j:=12279) (d:=369) p2412970513 p2412971251 (by decide +kernel))
private theorem p73181 : Nat.Prime 73181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3659, 1)]) (.cons p2 (.cons p5 (.cons p3659 .nil))) (by decide +kernel)
private theorem p2413363019 : Nat.Prime 2413363019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1499, 1), (73181, 1)]) (.cons p2 (.cons p11 (.cons p1499 (.cons p73181 .nil)))) (by decide +kernel)
private theorem p178187 : Nat.Prime 178187 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 2), (53, 1)]) (.cons p2 (.cons p41 (.cons p53 .nil))) (by decide +kernel)
private theorem p2413364729 : Nat.Prime 2413364729 :=
  certified_prime (a:=3) (f:=[(2, 3), (1693, 1), (178187, 1)]) (.cons p2 (.cons p1693 (.cons p178187 .nil))) (by decide +kernel)
private theorem row12280 : Covered 12280 12281 :=
  one (certified_pair (j:=12280) (d:=855) p2413363019 p2413364729 (by decide +kernel))
private theorem p23371 : Nat.Prime 23371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p41 .nil))))) (by decide +kernel)
private theorem p301719611 : Nat.Prime 301719611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1291, 1), (23371, 1)]) (.cons p2 (.cons p5 (.cons p1291 (.cons p23371 .nil)))) (by decide +kernel)
private theorem p2413756889 : Nat.Prime 2413756889 :=
  certified_prime (a:=3) (f:=[(2, 3), (301719611, 1)]) (.cons p2 (.cons p301719611 .nil)) (by decide +kernel)
private theorem p2413756907 : Nat.Prime 2413756907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (59, 1), (223, 1), (269, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p59 (.cons p223 (.cons p269 .nil)))))) (by decide +kernel)
private theorem row12281 : Covered 12281 12282 :=
  one (certified_pair (j:=12281) (d:=9) p2413756889 p2413756907 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p776753 : Nat.Prime 776753 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (1129, 1)]) (.cons p2 (.cons p43 (.cons p1129 .nil))) (by decide +kernel)
private theorem p1553507 : Nat.Prime 1553507 :=
  certified_prime (a:=2) (f:=[(2, 1), (776753, 1)]) (.cons p2 (.cons p776753 .nil)) (by decide +kernel)
private theorem p2414149879 : Nat.Prime 2414149879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (1553507, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p1553507 .nil))))) (by decide +kernel)
private theorem p2414150029 : Nat.Prime 2414150029 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 3), (41, 1), (457, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p457 (.cons p1193 .nil))))) (by decide +kernel)
private theorem row12282 : Covered 12282 12283 :=
  one (certified_pair (j:=12282) (d:=75) p2414149879 p2414150029 (by decide +kernel))
private theorem p52177 : Nat.Prime 52177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p1087 .nil))) (by decide +kernel)
private theorem p2414542853 : Nat.Prime 2414542853 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (503, 1), (52177, 1)]) (.cons p2 (.cons p23 (.cons p503 (.cons p52177 .nil)))) (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p21950393 : Nat.Prime 21950393 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1), (4447, 1)]) (.cons p2 (.cons p617 (.cons p4447 .nil))) (by decide +kernel)
private theorem p2414543231 : Nat.Prime 2414543231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (21950393, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p21950393 .nil)))) (by decide +kernel)
private theorem row12283 : Covered 12283 12284 :=
  one (certified_pair (j:=12283) (d:=189) p2414542853 p2414543231 (by decide +kernel))
private theorem p2414935451 : Nat.Prime 2414935451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (151, 1), (499, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p499 (.cons p641 .nil))))) (by decide +kernel)
private theorem p352237 : Nat.Prime 352237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (149, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p197 .nil)))) (by decide +kernel)
private theorem p2414936873 : Nat.Prime 2414936873 :=
  certified_prime (a:=3) (f:=[(2, 3), (857, 1), (352237, 1)]) (.cons p2 (.cons p857 (.cons p352237 .nil))) (by decide +kernel)
private theorem row12284 : Covered 12284 12285 :=
  one (certified_pair (j:=12284) (d:=711) p2414935451 p2414936873 (by decide +kernel))
private theorem p134184931 : Nat.Prime 134184931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (149, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p149 (.cons p2729 .nil)))))) (by decide +kernel)
private theorem p2415328759 : Nat.Prime 2415328759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (134184931, 1)]) (.cons p2 (.cons p3 (.cons p134184931 .nil))) (by decide +kernel)
private theorem p2415329869 : Nat.Prime 2415329869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (229, 1), (307, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 (.cons p307 (.cons p409 .nil)))))) (by decide +kernel)
private theorem row12285 : Covered 12285 12286 :=
  one (certified_pair (j:=12285) (d:=555) p2415328759 p2415329869 (by decide +kernel))
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p12923 : Nat.Prime 12923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2415722237 : Nat.Prime 2415722237 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (2749, 1), (12923, 1)]) (.cons p2 (.cons p17 (.cons p2749 (.cons p12923 .nil)))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5839 : Nat.Prime 5839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p2415722759 : Nat.Prime 2415722759 :=
  certified_prime (a:=7) (f:=[(2, 1), (269, 1), (769, 1), (5839, 1)]) (.cons p2 (.cons p269 (.cons p769 (.cons p5839 .nil)))) (by decide +kernel)
private theorem row12286 : Covered 12286 12287 :=
  one (certified_pair (j:=12286) (d:=261) p2415722237 p2415722759 (by decide +kernel))
private theorem p11087 : Nat.Prime 11087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p241 .nil))) (by decide +kernel)
private theorem p66523 : Nat.Prime 66523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11087, 1)]) (.cons p2 (.cons p3 (.cons p11087 .nil))) (by decide +kernel)
private theorem p30201443 : Nat.Prime 30201443 :=
  certified_prime (a:=2) (f:=[(2, 1), (227, 1), (66523, 1)]) (.cons p2 (.cons p227 (.cons p66523 .nil))) (by decide +kernel)
private theorem p2416115441 : Nat.Prime 2416115441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (30201443, 1)]) (.cons p2 (.cons p5 (.cons p30201443 .nil))) (by decide +kernel)
private theorem p4081277 : Nat.Prime 4081277 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (83, 1), (647, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p647 .nil)))) (by decide +kernel)
private theorem p1208057993 : Nat.Prime 1208057993 :=
  certified_prime (a:=5) (f:=[(2, 3), (37, 1), (4081277, 1)]) (.cons p2 (.cons p37 (.cons p4081277 .nil))) (by decide +kernel)
private theorem p2416115987 : Nat.Prime 2416115987 :=
  certified_prime (a:=2) (f:=[(2, 1), (1208057993, 1)]) (.cons p2 (.cons p1208057993 .nil)) (by decide +kernel)
private theorem row12287 : Covered 12287 12288 :=
  one (certified_pair (j:=12287) (d:=273) p2416115441 p2416115987 (by decide +kernel))

theorem block11776 : Covered 11776 12288 :=
  (join (join (join (join (join (join (join (join (join row11776 row11777) (join row11778 row11779)) (join (join row11780 row11781) (join row11782 row11783))) (join (join (join row11784 row11785) (join row11786 row11787)) (join (join row11788 row11789) (join row11790 row11791)))) (join (join (join (join row11792 row11793) (join row11794 row11795)) (join (join row11796 row11797) (join row11798 row11799))) (join (join (join row11800 row11801) (join row11802 row11803)) (join (join row11804 row11805) (join row11806 row11807))))) (join (join (join (join (join row11808 row11809) (join row11810 row11811)) (join (join row11812 row11813) (join row11814 row11815))) (join (join (join row11816 row11817) (join row11818 row11819)) (join (join row11820 row11821) (join row11822 row11823)))) (join (join (join (join row11824 row11825) (join row11826 row11827)) (join (join row11828 row11829) (join row11830 row11831))) (join (join (join row11832 row11833) (join row11834 row11835)) (join (join row11836 row11837) (join row11838 row11839)))))) (join (join (join (join (join (join row11840 row11841) (join row11842 row11843)) (join (join row11844 row11845) (join row11846 row11847))) (join (join (join row11848 row11849) (join row11850 row11851)) (join (join row11852 row11853) (join row11854 row11855)))) (join (join (join (join row11856 row11857) (join row11858 row11859)) (join (join row11860 row11861) (join row11862 row11863))) (join (join (join row11864 row11865) (join row11866 row11867)) (join (join row11868 row11869) (join row11870 row11871))))) (join (join (join (join (join row11872 row11873) (join row11874 row11875)) (join (join row11876 row11877) (join row11878 row11879))) (join (join (join row11880 row11881) (join row11882 row11883)) (join (join row11884 row11885) (join row11886 row11887)))) (join (join (join (join row11888 row11889) (join row11890 row11891)) (join (join row11892 row11893) (join row11894 row11895))) (join (join (join row11896 row11897) (join row11898 row11899)) (join (join row11900 row11901) (join row11902 row11903))))))) (join (join (join (join (join (join (join row11904 row11905) (join row11906 row11907)) (join (join row11908 row11909) (join row11910 row11911))) (join (join (join row11912 row11913) (join row11914 row11915)) (join (join row11916 row11917) (join row11918 row11919)))) (join (join (join (join row11920 row11921) (join row11922 row11923)) (join (join row11924 row11925) (join row11926 row11927))) (join (join (join row11928 row11929) (join row11930 row11931)) (join (join row11932 row11933) (join row11934 row11935))))) (join (join (join (join (join row11936 row11937) (join row11938 row11939)) (join (join row11940 row11941) (join row11942 row11943))) (join (join (join row11944 row11945) (join row11946 row11947)) (join (join row11948 row11949) (join row11950 row11951)))) (join (join (join (join row11952 row11953) (join row11954 row11955)) (join (join row11956 row11957) (join row11958 row11959))) (join (join (join row11960 row11961) (join row11962 row11963)) (join (join row11964 row11965) (join row11966 row11967)))))) (join (join (join (join (join (join row11968 row11969) (join row11970 row11971)) (join (join row11972 row11973) (join row11974 row11975))) (join (join (join row11976 row11977) (join row11978 row11979)) (join (join row11980 row11981) (join row11982 row11983)))) (join (join (join (join row11984 row11985) (join row11986 row11987)) (join (join row11988 row11989) (join row11990 row11991))) (join (join (join row11992 row11993) (join row11994 row11995)) (join (join row11996 row11997) (join row11998 row11999))))) (join (join (join (join (join row12000 row12001) (join row12002 row12003)) (join (join row12004 row12005) (join row12006 row12007))) (join (join (join row12008 row12009) (join row12010 row12011)) (join (join row12012 row12013) (join row12014 row12015)))) (join (join (join (join row12016 row12017) (join row12018 row12019)) (join (join row12020 row12021) (join row12022 row12023))) (join (join (join row12024 row12025) (join row12026 row12027)) (join (join row12028 row12029) (join row12030 row12031)))))))) (join (join (join (join (join (join (join (join row12032 row12033) (join row12034 row12035)) (join (join row12036 row12037) (join row12038 row12039))) (join (join (join row12040 row12041) (join row12042 row12043)) (join (join row12044 row12045) (join row12046 row12047)))) (join (join (join (join row12048 row12049) (join row12050 row12051)) (join (join row12052 row12053) (join row12054 row12055))) (join (join (join row12056 row12057) (join row12058 row12059)) (join (join row12060 row12061) (join row12062 row12063))))) (join (join (join (join (join row12064 row12065) (join row12066 row12067)) (join (join row12068 row12069) (join row12070 row12071))) (join (join (join row12072 row12073) (join row12074 row12075)) (join (join row12076 row12077) (join row12078 row12079)))) (join (join (join (join row12080 row12081) (join row12082 row12083)) (join (join row12084 row12085) (join row12086 row12087))) (join (join (join row12088 row12089) (join row12090 row12091)) (join (join row12092 row12093) (join row12094 row12095)))))) (join (join (join (join (join (join row12096 row12097) (join row12098 row12099)) (join (join row12100 row12101) (join row12102 row12103))) (join (join (join row12104 row12105) (join row12106 row12107)) (join (join row12108 row12109) (join row12110 row12111)))) (join (join (join (join row12112 row12113) (join row12114 row12115)) (join (join row12116 row12117) (join row12118 row12119))) (join (join (join row12120 row12121) (join row12122 row12123)) (join (join row12124 row12125) (join row12126 row12127))))) (join (join (join (join (join row12128 row12129) (join row12130 row12131)) (join (join row12132 row12133) (join row12134 row12135))) (join (join (join row12136 row12137) (join row12138 row12139)) (join (join row12140 row12141) (join row12142 row12143)))) (join (join (join (join row12144 row12145) (join row12146 row12147)) (join (join row12148 row12149) (join row12150 row12151))) (join (join (join row12152 row12153) (join row12154 row12155)) (join (join row12156 row12157) (join row12158 row12159))))))) (join (join (join (join (join (join (join row12160 row12161) (join row12162 row12163)) (join (join row12164 row12165) (join row12166 row12167))) (join (join (join row12168 row12169) (join row12170 row12171)) (join (join row12172 row12173) (join row12174 row12175)))) (join (join (join (join row12176 row12177) (join row12178 row12179)) (join (join row12180 row12181) (join row12182 row12183))) (join (join (join row12184 row12185) (join row12186 row12187)) (join (join row12188 row12189) (join row12190 row12191))))) (join (join (join (join (join row12192 row12193) (join row12194 row12195)) (join (join row12196 row12197) (join row12198 row12199))) (join (join (join row12200 row12201) (join row12202 row12203)) (join (join row12204 row12205) (join row12206 row12207)))) (join (join (join (join row12208 row12209) (join row12210 row12211)) (join (join row12212 row12213) (join row12214 row12215))) (join (join (join row12216 row12217) (join row12218 row12219)) (join (join row12220 row12221) (join row12222 row12223)))))) (join (join (join (join (join (join row12224 row12225) (join row12226 row12227)) (join (join row12228 row12229) (join row12230 row12231))) (join (join (join row12232 row12233) (join row12234 row12235)) (join (join row12236 row12237) (join row12238 row12239)))) (join (join (join (join row12240 row12241) (join row12242 row12243)) (join (join row12244 row12245) (join row12246 row12247))) (join (join (join row12248 row12249) (join row12250 row12251)) (join (join row12252 row12253) (join row12254 row12255))))) (join (join (join (join (join row12256 row12257) (join row12258 row12259)) (join (join row12260 row12261) (join row12262 row12263))) (join (join (join row12264 row12265) (join row12266 row12267)) (join (join row12268 row12269) (join row12270 row12271)))) (join (join (join (join row12272 row12273) (join row12274 row12275)) (join (join row12276 row12277) (join row12278 row12279))) (join (join (join row12280 row12281) (join row12282 row12283)) (join (join row12284 row12285) (join row12286 row12287)))))))))

end Erdos470PrimePairs.Finite
